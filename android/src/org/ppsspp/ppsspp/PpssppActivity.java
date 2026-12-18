package org.ppsspp.ppsspp;

import androidx.activity.OnBackPressedCallback;
import androidx.annotation.Keep;

import org.ppsspp.proto.TombstoneProtos;
import android.Manifest;
import android.annotation.SuppressLint;
import android.app.Activity;
import android.app.ActivityManager;
import android.app.ApplicationExitInfo;
import android.app.UiModeManager;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Context;
import android.content.Intent;
import android.content.pm.ActivityInfo;
import android.content.pm.ApplicationInfo;
import android.content.pm.ConfigurationInfo;
import android.content.pm.PackageManager;
import android.content.res.Configuration;
import android.graphics.Color;
import android.hardware.Sensor;
import android.hardware.SensorEvent;
import android.hardware.SensorEventListener;
import android.hardware.SensorManager;
import android.hardware.display.DeviceProductInfo;
import android.hardware.display.DisplayManager;
import android.hardware.input.InputManager;
import android.media.AudioManager;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.Environment;
import android.os.Handler;
import android.os.HandlerThread;
import android.os.Looper;
import android.os.PowerManager;
import android.os.StrictMode;
import android.provider.MediaStore;
import android.provider.Settings;
import android.text.InputType;
import android.text.TextUtils;
import android.util.DisplayMetrics;
import android.util.Log;
import android.util.TypedValue;
import android.view.Display;
import android.view.Gravity;
import android.view.HapticFeedbackConstants;
import android.view.InputDevice;
import android.view.InputEvent;
import android.view.KeyEvent;
import android.view.MotionEvent;
import android.view.Surface;
import android.view.SurfaceView;
import android.view.View;
import android.view.Window;
import android.view.WindowManager;
import android.view.inputmethod.EditorInfo;
import android.view.inputmethod.InputMethodManager;
import android.webkit.MimeTypeMap;
import android.widget.Button;
import android.widget.EditText;
import android.widget.LinearLayout;
import android.widget.TextView;
import android.widget.Toast;

import androidx.annotation.NonNull;
import androidx.annotation.RequiresApi;
import androidx.appcompat.app.AlertDialog;
import androidx.appcompat.app.AppCompatActivity;
import androidx.core.content.FileProvider;
import androidx.core.graphics.Insets;
import androidx.core.view.DisplayCutoutCompat;
import androidx.core.view.ViewCompat;
import androidx.core.view.WindowCompat;
import androidx.core.view.WindowInsetsCompat;
import androidx.core.view.WindowInsetsControllerCompat;

import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Date;
import java.util.List;
import java.util.Locale;
import java.io.File;
import java.io.InputStream;
import java.lang.ref.WeakReference;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

public class PpssppActivity extends AppCompatActivity implements SensorEventListener {
	private static final String TAG = "PpssppActivity";

	private static final String PREFS_WRAPPER = "gkh_wrapper_prefs";
	private static final String KEY_SAVED_GAME_URI = "saved_game_uri";
	private static final int REQUEST_CODE_PICK_GAME = 9001;
	private boolean waitingForGamePick = false;

	// Allows us to skip a lot of initialization on secondary calls to onCreate.
	private static boolean initialized = false;

	// The activity that owns the native side (the render thread, the audio). Usually the only one alive, but
	// not always: after a finish() and a quick relaunch, Android creates and resumes the new activity before
	// the old one's onStop and onDestroy, which then must leave the native side alone. Weak, so this alone
	// doesn't keep a destroyed activity around.
	private static WeakReference<PpssppActivity> currentActivity = new WeakReference<>(null);
	// Numbers the activities, for the log.
	private static int activityCounter = 0;
	private int activityNumber = 0;

	// The surface we hand to the native render loop thread, for both OpenGL and Vulkan.
	private NativeSurfaceView mSurfaceView;
	// Which bars updateSystemUiVisibility hid. Before Android 11, the insets don't tell us: decorFitsSystemWindows(false)
	// sets LAYOUT_STABLE, so they keep the space of hidden bars.
	private boolean statusBarsHidden = false;
	private boolean navigationBarsHidden = false;
	// For watchSystemBarsLegacy. The count is reset on focus and configuration changes, so a system that keeps showing
	// the bars doesn't get a flickering loop.
	private static final int MAX_REHIDE_ATTEMPTS = 3;
	private int rehideAttempts = 0;
	private int reportedSystemUiVisibility = 0;
	private final Runnable rehideSystemBars = this::rehideSystemBars;
	private final Runnable updateSystemUiVisibilityRunnable = () -> {
		if (!isDestroyed()) {
			updateSystemUiVisibility();
		}
	};
	private Surface mSurface;

	// For accelerometer sensing.
	// The sensor service's first call (the sensor list) has been slow enough to ANR, so everything that talks
	// to it runs in order on this thread. The events still arrive on the main thread.
	private HandlerThread sensorThread;
	private Handler sensorHandler;
	// Only touched on sensorThread.
	private SensorManager mSensorManager;
	private Sensor mAccelerometer;
	private Sensor mGyroscope;

	private String shortcutParam = "";
	private static String overrideShortcutParam = null;

	// Remember settings for best audio latency
	private int optimalFramesPerBuffer;
	private int optimalSampleRate;

	private boolean sustainedPerfSupported;

	// audioFocusChangeListener to listen to changes in audio state
	private AudioFocusChangeListener audioFocusChangeListener;
	private AudioManager audioManager;
	private InputManager.InputDeviceListener inputDeviceListener;

	// The game on a second display, while there's one (and the backend can draw to it) and we're started.
	private ExternalDisplayPresentation externalDisplayPresentation;
	private boolean externalDisplayWatched = false;
	// The last display list sent to the native side (System Information).
	private String lastDisplayDescription = "";
	private final DisplayManager.DisplayListener displayListener = new DisplayManager.DisplayListener() {
		@Override
		public void onDisplayAdded(int displayId) {
			updateExternalDisplay();
		}

		@Override
		public void onDisplayRemoved(int displayId) {
			updateExternalDisplay();
		}

		@Override
		public void onDisplayChanged(int displayId) {
			// The device's own screen changes all the time (refresh rate).
			if (displayId != Display.DEFAULT_DISPLAY) {
				updateExternalDisplay();
			}
		}
	};

	// This is to avoid losing the game/menu state etc when we are just
	// switched-away from or rotated etc.
	private boolean shuttingDown;
	// Shutting down for a graphics restart (recreate), which comes back up in this process.
	private boolean restarting;

	// There's one render loop thread. Whether it runs, and on which activity's surface (activityNumber).
	// surfaceChanged also fires for rotations and resizes, where the thread just keeps going.
	private static boolean renderLoopRunning = false;
	private static int renderLoopActivity = 0;

	// Allow for multiple connected gamepads but just consider them the same for now.
	// Actually this is not entirely true, see the code.
	private final ArrayList<InputDeviceState> inputPlayers = new ArrayList<>();

	private PowerSaveModeReceiver mPowerSaveModeReceiver = null;
	// The open input boxes. There can be two, if a game's OSK pops up over a UI one.
	private final ArrayList<AlertDialog> inputDialogs = new ArrayList<>();
	private NativeSurfaceManager surfaceManager = null;
	private static LocationHelper mLocationHelper;
	private static InfraredHelper mInfraredHelper;
	private static boolean mInfraredHelperFailed = false;
	private static CameraHelper mCameraHelper;

	private static final String[] permissionsForStorage = {
		Manifest.permission.WRITE_EXTERNAL_STORAGE,
	};
	private static final String[] permissionsForLocation = {
		Manifest.permission.ACCESS_COARSE_LOCATION,
	};
	private static final String[] permissionsForCamera = {
		Manifest.permission.CAMERA
	};
	private static final String[] permissionsForMicrophone = {
		Manifest.permission.RECORD_AUDIO
	};
	private static final String[] permissionsForLocalNetwork = {
		"android.permission.ACCESS_LOCAL_NETWORK"
	};

	public static final int REQUEST_CODE_STORAGE_PERMISSION = 1;
	public static final int REQUEST_CODE_LOCATION_PERMISSION = 2;
	public static final int REQUEST_CODE_CAMERA_PERMISSION = 3;
	public static final int REQUEST_CODE_MICROPHONE_PERMISSION = 4;
	public static final int REQUEST_CODE_LOCAL_NETWORK_PERMISSION = 5;

	// Once we received a "modern" mouse event, we stop listening to old style mouse
	// button events.
	public static boolean useModernMouseEvents = false;

	// Workaround for bizarre behavior on Pocophone where we get modern events
	// for the left mouse button, but wacky BACK keyboard event with source == mouse
	// for the right mouse button.
	public static boolean useModernMouseEventsB2 = false;

	// Functions for the app activity to override to change behaviour.

	public native void registerCallbacks();
	public native void unregisterCallbacks();

	// Key used by shortcut.
	public static final String SHORTCUT_EXTRA_KEY = "org.ppsspp.ppsspp.Shortcuts";
	// Key used for debugging.
	public static final String ARGS_EXTRA_KEY = "org.ppsspp.ppsspp.Args";

	private static boolean m_hasNoNativeBinary = false;

	public static boolean libraryLoaded = false;

	private String getSavedGameUri() {
		return getSharedPreferences(PREFS_WRAPPER, MODE_PRIVATE).getString(KEY_SAVED_GAME_URI, null);
	}

	private void saveGameUri(String uriStr) {
		getSharedPreferences(PREFS_WRAPPER, MODE_PRIVATE).edit().putString(KEY_SAVED_GAME_URI, uriStr).apply();
	}

	private void launchGamePicker() {
		if (waitingForGamePick) {
			return;
		}
		waitingForGamePick = true;
		Intent intent = new Intent(Intent.ACTION_OPEN_DOCUMENT);
		intent.addCategory(Intent.CATEGORY_OPENABLE);
		intent.setType("*/*");
		intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION | Intent.FLAG_GRANT_PERSISTABLE_URI_PERMISSION);
		try {
			startActivityForResult(intent, REQUEST_CODE_PICK_GAME);
		} catch (Exception e) {
			waitingForGamePick = false;
			Log.e(TAG, "Failed to open game picker: " + e);
			Toast.makeText(this, "Tidak bisa membuka pemilih file.", Toast.LENGTH_LONG).show();
		}
	}

	public static void applyAchievementsHostOverride(String host) {
		if (!initialized || !libraryLoaded || host == null || host.isEmpty()) {
			return;
		}

		NativeApp.setAchievementsHostOverride(host);
	}

	public static void clearAchievementsHostOverride() {
		if (!initialized || !libraryLoaded) {
			return;
		}

		NativeApp.clearAchievementsHostOverride();
	}

	public static void CheckABIAndLoadLibrary() {
		try {
			System.loadLibrary("ppsspp_jni");
			libraryLoaded = true;
		} catch (UnsatisfiedLinkError e) {
			Log.e(TAG, "LoadLibrary failed, UnsatifiedLinkError: " + e);
			m_hasNoNativeBinary = true;
		}
	}

	static {
		CheckABIAndLoadLibrary();
	}

	private void detectOptimalAudioSettings() {
		try {
			optimalFramesPerBuffer = Integer.parseInt(this.audioManager.getProperty(AudioManager.PROPERTY_OUTPUT_FRAMES_PER_BUFFER));
		} catch (NumberFormatException e) {
			// Ignore, if we can't parse it, it's bogus and zero is a fine value (means we couldn't detect it).
		}
		try {
			optimalSampleRate = Integer.parseInt(this.audioManager.getProperty(AudioManager.PROPERTY_OUTPUT_SAMPLE_RATE));
		} catch (NumberFormatException e) {
			// Ignore, if we can't parse it it's bogus and zero is a fine value (means we couldn't detect it).
		}
	}

	boolean askForPermissions(String[] permissions, int requestCode) {
		boolean shouldAsk = false;
		if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M) {
			for (String permission : permissions) {
				if (this.checkSelfPermission(permission) != PackageManager.PERMISSION_GRANTED) {
					shouldAsk = true;
				}
			}
			if (shouldAsk) {
				this.requestPermissions(permissions, requestCode);
			}
		}
		return shouldAsk;
	}

	public void sendInitialGrants() {
		if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M) {
			// Let's start out granted if it was granted already.
			if (this.checkSelfPermission(Manifest.permission.WRITE_EXTERNAL_STORAGE) == PackageManager.PERMISSION_GRANTED) {
				NativeApp.sendMessageFromJava("permission_granted", "storage");
			} else {
				NativeApp.sendMessageFromJava("permission_denied", "storage");
			}

			// ACCESS_LOCAL_NETWORK exists from Android 17 (API 37). Earlier versions report it as denied.
			if (Build.VERSION.SDK_INT >= 37) {
				if (this.checkSelfPermission("android.permission.ACCESS_LOCAL_NETWORK") == PackageManager.PERMISSION_GRANTED) {
					NativeApp.sendMessageFromJava("permission_granted", "local_network");
				} else {
					NativeApp.sendMessageFromJava("permission_denied", "local_network");
				}
			} else {
				NativeApp.sendMessageFromJava("permission_granted", "local_network");
			}
		}
	}

	boolean permissionsGranted(String[] permissions, int[] grantResults) {
		// Empty arrays mean the request was cancelled (for example by another one arriving).
		if (grantResults.length == 0 || grantResults.length < permissions.length) {
			return false;
		}
		for (int i = 0; i < permissions.length; i++) {
			if (grantResults[i] != PackageManager.PERMISSION_GRANTED)
				return false;
		}
		return true;
	}

	@Override
	public void onRequestPermissionsResult(int requestCode, @NonNull String [] permissions, @NonNull int[] grantResults) {
		super.onRequestPermissionsResult(requestCode, permissions, grantResults);
		switch (requestCode) {
			case REQUEST_CODE_STORAGE_PERMISSION:
				if (permissionsGranted(permissions, grantResults)) {
					NativeApp.sendMessageFromJava("permission_granted", "storage");
				} else {
					NativeApp.sendMessageFromJava("permission_denied", "storage");
				}
				break;
			case REQUEST_CODE_LOCATION_PERMISSION:
				if (permissionsGranted(permissions, grantResults)) {
					mLocationHelper.startLocationUpdates();
				}
				break;
			case REQUEST_CODE_CAMERA_PERMISSION:
				if (mCameraHelper != null && permissionsGranted(permissions, grantResults)) {
					mCameraHelper.startCamera();
				}
				break;
			case REQUEST_CODE_MICROPHONE_PERMISSION:
				if (permissionsGranted(permissions, grantResults)) {
					NativeApp.audioRecording_Start();
				}
				break;
			case REQUEST_CODE_LOCAL_NETWORK_PERMISSION:
				if (permissionsGranted(permissions, grantResults)) {
					NativeApp.sendMessageFromJava("permission_granted", "local_network");
				} else {
					NativeApp.sendMessageFromJava("permission_denied", "local_network");
				}
				break;
			default:
		}
	}

	public void setShortcutParam(String shortcutParam) {
		this.shortcutParam = ((shortcutParam == null) ? "" : shortcutParam);
	}

	// Unofficial hacks to get a list of SD cards that are not the main "external storage".
	private static ArrayList<String> getSdCardPaths(final Context context) {
		ArrayList<String> result = new ArrayList<>();
		File[] externalFilesDirs = context.getExternalFilesDirs(null);
		String primaryRoot = Environment.getExternalStorageDirectory().getAbsolutePath();

		if (externalFilesDirs != null) {
			for (File dir : externalFilesDirs) {
				// getExternalFilesDirs() can return a non-null path for a card slot with no
				// media inserted, so make sure it's actually mounted before trusting it.
				if (dir != null && Environment.MEDIA_MOUNTED.equals(Environment.getExternalStorageState(dir))) {
					String root = getRootOfInnerSdCardFolder(dir);
					if (root != null && !root.equalsIgnoreCase(primaryRoot)) {
						if (!result.contains(root)) {
							Log.i(TAG, "SD card found: " + root);
							result.add(root);
						}
					}
				}
			}
		}

		if (result.isEmpty()) {
			// Fallback for some very old or unusual devices.
			String[] varNames = { "EXTERNAL_SDCARD_STORAGE", "SECONDARY_STORAGE" };
			for (String var : varNames) {
				String secStore = System.getenv(var);
				if (secStore != null && !secStore.isEmpty()) {
					result.add(secStore);
					break;
				}
			}
		}

		return result;
	}

	/** Given any file/folder inside an sd card, this will return the path of the sd card */
	private static String getRootOfInnerSdCardFolder(File file) {
		if (file == null)
			return null;
		File current = file;
		final long totalSpace = current.getTotalSpace();
		if (totalSpace <= 0) {
			return null;
		}
		while (true) {
			final File parentFile = current.getParentFile();
			if (parentFile == null || !parentFile.canRead()) {
				break;
			}
			if (parentFile.getTotalSpace() != totalSpace) {
				break;
			}
			current = parentFile;
		}
		return current.getAbsolutePath();
	}

	private boolean detectOpenGLES20() {
		ActivityManager am = (ActivityManager) getSystemService(Context.ACTIVITY_SERVICE);
		ConfigurationInfo info = am.getDeviceConfigurationInfo();
		return info.reqGlEsVersion >= 0x20000;
	}

	private boolean detectOpenGLES30() {
		ActivityManager am = (ActivityManager) getSystemService(Context.ACTIVITY_SERVICE);
		ConfigurationInfo info = am.getDeviceConfigurationInfo();
		return info.reqGlEsVersion >= 0x30000;
	}

	// What every activity needs for itself, not just the first one (Initialize).
	private void initActivityServices() {
		// detectOptimalAudioSettings() needs audioManager.
		this.audioManager = (AudioManager) getSystemService(Context.AUDIO_SERVICE);
		if (this.audioManager != null) {
			this.audioFocusChangeListener = new AudioFocusChangeListener();
		} else {
			Log.e(TAG, "Failed to get audio manager, likely not supported on this device.");
		}

		// Get the optimal buffer sz
		detectOptimalAudioSettings();
		PowerManager powerManager = (PowerManager) getSystemService(Context.POWER_SERVICE);
		if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
			if (powerManager != null && powerManager.isSustainedPerformanceModeSupported()) {
				sustainedPerfSupported = true;
				NativeApp.sendMessageFromJava("sustained_perf_supported", "1");
			}
		}
		if (isExternalDisplayBlocked()) {
			NativeApp.sendMessageFromJava("external_display_blocked", "1");
		}
	}

	public void Initialize() {
		ApplicationInfo appInfo = getApplicationInfo();

		int deviceType = NativeApp.DEVICE_TYPE_MOBILE;
		if (isVRDevice()) {
			deviceType = NativeApp.DEVICE_TYPE_VR;
		}
		UiModeManager uiModeManager = (UiModeManager) getSystemService(UI_MODE_SERVICE);
		switch (uiModeManager.getCurrentModeType()) {
			case Configuration.UI_MODE_TYPE_TELEVISION:
				deviceType = NativeApp.DEVICE_TYPE_TV;
				Log.i(TAG, "Running on an Android TV Device");
				break;
			case Configuration.UI_MODE_TYPE_DESK:
				deviceType = NativeApp.DEVICE_TYPE_DESKTOP;
				Log.i(TAG, "Running on an Android desktop computer (!)");
				break;
			// All other device types are treated the same.
		}

		String extStorageState = Environment.getExternalStorageState();
		String extStorageDir = Environment.getExternalStorageDirectory().getAbsolutePath();
		File externalFiles = this.getExternalFilesDir(null);
		String externalFilesDir = externalFiles == null ? "" : externalFiles.getAbsolutePath();
		String nativeLibDir = appInfo.nativeLibraryDir;

		Log.i(TAG, "Ext storage: " + extStorageState + " " + extStorageDir);
		Log.i(TAG, "Ext files dir: " + externalFilesDir);

		File filesDir = this.getFilesDir();
		String dataDir = null;
		if (filesDir != null) {
			// Null has been seen in Google Play stacktraces
			dataDir = filesDir.getAbsolutePath();
		}
		String apkFilePath = appInfo.sourceDir;
		File cacheDirFile = getCacheDir();
		// Can be null under the same storage conditions as getFilesDir().
		String cacheDir = cacheDirFile != null ? cacheDirFile.getAbsolutePath() : null;

		String model = Build.MANUFACTURER + ":" + Build.MODEL;
		String languageRegion = Locale.getDefault().getLanguage() + "_" + Locale.getDefault().getCountry();
		String shortcut = overrideShortcutParam == null ? shortcutParam : overrideShortcutParam;
		overrideShortcutParam = null;
		shortcutParam = null;

		PackageManager packageManager = getPackageManager();
		String installerName = getInstallerName(packageManager);

		NativeApp.audioConfig(optimalFramesPerBuffer, optimalSampleRate);
		NativeApp.init(model, deviceType, languageRegion, apkFilePath, dataDir, extStorageDir, externalFilesDir, nativeLibDir, "", cacheDir, shortcut, installerName, Build.VERSION.SDK_INT, Build.BOARD);

		// Finding the SD cards does a statfs per parent directory, which can block on a slow card, so not on the UI thread.
		final Context appContext = getApplicationContext();
		new Thread(() -> {
			try {
				ArrayList<String> sdCards = getSdCardPaths(appContext);
				if (!sdCards.isEmpty()) {
					// String.join doesn't exist on old devices.
					StringBuilder s = new StringBuilder();
					for (int i = 0; i < sdCards.size(); i++) {
						Log.i(TAG, "SD card: " + sdCards.get(i));
						if (i != 0) {
							s.append(":");
						}
						s.append(sdCards.get(i));
					}
					NativeApp.sendMessageFromJava("additionalStorageDirs", s.toString());
				}
			} catch (Exception e) {
				NativeApp.reportException(e, null);
				Log.e(TAG, "Failed to get SD storage dirs: " + e);
			}
		}, "SdCardPaths").start();

		// Both need the config.
		ContentUri.flushShortcutUris(this);
		ContentUri.manageUriGrants(this);

		sendInitialGrants();

		// OK, config should be initialized, we can query for screen rotation.
		updateScreenRotation("Initialize");

		// Detect OpenGL support.
		// We don't currently use this detection for anything but good to have in the log.
		if (!detectOpenGLES20()) {
			Log.i(TAG, "OpenGL ES 2.0 NOT detected. Things will likely go badly.");
		} else {
			if (detectOpenGLES30()) {
				Log.i(TAG, "OpenGL ES 3.0 detected.");
			} else {
				Log.i(TAG, "OpenGL ES 2.0 detected.");
			}
		}

		// These are static and outlive the activity, and the system services they look up hang on to
		// the context they came from. So don't give them the activity.
		if (mLocationHelper == null) {
			mLocationHelper = new LocationHelper(getApplicationContext());
		}
		if (mCameraHelper == null) {
			mCameraHelper = new CameraHelper(getApplicationContext());
		}
	}

	@NonNull
	private String getInstallerName(PackageManager packageManager) {
		String installerName;
		String packageName = getPackageName();
		try {
			if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R)
				installerName = packageManager.getInstallSourceInfo(packageName).getInstallingPackageName();
			else {
				installerName = packageManager.getInstallerPackageName(packageName);
			}
			if (installerName == null || installerName.isEmpty()) {
				installerName = "unknown";
			}
		} catch (Exception e) {
			installerName = "unknown";
			Log.e(TAG, "Exception while determining installer name");
		}
		return installerName;
	}

	private void updateSustainedPerformanceMode() {
		if (sustainedPerfSupported && Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
			// Query the native application on the desired rotation.
			String str = NativeApp.queryConfig("sustainedPerformanceMode");
			try {
				int enable = Integer.parseInt(str);
				getWindow().setSustainedPerformanceMode(enable != 0);
			} catch (NumberFormatException e) {
				Log.e(TAG, "Invalid perf mode: " + str);
			}
		}
	}

	@SuppressLint("SourceLockedOrientationActivity")
	private void updateScreenRotation(String cause) {
		if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
			if (isInMultiWindowMode()) {
				// Do not try to enforce rotation! This can result in re-init loops.
				Log.e(TAG, "Multi window mode, not setting orientation");
				return;
			}
		}

		// Query the native application on the desired rotation.
		int rot;
		String rotString = NativeApp.queryConfig("screenRotation");
		try {
			rot = Integer.parseInt(rotString);
		} catch (NumberFormatException e) {
			Log.e(TAG, "Invalid rotation: " + rotString);
			return;
		}

		// WARNING: when adding new modes here, check NativeSurfaceManager.surfaceCreated.

		int nativeRotation = ActivityInfo.SCREEN_ORIENTATION_UNSPECIFIED;
		switch (rot) {
			case 0:
				nativeRotation = ActivityInfo.SCREEN_ORIENTATION_SENSOR;
				break;
			case 1:
				nativeRotation = ActivityInfo.SCREEN_ORIENTATION_LANDSCAPE;
				break;
			case 2:
				nativeRotation = ActivityInfo.SCREEN_ORIENTATION_PORTRAIT;
				break;
			case 3:
				nativeRotation = ActivityInfo.SCREEN_ORIENTATION_REVERSE_LANDSCAPE;
				break;
			case 4:
				nativeRotation = ActivityInfo.SCREEN_ORIENTATION_REVERSE_PORTRAIT;
				break;
			case 5:
				nativeRotation = ActivityInfo.SCREEN_ORIENTATION_SENSOR_LANDSCAPE;
				break;
		}

		if (getRequestedOrientation() != nativeRotation) {
			Log.i(TAG, "Changing requested rotation to " + rot + " ('" + rotString + "') (" + cause + ")");
			setRequestedOrientation(nativeRotation);
		} else {
			Log.i(TAG, "Rotation already set.");
		}
	}

	// The setting is per orientation. During a rotation the native side still has the old one (it follows
	// the surface size), so say which one we mean.
	private boolean useImmersive(int orientation) {
		boolean portrait = orientation == Configuration.ORIENTATION_PORTRAIT;
		String immersive = NativeApp.queryConfig(portrait ? "immersiveModePortrait" : "immersiveModeLandscape");
		return immersive.equals("1");
	}

	private void updateSystemUiVisibility() {
		updateSystemUiVisibility(getResources().getConfiguration().orientation);
	}

	@SuppressLint("InlinedApi")
	private void updateSystemUiVisibility(int orientation) {
		Window window = getWindow();

		WindowInsetsControllerCompat controller = WindowCompat.getInsetsController(getWindow(), getWindow().getDecorView());

		if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
			// Tell Android to use light icons on the bars.
			controller.setAppearanceLightStatusBars(false);
			controller.setAppearanceLightNavigationBars(false);
		}
		if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
			// This tells Android to not add any automatic shadows.
			window.setStatusBarContrastEnforced(false);
			window.setNavigationBarContrastEnforced(true);  // we do want this on the nav bar, for now.
		}

		// setStatusBarColor makes a binder call (setTaskDescription) even when the color doesn't change,
		// and this runs on every focus and configuration change. That call has been slow enough to ANR.
		if (window.getStatusBarColor() != Color.TRANSPARENT) {
			window.setStatusBarColor(Color.TRANSPARENT);
		}
		if (window.getNavigationBarColor() != 0x80000000) {
			window.setNavigationBarColor(0x80000000);
		}

		controller.setSystemBarsBehavior(
			WindowInsetsControllerCompat.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
		);

		// We always hide the status bar in landscape. In split screen and other multi-window modes the system
		// shows the bars anyway, so leave room for them.
		final boolean multiWindow = Build.VERSION.SDK_INT >= Build.VERSION_CODES.N && isInMultiWindowMode();
		final boolean immersive = useImmersive(orientation);
		statusBarsHidden = !multiWindow && (immersive || orientation == Configuration.ORIENTATION_LANDSCAPE);
		navigationBarsHidden = !multiWindow && immersive;
		if (statusBarsHidden) {
			controller.hide(WindowInsetsCompat.Type.statusBars());
		} else {
			controller.show(WindowInsetsCompat.Type.statusBars());
		}
		if (navigationBarsHidden) {
			controller.hide(WindowInsetsCompat.Type.navigationBars());
		} else {
			controller.show(WindowInsetsCompat.Type.navigationBars());
		}
		// With LAYOUT_STABLE the insets may not change, so the listener wouldn't pick up what we hid.
		if (mSurfaceView != null) {
			ViewCompat.requestApplyInsets(mSurfaceView);
		}

		surfaceManager.updateDisplayMeasurements();
	}

	// Before Android 11, the bars are hidden with view flags, and the system can show them again while we still
	// want them hidden (reported on an Xperia XZ1 on Android 9 at startup, where toggling the setting off and on
	// fixed it). Swipes don't come here: with IMMERSIVE_STICKY they don't change the flags.
	@SuppressWarnings("deprecation")
	private void watchSystemBarsLegacy() {
		if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
			return;
		}
		final View decorView = getWindow().getDecorView();
		decorView.setOnSystemUiVisibilityChangeListener(visibility -> {
			reportedSystemUiVisibility = visibility;
			if (hiddenBarsShown() == 0) {
				return;
			}
			if (rehideAttempts >= MAX_REHIDE_ATTEMPTS) {
				Log.w(TAG, "System bars shown again (visibility " + Integer.toHexString(visibility) + "), giving up hiding them");
				return;
			}
			Log.i(TAG, "System bars we hid are shown (visibility " + Integer.toHexString(visibility) + "), hiding them again");
			decorView.removeCallbacks(rehideSystemBars);
			decorView.postDelayed(rehideSystemBars, 500);
		});
	}

	// The flags of the bars we want hidden that the system last reported as shown.
	@SuppressWarnings("deprecation")
	private int hiddenBarsShown() {
		int hideFlags = (navigationBarsHidden ? View.SYSTEM_UI_FLAG_HIDE_NAVIGATION : 0) | (statusBarsHidden ? View.SYSTEM_UI_FLAG_FULLSCREEN : 0);
		return hideFlags & ~reportedSystemUiVisibility;
	}

	@SuppressWarnings("deprecation")
	private void rehideSystemBars() {
		if (isDestroyed() || !hasWindowFocus()) {
			// onWindowFocusChanged applies them when we get focus back.
			return;
		}
		// Hidden again since (by a focus change, or our own clear-and-set below).
		if (hiddenBarsShown() == 0) {
			return;
		}
		rehideAttempts++;
		View decorView = getWindow().getDecorView();
		int hideFlags = (navigationBarsHidden ? View.SYSTEM_UI_FLAG_HIDE_NAVIGATION : 0) | (statusBarsHidden ? View.SYSTEM_UI_FLAG_FULLSCREEN : 0);
		int flags = decorView.getSystemUiVisibility();
		if ((flags & hideFlags) == hideFlags) {
			// Our flags still say hidden, so setting them again wouldn't reach the window manager (the view only
			// reports changes). Clear them, and set them again after the next layout.
			decorView.setSystemUiVisibility(flags & ~hideFlags);
			decorView.postDelayed(updateSystemUiVisibilityRunnable, 100);
			return;
		}
		updateSystemUiVisibility();
	}

	// Makes this the activity that owns the native side.
	private void takeOver() {
		activityNumber = ++activityCounter;
		PpssppActivity previous = currentActivity.get();
		currentActivity = new WeakReference<>(this);
		if (previous == null) {
			Log.i(TAG, "Activity #" + activityNumber + " created" + (initialized ? ", adopting the native side left running" : ""));
		} else if (previous.isDestroyed()) {
			Log.i(TAG, "Activity #" + activityNumber + " replaces #" + previous.activityNumber + ", which is destroyed");
		} else {
			// The finish() and quick relaunch case. Fine, but the old one's lifecycle calls from here on are worth seeing.
			Log.w(TAG, "Activity #" + activityNumber + " replaces #" + previous.activityNumber + ", which is still alive (finishing: " + previous.isFinishing() + ")");
		}
	}

	private boolean isCurrent() {
		return currentActivity.get() == this;
	}

	// True if this activity owns the native side, otherwise logs that it skipped what.
	private boolean checkCurrent(String what) {
		if (isCurrent()) {
			return true;
		}
		PpssppActivity current = currentActivity.get();
		Log.w(TAG, "Activity #"
