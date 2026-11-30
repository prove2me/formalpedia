-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:28:17.657802+00:00
-- url     : https://prove2.me/submissions/9314aeda-1e73-4dd9-8512-09d7552bf347

import Definitions.hex_31.hex_98.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW14 = true := by decide +kernel
