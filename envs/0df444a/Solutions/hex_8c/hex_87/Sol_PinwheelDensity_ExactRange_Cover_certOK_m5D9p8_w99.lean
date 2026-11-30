-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w99
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:00.039132+00:00
-- url     : https://prove2.me/submissions/5a51ac2d-e512-4ddb-a60e-f9a37cc916b9

import Definitions.hex_56.hex_81.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w99

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W99 = true := by decide +kernel
