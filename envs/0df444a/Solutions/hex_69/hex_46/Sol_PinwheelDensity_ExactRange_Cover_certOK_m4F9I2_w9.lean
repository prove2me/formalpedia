-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:05:15.156702+00:00
-- url     : https://prove2.me/submissions/e00f3424-4859-4040-a905-32333e084523

import Definitions.hex_c6.hex_87.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W9 = true := by decide +kernel
