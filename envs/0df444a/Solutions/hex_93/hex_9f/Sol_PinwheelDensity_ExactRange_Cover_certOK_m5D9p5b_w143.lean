-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w143
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.497151+00:00
-- url     : https://prove2.me/submissions/ea8b35ff-72e2-4bf8-8574-7c2e9903f320

import Definitions.hex_58.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w143

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW143 = true := by decide +kernel
