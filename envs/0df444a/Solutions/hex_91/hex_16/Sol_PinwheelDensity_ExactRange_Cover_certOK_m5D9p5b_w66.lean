-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w66
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:38:09.583888+00:00
-- url     : https://prove2.me/submissions/e564eaa6-e95c-4675-8b55-bc1dd54b77d2

import Definitions.hex_f8.hex_8c.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w66

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW66 = true := by decide +kernel
