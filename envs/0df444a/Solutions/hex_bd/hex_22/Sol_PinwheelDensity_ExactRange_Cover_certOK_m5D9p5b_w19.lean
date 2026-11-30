-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:41.812216+00:00
-- url     : https://prove2.me/submissions/20a70084-c224-4cc0-b78a-c91c62b1377d

import Definitions.hex_b3.hex_f8.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW19 = true := by decide +kernel
