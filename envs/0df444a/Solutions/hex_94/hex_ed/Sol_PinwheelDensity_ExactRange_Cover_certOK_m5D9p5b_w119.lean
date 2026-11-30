-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w119
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:32.621253+00:00
-- url     : https://prove2.me/submissions/1213335e-5525-4bb7-bd13-aa4aeeb71333

import Definitions.hex_41.hex_0d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w119

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW119 = true := by decide +kernel
