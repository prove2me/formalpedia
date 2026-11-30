-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:54.272185+00:00
-- url     : https://prove2.me/submissions/1c4e36b1-03be-4b57-94ce-aa5e161d58b1

import Definitions.hex_60.hex_d2.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW5 = true := by decide +kernel
