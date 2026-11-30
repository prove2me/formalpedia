-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w131
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.347035+00:00
-- url     : https://prove2.me/submissions/aaa2c3fe-b75f-408f-9fae-6cdae9422ab7

import Definitions.hex_d5.hex_52.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w131

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW131 = true := by decide +kernel
