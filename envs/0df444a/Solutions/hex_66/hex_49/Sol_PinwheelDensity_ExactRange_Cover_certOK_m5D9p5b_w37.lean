-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.830174+00:00
-- url     : https://prove2.me/submissions/6bab8b2a-ba57-4f2f-93b3-e6ad07139752

import Definitions.hex_a0.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW37 = true := by decide +kernel
