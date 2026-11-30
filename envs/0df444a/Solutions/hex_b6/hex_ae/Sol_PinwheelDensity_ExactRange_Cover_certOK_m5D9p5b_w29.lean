-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:20:35.75119+00:00
-- url     : https://prove2.me/submissions/6321237d-4bda-4554-b4d6-7184443920c9

import Definitions.hex_ba.hex_62.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW29 = true := by decide +kernel
