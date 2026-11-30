-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w134
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:06.16411+00:00
-- url     : https://prove2.me/submissions/bf7fd609-539c-4b5e-96c5-8844477eb835

import Definitions.hex_d0.hex_5e.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w134

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW134 = true := by decide +kernel
