-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w53
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:46.421756+00:00
-- url     : https://prove2.me/submissions/47e18f48-4773-4873-9cb7-f8fba887b32c

import Definitions.hex_ba.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w53

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW53 = true := by decide +kernel
