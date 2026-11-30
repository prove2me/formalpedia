-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:57:05.606147+00:00
-- url     : https://prove2.me/submissions/7260682a-14ea-40f8-a5ca-e0652c2f6a1b

import Definitions.hex_a3.hex_7c.Def_PinwheelDensity_ExactRange_Cert_m4D8_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W16 = true := by decide +kernel
