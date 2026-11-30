-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w54
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.646224+00:00
-- url     : https://prove2.me/submissions/c586670c-3eeb-46cc-981e-fa6a47330f0d

import Definitions.hex_10.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w54

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W54 = true := by decide +kernel
