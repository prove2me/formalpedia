-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:29.923511+00:00
-- url     : https://prove2.me/submissions/e7f9cbf5-d463-4dca-ad96-bc9e711c693e

import Definitions.hex_0a.hex_94.Def_PinwheelDensity_ExactRange_Cert_m4D8_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W29 = true := by decide +kernel
