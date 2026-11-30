-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:09.334144+00:00
-- url     : https://prove2.me/submissions/eb74b917-c7cb-47a7-b0c7-552cb18585e0

import Definitions.hex_45.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m4D8_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W17 = true := by decide +kernel
