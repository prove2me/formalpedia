-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:55.684359+00:00
-- url     : https://prove2.me/submissions/5b286077-ab24-4551-8317-9b688e070514

import Definitions.hex_4e.hex_08.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W25 = true := by decide +kernel
