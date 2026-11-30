-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:11.401157+00:00
-- url     : https://prove2.me/submissions/bafc108b-14eb-4868-9533-c0d8156471e0

import Definitions.hex_14.hex_89.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W34 = true := by decide +kernel
