-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:02.527768+00:00
-- url     : https://prove2.me/submissions/27ba731c-2017-44dd-b025-ec3fd3664e89

import Definitions.hex_ed.hex_99.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W3 = true := by decide +kernel
