-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.556779+00:00
-- url     : https://prove2.me/submissions/08b4cbf7-1253-4aea-8d4e-10e4b7fc5148

import Definitions.hex_ee.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W26 = true := by decide +kernel
