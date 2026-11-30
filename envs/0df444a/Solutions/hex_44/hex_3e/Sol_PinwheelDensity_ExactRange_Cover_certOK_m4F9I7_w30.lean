-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:09.738188+00:00
-- url     : https://prove2.me/submissions/dd046884-f9d4-4c5a-879f-df11c9ccf477

import Definitions.hex_9e.hex_d3.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W30 = true := by decide +kernel
