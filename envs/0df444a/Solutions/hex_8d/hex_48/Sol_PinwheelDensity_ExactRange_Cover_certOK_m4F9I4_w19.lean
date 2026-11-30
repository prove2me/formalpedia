-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:11:10.950902+00:00
-- url     : https://prove2.me/submissions/1f9bf7af-2221-4ffe-bbf0-dd05bad5c594

import Definitions.hex_50.hex_25.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W19 = true := by decide +kernel
