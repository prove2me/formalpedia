-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.555623+00:00
-- url     : https://prove2.me/submissions/f628c081-062b-4d19-a466-50f313cc45d1

import Definitions.hex_0c.hex_0b.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W21 = true := by decide +kernel
