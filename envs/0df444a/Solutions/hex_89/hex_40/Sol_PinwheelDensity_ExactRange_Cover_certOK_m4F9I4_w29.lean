-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:25.68579+00:00
-- url     : https://prove2.me/submissions/f3e5957b-9494-4117-9973-458d32a35eec

import Definitions.hex_ac.hex_63.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W29 = true := by decide +kernel
