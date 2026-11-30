-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.51351+00:00
-- url     : https://prove2.me/submissions/0a49bbe6-6b4e-4086-b4ac-0cb52ab8b6ff

import Definitions.hex_32.hex_8e.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W17 = true := by decide +kernel
