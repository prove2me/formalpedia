-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:39.236145+00:00
-- url     : https://prove2.me/submissions/8b0055b1-0686-412c-b67f-d96c6c1c8caa

import Definitions.hex_89.hex_fe.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W28 = true := by decide +kernel
