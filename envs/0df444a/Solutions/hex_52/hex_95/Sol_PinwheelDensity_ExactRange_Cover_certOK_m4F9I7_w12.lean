-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:09.659105+00:00
-- url     : https://prove2.me/submissions/cdda1e3f-5adb-4d57-928f-97d76434cb91

import Definitions.hex_f5.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W12 = true := by decide +kernel
