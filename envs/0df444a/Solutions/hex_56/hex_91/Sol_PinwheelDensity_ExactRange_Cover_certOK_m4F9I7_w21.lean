-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:13.61756+00:00
-- url     : https://prove2.me/submissions/08028448-fbda-41ff-9026-7fbcc857c067

import Definitions.hex_d0.hex_4a.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W21 = true := by decide +kernel
