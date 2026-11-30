-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:03.060924+00:00
-- url     : https://prove2.me/submissions/48f9e3f8-00f0-4836-84af-a543776abf15

import Definitions.hex_65.hex_f8.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W20 = true := by decide +kernel
