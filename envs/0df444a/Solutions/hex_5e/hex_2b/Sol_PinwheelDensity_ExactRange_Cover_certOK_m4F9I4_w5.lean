-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.559134+00:00
-- url     : https://prove2.me/submissions/fd0b7fe3-7994-402b-837b-b14e6e24d3f2

import Definitions.hex_d3.hex_bc.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W5 = true := by decide +kernel
