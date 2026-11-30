-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:11.564135+00:00
-- url     : https://prove2.me/submissions/1b23cc3f-1915-47b7-b80e-ae36de650ced

import Definitions.hex_8b.hex_45.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW2 = true := by decide +kernel
