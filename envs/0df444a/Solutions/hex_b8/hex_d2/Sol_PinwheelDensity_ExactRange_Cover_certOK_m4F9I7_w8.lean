-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.173333+00:00
-- url     : https://prove2.me/submissions/05d1bca3-718c-454e-913a-14127b89fd22

import Definitions.hex_0e.hex_5a.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w8

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W8 = true := by decide +kernel
