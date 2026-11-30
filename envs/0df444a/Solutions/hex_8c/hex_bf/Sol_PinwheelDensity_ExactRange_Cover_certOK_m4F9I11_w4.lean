-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:14.259568+00:00
-- url     : https://prove2.me/submissions/f491476f-50f7-4b9b-b594-96091fb2d3e3

import Definitions.hex_5f.hex_13.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W4 = true := by decide +kernel
