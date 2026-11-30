-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:02.476809+00:00
-- url     : https://prove2.me/submissions/36cb0565-f8e3-4e04-a7b8-1bfbb29a15d3

import Definitions.hex_e3.hex_3b.Def_PinwheelDensity_ExactRange_Cert_m4D8_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W3 = true := by decide +kernel
