-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:05.06315+00:00
-- url     : https://prove2.me/submissions/8f7d20f0-b14d-4598-8797-d75b539c8b23

import Definitions.hex_45.hex_62.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W3 = true := by decide +kernel
