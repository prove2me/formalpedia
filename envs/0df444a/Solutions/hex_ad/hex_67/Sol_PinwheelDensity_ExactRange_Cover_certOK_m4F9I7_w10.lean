-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:03.196121+00:00
-- url     : https://prove2.me/submissions/a7442c18-a9dd-4ccc-88a8-fda437456ee1

import Definitions.hex_0f.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W10 = true := by decide +kernel
