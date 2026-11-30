-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:07.122782+00:00
-- url     : https://prove2.me/submissions/4b2b2222-d869-4cef-b0b3-407153570a62

import Definitions.hex_c1.hex_12.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W27 = true := by decide +kernel
