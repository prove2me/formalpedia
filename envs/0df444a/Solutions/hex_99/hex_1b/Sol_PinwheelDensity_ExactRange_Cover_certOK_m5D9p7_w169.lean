-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w169
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:14.497825+00:00
-- url     : https://prove2.me/submissions/046895ba-c63a-446b-a6cd-66bb29590643

import Definitions.hex_83.hex_00.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w169

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W169 = true := by decide +kernel
