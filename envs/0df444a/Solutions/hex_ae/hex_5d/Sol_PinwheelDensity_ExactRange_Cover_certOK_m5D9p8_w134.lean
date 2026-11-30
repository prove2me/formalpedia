-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w134
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.582631+00:00
-- url     : https://prove2.me/submissions/d71515cd-68d8-446f-be3f-7576474e1e04

import Definitions.hex_16.hex_3d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w134

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W134 = true := by decide +kernel
