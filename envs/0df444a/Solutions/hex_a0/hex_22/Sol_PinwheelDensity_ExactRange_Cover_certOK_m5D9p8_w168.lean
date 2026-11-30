-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w168
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:06.001629+00:00
-- url     : https://prove2.me/submissions/1c5541c7-ef46-4a07-9c86-a71c540cb3ab

import Definitions.hex_bd.hex_c5.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w168

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W168 = true := by decide +kernel
