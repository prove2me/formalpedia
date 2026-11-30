-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:10.145381+00:00
-- url     : https://prove2.me/submissions/ce6399eb-f2cd-4aa8-afda-b0949d5e4432

import Definitions.hex_6c.hex_b9.Def_PinwheelDensity_ExactRange_Cert_m4D8_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W25 = true := by decide +kernel
