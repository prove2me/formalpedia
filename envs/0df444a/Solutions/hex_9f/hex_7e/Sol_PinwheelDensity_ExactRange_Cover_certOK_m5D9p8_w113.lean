-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w113
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:00.86413+00:00
-- url     : https://prove2.me/submissions/bf50898b-f137-4fdc-b375-fc477137fbd6

import Definitions.hex_ca.hex_74.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w113

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W113 = true := by decide +kernel
