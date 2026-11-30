-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w172
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:38.473164+00:00
-- url     : https://prove2.me/submissions/a8813a80-bc4a-434a-ba63-4851a91e6d0f

import Definitions.hex_10.hex_61.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w172

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W172 = true := by decide +kernel
