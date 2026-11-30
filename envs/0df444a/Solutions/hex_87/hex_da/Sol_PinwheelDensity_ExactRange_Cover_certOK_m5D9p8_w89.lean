-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w89
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.74886+00:00
-- url     : https://prove2.me/submissions/5f6c9c85-a8b2-47bb-8ad2-56d0be2ea99c

import Definitions.hex_12.hex_ff.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w89

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W89 = true := by decide +kernel
