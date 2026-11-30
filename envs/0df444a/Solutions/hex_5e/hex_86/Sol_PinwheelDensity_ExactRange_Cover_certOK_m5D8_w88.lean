-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w88
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:27.972374+00:00
-- url     : https://prove2.me/submissions/61e077c8-cf62-4ff8-ac6f-e82bace34ade

import Definitions.hex_22.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m5D8_w88

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W88 = true := by decide +kernel
