-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w206
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:33:48.260137+00:00
-- url     : https://prove2.me/submissions/73e7b9c6-56ac-4455-99af-a595cfce68da

import Definitions.hex_a4.hex_80.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w206

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W206 = true := by decide +kernel
