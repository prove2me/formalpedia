-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w174
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.220654+00:00
-- url     : https://prove2.me/submissions/40f947ce-f63b-43d2-b444-ae6e37337957

import Definitions.hex_f1.hex_67.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w174

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W174 = true := by decide +kernel
