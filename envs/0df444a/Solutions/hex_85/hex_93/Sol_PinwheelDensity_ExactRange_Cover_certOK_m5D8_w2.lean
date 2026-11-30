-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:55:55.699544+00:00
-- url     : https://prove2.me/submissions/eba7dcac-e928-43a6-8cbb-72f77eee40e7

import Definitions.hex_bb.hex_f3.Def_PinwheelDensity_ExactRange_Cert_m5D8_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W2 = true := by decide +kernel
