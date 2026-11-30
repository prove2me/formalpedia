-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.10717+00:00
-- url     : https://prove2.me/submissions/20014455-95b8-4e07-a61b-89e7c866c2a8

import Definitions.hex_b8.hex_ae.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W2 = true := by decide +kernel
