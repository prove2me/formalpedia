-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.604339+00:00
-- url     : https://prove2.me/submissions/7516e39b-31d2-4e83-b1bc-8fb3c4d48355

import Definitions.hex_1a.hex_0b.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W10 = true := by decide +kernel
