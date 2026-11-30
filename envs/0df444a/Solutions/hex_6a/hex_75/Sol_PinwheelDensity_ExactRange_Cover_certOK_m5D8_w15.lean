-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:44:40.164352+00:00
-- url     : https://prove2.me/submissions/2e0322d8-92d5-47a0-ab11-369fafc7f175

import Definitions.hex_31.hex_18.Def_PinwheelDensity_ExactRange_Cert_m5D8_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W15 = true := by decide +kernel
