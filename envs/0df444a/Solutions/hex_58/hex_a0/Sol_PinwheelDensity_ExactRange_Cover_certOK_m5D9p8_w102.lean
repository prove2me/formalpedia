-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w102
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.610903+00:00
-- url     : https://prove2.me/submissions/9a6f0435-1ae2-4574-b313-5d5cfabcb853

import Definitions.hex_60.hex_8f.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w102

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W102 = true := by decide +kernel
