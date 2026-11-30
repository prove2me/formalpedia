-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w71
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:01.683707+00:00
-- url     : https://prove2.me/submissions/9f82358a-5a90-4130-8578-5ab474fa603c

import Definitions.hex_3f.hex_f3.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w71

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W71 = true := by decide +kernel
