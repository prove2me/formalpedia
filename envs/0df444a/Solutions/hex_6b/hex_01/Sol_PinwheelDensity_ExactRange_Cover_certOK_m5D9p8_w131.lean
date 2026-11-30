-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w131
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.542979+00:00
-- url     : https://prove2.me/submissions/680a063f-5960-4ef4-befb-6d058de64af4

import Definitions.hex_79.hex_c3.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w131

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W131 = true := by decide +kernel
