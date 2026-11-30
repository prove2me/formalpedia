-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w93
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:02.678506+00:00
-- url     : https://prove2.me/submissions/d81908db-1650-44c2-a3fc-06c734eb6417

import Definitions.hex_b5.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w93

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W93 = true := by decide +kernel
