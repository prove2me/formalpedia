-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w149
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:38.835128+00:00
-- url     : https://prove2.me/submissions/e67d3531-5f9f-45cc-ba61-952d449443cf

import Definitions.hex_bb.hex_06.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w149

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W149 = true := by decide +kernel
