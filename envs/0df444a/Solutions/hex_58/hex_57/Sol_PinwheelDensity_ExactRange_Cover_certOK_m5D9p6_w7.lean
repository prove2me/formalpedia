-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:36:46.20306+00:00
-- url     : https://prove2.me/submissions/503c1a3c-0dda-41e4-8faf-9f87db19840e

import Definitions.hex_55.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W7 = true := by decide +kernel
