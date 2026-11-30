-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:44.370007+00:00
-- url     : https://prove2.me/submissions/64f792d2-bf08-4893-84c1-9ba40fd88026

import Definitions.hex_85.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W9 = true := by decide +kernel
