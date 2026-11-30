-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.794128+00:00
-- url     : https://prove2.me/submissions/abbeddb5-f110-433e-b8e9-b4bdac62e9ef

import Definitions.hex_47.hex_64.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W43 = true := by decide +kernel
