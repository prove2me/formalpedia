-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w135
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:47.112579+00:00
-- url     : https://prove2.me/submissions/d533eeb5-11c1-42c4-99ed-532b2c662317

import Definitions.hex_eb.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w135

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W135 = true := by decide +kernel
