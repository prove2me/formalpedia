-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w162
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.345195+00:00
-- url     : https://prove2.me/submissions/c4471a8d-3837-43ad-8012-bb1e70dc077e

import Definitions.hex_35.hex_1f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w162

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW162 = true := by decide +kernel
