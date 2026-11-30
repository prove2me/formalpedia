-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:37:35.363108+00:00
-- url     : https://prove2.me/submissions/eb400d4e-e271-49f4-8172-7911e80e91d0

import Definitions.hex_dd.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW9 = true := by decide +kernel
