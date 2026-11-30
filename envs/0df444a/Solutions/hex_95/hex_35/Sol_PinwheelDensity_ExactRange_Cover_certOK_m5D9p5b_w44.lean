-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:11.84955+00:00
-- url     : https://prove2.me/submissions/7b47ce4e-5967-47ee-8587-7cce2fe73dfe

import Definitions.hex_75.hex_59.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW44 = true := by decide +kernel
