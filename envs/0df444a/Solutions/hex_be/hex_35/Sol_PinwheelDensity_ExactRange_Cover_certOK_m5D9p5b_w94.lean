-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w94
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:32.183606+00:00
-- url     : https://prove2.me/submissions/a1f24d1f-bd5b-4fb1-a0bf-d3b25cd3b066

import Definitions.hex_ab.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w94

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW94 = true := by decide +kernel
