-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w136
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:27:02.348914+00:00
-- url     : https://prove2.me/submissions/3a818e26-8d0f-4c24-b478-6597474a0bd6

import Definitions.hex_cd.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w136

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW136 = true := by decide +kernel
