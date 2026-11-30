-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w138
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.373552+00:00
-- url     : https://prove2.me/submissions/97f63039-0425-4b26-ad05-c3a529a66cbd

import Definitions.hex_4e.hex_3d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w138

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW138 = true := by decide +kernel
