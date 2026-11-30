-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w57
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:10.471699+00:00
-- url     : https://prove2.me/submissions/811c5452-2d04-49f6-8180-409ec9688962

import Definitions.hex_a0.hex_6d.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w57

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W57 = true := by decide +kernel
