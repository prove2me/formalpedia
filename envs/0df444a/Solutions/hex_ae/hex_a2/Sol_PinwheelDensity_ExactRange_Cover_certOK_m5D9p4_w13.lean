-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:22.315038+00:00
-- url     : https://prove2.me/submissions/9343e89e-5b92-4307-8fd8-3304b4016f43

import Definitions.hex_a6.hex_41.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W13 = true := by decide +kernel
