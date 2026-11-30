-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:58:23.024645+00:00
-- url     : https://prove2.me/submissions/bf7638c2-75c2-4f31-9985-31730c0deced

import Definitions.hex_b9.hex_a8.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W27 = true := by decide +kernel
