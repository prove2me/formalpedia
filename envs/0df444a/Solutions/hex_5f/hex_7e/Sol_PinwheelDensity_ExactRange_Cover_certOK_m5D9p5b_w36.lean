-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:06.169135+00:00
-- url     : https://prove2.me/submissions/d2c20a5f-e571-40f9-8379-e871fd629eb3

import Definitions.hex_b9.hex_d1.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW36 = true := by decide +kernel
