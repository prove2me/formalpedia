-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w76
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:41:40.702063+00:00
-- url     : https://prove2.me/submissions/145b163d-43a8-439c-896f-02f94632b2fb

import Definitions.hex_d2.hex_27.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w76

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW76 = true := by decide +kernel
