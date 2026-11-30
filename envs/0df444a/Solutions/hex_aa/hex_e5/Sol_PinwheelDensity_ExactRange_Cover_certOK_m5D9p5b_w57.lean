-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w57
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.520701+00:00
-- url     : https://prove2.me/submissions/50891d5f-adc3-450e-adcd-e145e3a450c5

import Definitions.hex_4b.hex_4c.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w57

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW57 = true := by decide +kernel
