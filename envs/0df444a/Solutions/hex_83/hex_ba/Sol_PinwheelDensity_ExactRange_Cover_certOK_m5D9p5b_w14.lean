-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:47.273032+00:00
-- url     : https://prove2.me/submissions/c96672a2-4ce0-40b3-94bf-4bdb3ffb50eb

import Definitions.hex_ca.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW14 = true := by decide +kernel
