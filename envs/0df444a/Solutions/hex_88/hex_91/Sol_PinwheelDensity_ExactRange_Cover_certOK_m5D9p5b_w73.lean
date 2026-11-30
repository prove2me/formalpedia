-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w73
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:11.842742+00:00
-- url     : https://prove2.me/submissions/470d1d57-5ed6-45fd-a0e7-08861c911d01

import Definitions.hex_82.hex_34.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w73

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW73 = true := by decide +kernel
