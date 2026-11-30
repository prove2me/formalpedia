-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:46.520051+00:00
-- url     : https://prove2.me/submissions/7d0a72ba-d385-4ca6-b7a5-b43728c9b1cf

import Definitions.hex_25.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW7 = true := by decide +kernel
