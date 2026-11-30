-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w108
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:36:18.980119+00:00
-- url     : https://prove2.me/submissions/6fc7dae2-9374-47d8-bc2a-ff031c1ca8f1

import Definitions.hex_6e.hex_3f.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w108

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W108 = true := by decide +kernel
