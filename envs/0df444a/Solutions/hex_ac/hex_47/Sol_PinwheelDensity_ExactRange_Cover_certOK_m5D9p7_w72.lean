-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w72
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:42.556593+00:00
-- url     : https://prove2.me/submissions/3b2b9395-0492-4d2e-b97f-4f89a6a73a1f

import Definitions.hex_cc.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w72

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W72 = true := by decide +kernel
