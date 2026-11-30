-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w140
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:37.700838+00:00
-- url     : https://prove2.me/submissions/9fee6300-45be-4337-8ab1-2b8861950f74

import Definitions.hex_5f.hex_3a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w140

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W140 = true := by decide +kernel
