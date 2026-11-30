-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w140
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:13.09406+00:00
-- url     : https://prove2.me/submissions/31f31bf4-b655-46b6-8214-6128eb7da664

import Definitions.hex_0b.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w140

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W140 = true := by decide +kernel
