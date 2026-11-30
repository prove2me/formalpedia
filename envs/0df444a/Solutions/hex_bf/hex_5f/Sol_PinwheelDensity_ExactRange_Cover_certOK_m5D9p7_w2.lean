-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:40.789255+00:00
-- url     : https://prove2.me/submissions/f331c540-c924-44c1-a2ad-3151c1116647

import Definitions.hex_c1.hex_7d.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W2 = true := by decide +kernel
