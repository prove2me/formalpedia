-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w98
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:35:06.84405+00:00
-- url     : https://prove2.me/submissions/04deaa1e-5879-40f5-81e7-0cc9c524a33f

import Definitions.hex_55.hex_0d.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w98

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W98 = true := by decide +kernel
