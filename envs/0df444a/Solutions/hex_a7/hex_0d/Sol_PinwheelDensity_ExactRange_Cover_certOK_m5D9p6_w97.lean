-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w97
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:50.721445+00:00
-- url     : https://prove2.me/submissions/130e5ad0-75d6-45c0-bbc5-f06d2cb04f84

import Definitions.hex_66.hex_51.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w97

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W97 = true := by decide +kernel
