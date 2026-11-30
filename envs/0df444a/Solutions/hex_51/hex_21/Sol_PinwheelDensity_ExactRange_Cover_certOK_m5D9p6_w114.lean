-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w114
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.166941+00:00
-- url     : https://prove2.me/submissions/c50b8b17-9d39-4d97-8628-a5d2e1bdff3c

import Definitions.hex_f3.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w114

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W114 = true := by decide +kernel
