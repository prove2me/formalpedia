-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w100
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:39.287594+00:00
-- url     : https://prove2.me/submissions/1efcf938-540a-4e0a-b8b4-804c2b475720

import Definitions.hex_04.hex_83.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w100

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W100 = true := by decide +kernel
