-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w177
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.613289+00:00
-- url     : https://prove2.me/submissions/a753ce63-f4a7-424b-97be-e354bf8bafa0

import Definitions.hex_39.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w177

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W177 = true := by decide +kernel
