-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w80
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:21:45.618131+00:00
-- url     : https://prove2.me/submissions/a2ab6c65-f751-4ca7-ba78-ba454c7018c9

import Definitions.hex_89.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D8_w80

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W80 = true := by decide +kernel
