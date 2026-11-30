-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:37.710434+00:00
-- url     : https://prove2.me/submissions/36e4f1e6-c477-482c-9589-e39fdf0d579b

import Definitions.hex_4a.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D8_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W9 = true := by decide +kernel
