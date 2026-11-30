-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w72
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:42:06.808128+00:00
-- url     : https://prove2.me/submissions/8a96d4e3-bd1c-40fc-8e99-ad5df53614f7

import Definitions.hex_43.hex_37.Def_PinwheelDensity_ExactRange_Cert_m5D8_w72

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W72 = true := by decide +kernel
