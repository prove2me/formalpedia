-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:52:27.993572+00:00
-- url     : https://prove2.me/submissions/421b75df-47b4-41e7-993f-1185908650be

import Definitions.hex_a4.hex_29.Def_PinwheelDensity_ExactRange_Cert_m5D8_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W37 = true := by decide +kernel
