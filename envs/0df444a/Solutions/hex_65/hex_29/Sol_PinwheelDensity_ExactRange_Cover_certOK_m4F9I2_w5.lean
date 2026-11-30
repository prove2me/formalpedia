-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I2_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:06:43.080198+00:00
-- url     : https://prove2.me/submissions/dbebf40f-7509-4b04-8d4d-0d283eda4d6f

import Definitions.hex_c6.hex_19.Def_PinwheelDensity_ExactRange_Cert_m4F9I2_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I2W5 = true := by decide +kernel
