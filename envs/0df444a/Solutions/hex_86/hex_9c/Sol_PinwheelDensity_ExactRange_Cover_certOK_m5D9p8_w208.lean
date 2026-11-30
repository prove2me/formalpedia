-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w208
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.986278+00:00
-- url     : https://prove2.me/submissions/3ad6c7a8-5556-40b0-921f-b51aff7e05d2

import Definitions.hex_07.hex_30.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w208

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W208 = true := by decide +kernel
