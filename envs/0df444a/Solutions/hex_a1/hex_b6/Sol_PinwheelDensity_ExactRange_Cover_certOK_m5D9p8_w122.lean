-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w122
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.464994+00:00
-- url     : https://prove2.me/submissions/d9bb5564-c065-4897-aa4c-473881d2ae01

import Definitions.hex_7c.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w122

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W122 = true := by decide +kernel
