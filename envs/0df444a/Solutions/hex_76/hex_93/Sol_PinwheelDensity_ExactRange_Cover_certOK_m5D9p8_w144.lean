-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w144
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:00.582189+00:00
-- url     : https://prove2.me/submissions/374d90f4-8ca3-4a7b-b9e3-b148984130db

import Definitions.hex_17.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w144

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W144 = true := by decide +kernel
