-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:12.600193+00:00
-- url     : https://prove2.me/submissions/190fde1a-8164-45ef-8c0c-98d7fcfb74ed

import Definitions.hex_af.hex_0f.Def_PinwheelDensity_ExactRange_Cert_m4D8_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W48 = true := by decide +kernel
