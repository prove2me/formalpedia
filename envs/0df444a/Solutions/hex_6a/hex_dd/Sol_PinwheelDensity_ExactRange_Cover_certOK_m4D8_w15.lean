-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:19.488224+00:00
-- url     : https://prove2.me/submissions/1227cdd0-d08b-43f3-860c-7991c522478a

import Definitions.hex_2a.hex_22.Def_PinwheelDensity_ExactRange_Cert_m4D8_w15

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W15 = true := by decide +kernel
