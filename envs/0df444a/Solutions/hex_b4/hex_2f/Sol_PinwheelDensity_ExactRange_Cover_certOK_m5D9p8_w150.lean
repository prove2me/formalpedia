-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w150
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.508645+00:00
-- url     : https://prove2.me/submissions/640af147-0cb9-4a80-80be-72c8e86fab79

import Definitions.hex_e5.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w150

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W150 = true := by decide +kernel
