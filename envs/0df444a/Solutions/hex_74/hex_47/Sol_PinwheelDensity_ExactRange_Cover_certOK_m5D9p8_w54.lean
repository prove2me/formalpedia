-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w54
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:13.833835+00:00
-- url     : https://prove2.me/submissions/f1a76f8d-4966-4d2d-93a8-5b96da688e70

import Definitions.hex_15.hex_e4.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w54

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W54 = true := by decide +kernel
