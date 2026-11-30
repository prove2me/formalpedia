-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w125
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.555333+00:00
-- url     : https://prove2.me/submissions/44655875-6850-4310-9e74-bf593b91440c

import Definitions.hex_5a.hex_d6.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w125

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W125 = true := by decide +kernel
