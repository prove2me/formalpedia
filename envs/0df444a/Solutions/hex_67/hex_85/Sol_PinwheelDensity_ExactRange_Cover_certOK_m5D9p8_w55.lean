-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:38.842753+00:00
-- url     : https://prove2.me/submissions/d8380ae7-a011-4c65-8eaa-5a35cd64a77d

import Definitions.hex_78.hex_fa.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W55 = true := by decide +kernel
