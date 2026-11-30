-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w63
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:25:48.729762+00:00
-- url     : https://prove2.me/submissions/b982b90c-9103-4531-a740-4645fd2a6fd5

import Definitions.hex_2b.hex_08.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w63

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W63 = true := by decide +kernel
