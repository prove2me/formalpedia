-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w17
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.899731+00:00
-- url     : https://prove2.me/submissions/cc92bc16-e93b-4551-bef5-3ec58879da93

import Definitions.hex_67.hex_29.Def_PinwheelDensity_ExactRange_Cert_m4D9_w17

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W17 = true := by decide +kernel
