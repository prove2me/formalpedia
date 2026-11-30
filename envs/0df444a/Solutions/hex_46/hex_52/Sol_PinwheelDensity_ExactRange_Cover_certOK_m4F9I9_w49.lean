-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:35:58.692892+00:00
-- url     : https://prove2.me/submissions/e56c00af-806c-40a5-af43-23fae5910b11

import Definitions.hex_7a.hex_63.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W49 = true := by decide +kernel
