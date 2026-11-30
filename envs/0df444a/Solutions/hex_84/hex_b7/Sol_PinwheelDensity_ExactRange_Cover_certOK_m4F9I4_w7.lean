-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.600185+00:00
-- url     : https://prove2.me/submissions/73a7596f-c817-419c-8911-9a1314b1d062

import Definitions.hex_4e.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W7 = true := by decide +kernel
