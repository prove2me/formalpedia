-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:05.8002+00:00
-- url     : https://prove2.me/submissions/f7308202-0739-4537-aa2b-801b9d75013b

import Definitions.hex_77.hex_b3.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W25 = true := by decide +kernel
