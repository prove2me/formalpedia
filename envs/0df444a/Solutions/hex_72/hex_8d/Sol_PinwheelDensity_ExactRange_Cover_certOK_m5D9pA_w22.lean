-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:09:05.737428+00:00
-- url     : https://prove2.me/submissions/25e4c98a-3fc9-49e9-99d4-2f83a3e7a441

import Definitions.hex_08.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW22 = true := by decide +kernel
