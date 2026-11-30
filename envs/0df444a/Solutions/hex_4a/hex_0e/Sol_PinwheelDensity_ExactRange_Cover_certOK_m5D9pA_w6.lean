-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:09:05.577141+00:00
-- url     : https://prove2.me/submissions/c80cfc0f-4b95-4c91-8f6b-b130cec042a7

import Definitions.hex_ed.hex_5f.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW6 = true := by decide +kernel
