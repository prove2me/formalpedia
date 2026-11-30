-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:40:06.426073+00:00
-- url     : https://prove2.me/submissions/6e2ffc52-b6ee-4ef2-a9fb-f3cc7abebc3b

import Definitions.hex_51.hex_81.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW30 = true := by decide +kernel
