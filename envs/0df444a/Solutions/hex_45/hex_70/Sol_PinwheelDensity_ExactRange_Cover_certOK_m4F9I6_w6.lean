-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:51.837067+00:00
-- url     : https://prove2.me/submissions/59a025cf-7a1c-46b9-80e5-2da0ae63d07d

import Definitions.hex_ab.hex_4b.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w6

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W6 = true := by decide +kernel
