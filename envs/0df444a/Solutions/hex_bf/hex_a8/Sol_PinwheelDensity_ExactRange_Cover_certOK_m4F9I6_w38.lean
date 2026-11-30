-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.872518+00:00
-- url     : https://prove2.me/submissions/df85312e-74ad-479a-8926-27af54589c7a

import Definitions.hex_5a.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W38 = true := by decide +kernel
