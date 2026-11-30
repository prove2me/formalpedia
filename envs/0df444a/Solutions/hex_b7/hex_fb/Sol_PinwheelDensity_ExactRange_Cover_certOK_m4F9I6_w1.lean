-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.508287+00:00
-- url     : https://prove2.me/submissions/d5e7253e-d685-482f-8d13-cf313102ee31

import Definitions.hex_4b.hex_81.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W1 = true := by decide +kernel
