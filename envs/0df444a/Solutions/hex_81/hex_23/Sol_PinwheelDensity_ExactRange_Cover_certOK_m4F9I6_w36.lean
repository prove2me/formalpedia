-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.883686+00:00
-- url     : https://prove2.me/submissions/18c98a78-0d03-433c-9bfc-7c7af569de6f

import Definitions.hex_cf.hex_41.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W36 = true := by decide +kernel
