-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5F9I1_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:06:50.220812+00:00
-- url     : https://prove2.me/submissions/6a6bd5c6-1baf-44cc-85bd-7d1659198390

import Definitions.hex_e9.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5F9I1_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5F9I1W1 = true := by decide +kernel
