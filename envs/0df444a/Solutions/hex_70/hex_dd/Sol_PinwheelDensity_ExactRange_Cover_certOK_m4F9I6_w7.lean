-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:11.703151+00:00
-- url     : https://prove2.me/submissions/c88a878e-b3ba-4d05-8c76-305bfefe7e6b

import Definitions.hex_b9.hex_7b.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W7 = true := by decide +kernel
