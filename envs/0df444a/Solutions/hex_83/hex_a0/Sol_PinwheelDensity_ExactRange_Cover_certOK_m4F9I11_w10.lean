-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I11_w10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:24.334526+00:00
-- url     : https://prove2.me/submissions/4ac10f07-59e5-4cd1-9d3a-3882e750dca2

import Definitions.hex_13.hex_f6.Def_PinwheelDensity_ExactRange_Cert_m4F9I11_w10

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I11W10 = true := by decide +kernel
