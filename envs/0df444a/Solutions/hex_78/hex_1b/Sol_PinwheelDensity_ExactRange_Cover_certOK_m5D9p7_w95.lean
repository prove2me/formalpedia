-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w95
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:47.8189+00:00
-- url     : https://prove2.me/submissions/35ee9834-c078-4924-95f6-e7d293573747

import Definitions.hex_29.hex_15.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w95

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W95 = true := by decide +kernel
