-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w160
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:10.701129+00:00
-- url     : https://prove2.me/submissions/9522916f-098c-4213-aa03-9c2dbde82ba0

import Definitions.hex_d2.hex_c6.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w160

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W160 = true := by decide +kernel
