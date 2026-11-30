-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w104
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:47.646988+00:00
-- url     : https://prove2.me/submissions/c2fb97a7-df32-480a-a5c7-b4154779f04b

import Definitions.hex_12.hex_12.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w104

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W104 = true := by decide +kernel
