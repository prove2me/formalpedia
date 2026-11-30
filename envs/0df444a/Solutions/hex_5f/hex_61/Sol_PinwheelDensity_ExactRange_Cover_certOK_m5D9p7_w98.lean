-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w98
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.911535+00:00
-- url     : https://prove2.me/submissions/273c8f7b-d1c6-4a51-96f5-a0024c769670

import Definitions.hex_fe.hex_6e.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w98

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W98 = true := by decide +kernel
