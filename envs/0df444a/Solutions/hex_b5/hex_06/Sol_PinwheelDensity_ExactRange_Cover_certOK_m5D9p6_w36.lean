-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w36
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:06.774304+00:00
-- url     : https://prove2.me/submissions/44f6966a-3231-48f4-a4f7-d037ca8ac2e1

import Definitions.hex_f3.hex_81.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w36

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W36 = true := by decide +kernel
