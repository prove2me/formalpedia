-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:31.332699+00:00
-- url     : https://prove2.me/submissions/10ab190b-5d81-4975-8203-ad53ff9489ac

import Definitions.hex_c7.hex_f7.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w13

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W13 = true := by decide +kernel
