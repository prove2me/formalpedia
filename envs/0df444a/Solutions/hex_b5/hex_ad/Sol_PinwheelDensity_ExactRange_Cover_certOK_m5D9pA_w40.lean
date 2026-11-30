-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w40
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:35:29.648656+00:00
-- url     : https://prove2.me/submissions/042bc4c6-8712-4781-9193-a775fe490327

import Definitions.hex_d2.hex_32.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w40

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW40 = true := by decide +kernel
