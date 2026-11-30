-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w138
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:22:59.85878+00:00
-- url     : https://prove2.me/submissions/6c9e28fe-61ac-4782-ba65-c5626a13b3ca

import Definitions.hex_cd.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w138

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W138 = true := by decide +kernel
