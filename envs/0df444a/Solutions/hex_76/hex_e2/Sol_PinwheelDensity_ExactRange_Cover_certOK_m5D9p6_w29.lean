-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w29
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:19.936127+00:00
-- url     : https://prove2.me/submissions/d1c225d9-38ec-474a-b00e-7b9ef0096863

import Definitions.hex_77.hex_f6.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w29

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W29 = true := by decide +kernel
