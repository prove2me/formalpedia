-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w33
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:07.48783+00:00
-- url     : https://prove2.me/submissions/477b9209-b3ed-4eae-bdae-a9e9d8001e95

import Definitions.hex_52.hex_33.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w33

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W33 = true := by decide +kernel
