-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:18.777861+00:00
-- url     : https://prove2.me/submissions/c65f002f-040c-4f8a-9d6e-a155640b6a25

import Definitions.hex_87.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W38 = true := by decide +kernel
