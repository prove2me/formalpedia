-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:43.545903+00:00
-- url     : https://prove2.me/submissions/40b09245-9d15-43ed-bb0c-43f8ae3da3f5

import Definitions.hex_0b.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W3 = true := by decide +kernel
