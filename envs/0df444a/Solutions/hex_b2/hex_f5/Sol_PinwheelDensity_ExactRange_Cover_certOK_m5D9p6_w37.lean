-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:37:05.429774+00:00
-- url     : https://prove2.me/submissions/2eeb3aa8-c95a-49ea-bfc8-9e4aba519953

import Definitions.hex_4b.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W37 = true := by decide +kernel
