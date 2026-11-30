-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w21
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:41:24.08714+00:00
-- url     : https://prove2.me/submissions/6674a741-384d-4ab9-809d-9b5aff458f68

import Definitions.hex_82.hex_ad.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w21

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW21 = true := by decide +kernel
