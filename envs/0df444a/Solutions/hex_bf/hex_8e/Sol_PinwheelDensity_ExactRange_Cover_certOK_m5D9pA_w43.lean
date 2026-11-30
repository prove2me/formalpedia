-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:40:05.973796+00:00
-- url     : https://prove2.me/submissions/e91b5c12-8556-459b-8ff7-45bc09066f12

import Definitions.hex_cf.hex_4c.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW43 = true := by decide +kernel
