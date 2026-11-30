-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:07:14.958072+00:00
-- url     : https://prove2.me/submissions/53026a75-54bf-4793-a042-0f55a0a04462

import Definitions.hex_55.hex_2f.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w44

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW44 = true := by decide +kernel
