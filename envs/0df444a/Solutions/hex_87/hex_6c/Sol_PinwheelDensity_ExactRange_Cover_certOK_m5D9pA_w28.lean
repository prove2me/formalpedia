-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:07:14.920129+00:00
-- url     : https://prove2.me/submissions/ae4359d0-55f8-4b0f-9ecf-5a6cf359ebc5

import Definitions.hex_f2.hex_bc.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW28 = true := by decide +kernel
