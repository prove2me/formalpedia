-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w103
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:31:09.484459+00:00
-- url     : https://prove2.me/submissions/9547ad59-91da-431b-8f31-8ab17eb809e8

import Definitions.hex_f6.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w103

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W103 = true := by decide +kernel
