-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:17:31.354273+00:00
-- url     : https://prove2.me/submissions/28e1438d-fef0-407d-a91a-c08950af7944

import Definitions.hex_f5.hex_1d.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW25 = true := by decide +kernel
