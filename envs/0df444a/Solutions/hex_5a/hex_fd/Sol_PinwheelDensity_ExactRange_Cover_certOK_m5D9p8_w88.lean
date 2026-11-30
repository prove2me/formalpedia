-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w88
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:45.166236+00:00
-- url     : https://prove2.me/submissions/e06a491d-fee4-4369-9d33-8ad2802194c4

import Definitions.hex_f7.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w88

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W88 = true := by decide +kernel
