-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w25
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:44.950725+00:00
-- url     : https://prove2.me/submissions/ea31c855-7c40-4b59-8f3c-4c4d057d05d1

import Definitions.hex_1f.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w25

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W25 = true := by decide +kernel
