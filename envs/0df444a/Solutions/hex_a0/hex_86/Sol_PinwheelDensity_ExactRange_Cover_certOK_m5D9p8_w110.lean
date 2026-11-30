-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w110
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:05.922816+00:00
-- url     : https://prove2.me/submissions/da1d9344-96a0-4b20-8793-65cd6964207d

import Definitions.hex_ea.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w110

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W110 = true := by decide +kernel
