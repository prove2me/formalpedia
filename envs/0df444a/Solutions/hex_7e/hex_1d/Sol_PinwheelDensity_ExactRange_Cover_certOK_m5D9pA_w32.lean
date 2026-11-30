-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9pA_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:40:06.804944+00:00
-- url     : https://prove2.me/submissions/65b801f0-c487-4a47-a77c-32b9d0fae7bf

import Definitions.hex_78.hex_0d.Def_PinwheelDensity_ExactRange_Cert_m5D9pA_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9pAW32 = true := by decide +kernel
