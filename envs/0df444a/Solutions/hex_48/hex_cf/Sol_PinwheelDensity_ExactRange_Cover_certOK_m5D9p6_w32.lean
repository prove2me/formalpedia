-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w32
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:05.971022+00:00
-- url     : https://prove2.me/submissions/2bc79fc9-41cb-402b-bfa1-1db540175b68

import Definitions.hex_e6.hex_9c.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w32

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W32 = true := by decide +kernel
