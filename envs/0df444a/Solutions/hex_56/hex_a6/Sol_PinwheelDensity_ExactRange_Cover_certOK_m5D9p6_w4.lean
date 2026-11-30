-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:15:26.722653+00:00
-- url     : https://prove2.me/submissions/b7680b98-e931-431a-acad-0b0fa35d499f

import Definitions.hex_6e.hex_8d.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W4 = true := by decide +kernel
