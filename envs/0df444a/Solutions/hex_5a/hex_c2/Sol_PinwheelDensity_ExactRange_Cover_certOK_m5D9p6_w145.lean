-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w145
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.172681+00:00
-- url     : https://prove2.me/submissions/9e49a20e-1857-42a3-98c9-b26e9ad6c8b5

import Definitions.hex_ed.hex_74.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w145

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W145 = true := by decide +kernel
