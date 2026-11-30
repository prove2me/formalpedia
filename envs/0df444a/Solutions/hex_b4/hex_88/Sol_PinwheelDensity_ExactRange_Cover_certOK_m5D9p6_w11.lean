-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:51.144264+00:00
-- url     : https://prove2.me/submissions/f8666cde-53af-4277-9d26-6a698770b8a1

import Definitions.hex_9f.hex_ea.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W11 = true := by decide +kernel
