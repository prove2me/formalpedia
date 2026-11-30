-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w68
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.143883+00:00
-- url     : https://prove2.me/submissions/df611940-725e-4e8a-931e-d9bab57a467d

import Definitions.hex_4f.hex_1c.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w68

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W68 = true := by decide +kernel
