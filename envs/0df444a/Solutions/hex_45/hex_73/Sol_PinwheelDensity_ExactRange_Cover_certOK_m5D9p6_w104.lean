-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w104
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:09:55.078796+00:00
-- url     : https://prove2.me/submissions/272502e7-6054-40fc-a62b-f637e4d13d2d

import Definitions.hex_74.hex_72.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w104

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W104 = true := by decide +kernel
