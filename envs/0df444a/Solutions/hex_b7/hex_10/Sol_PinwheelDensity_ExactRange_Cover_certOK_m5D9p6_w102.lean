-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w102
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:10.984031+00:00
-- url     : https://prove2.me/submissions/60b68f1e-8b57-41dd-8fba-92969db08083

import Definitions.hex_b4.hex_a4.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w102

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W102 = true := by decide +kernel
