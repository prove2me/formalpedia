-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:47.965072+00:00
-- url     : https://prove2.me/submissions/82f08074-1199-4348-bea1-15eaf4c5278a

import Definitions.hex_67.hex_d2.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w34

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W34 = true := by decide +kernel
