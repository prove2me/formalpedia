-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:24:27.302467+00:00
-- url     : https://prove2.me/submissions/86f135dc-547a-4665-a30a-c98e88875d35

import Definitions.hex_f0.hex_33.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w4

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W4 = true := by decide +kernel
