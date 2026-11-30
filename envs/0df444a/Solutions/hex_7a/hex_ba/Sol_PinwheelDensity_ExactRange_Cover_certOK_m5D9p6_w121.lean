-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w121
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:37.84214+00:00
-- url     : https://prove2.me/submissions/871e7af9-ab9f-46ee-afc0-d69022421dd7

import Definitions.hex_0e.hex_11.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w121

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W121 = true := by decide +kernel
