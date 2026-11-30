-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:39:09.976321+00:00
-- url     : https://prove2.me/submissions/d770b7b6-af93-4987-977e-19eb6c6014e0

import Definitions.hex_41.hex_38.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W55 = true := by decide +kernel
