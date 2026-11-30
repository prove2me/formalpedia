-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I10_w18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:42:35.088301+00:00
-- url     : https://prove2.me/submissions/563851a6-8da9-412d-9a3b-b7a8e1eec6d0

import Definitions.hex_06.hex_74.Def_PinwheelDensity_ExactRange_Cert_m4F9I10_w18

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I10W18 = true := by decide +kernel
