-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w201
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:34:01.065252+00:00
-- url     : https://prove2.me/submissions/d3bf12d9-cef8-4f9b-a0de-a061c17f3b5f

import Definitions.hex_78.hex_54.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w201

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W201 = true := by decide +kernel
