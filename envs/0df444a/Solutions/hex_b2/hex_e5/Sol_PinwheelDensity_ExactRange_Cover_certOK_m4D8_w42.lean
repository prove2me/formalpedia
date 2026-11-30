-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:07.388275+00:00
-- url     : https://prove2.me/submissions/6ce2d46d-fa72-4830-925b-8b1cefc9d095

import Definitions.hex_14.hex_28.Def_PinwheelDensity_ExactRange_Cert_m4D8_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W42 = true := by decide +kernel
