-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:13.158134+00:00
-- url     : https://prove2.me/submissions/c4c9d767-6933-4ccc-a1e8-1a84ccf0ab73

import Definitions.hex_ae.hex_ec.Def_PinwheelDensity_ExactRange_Cert_m4D8_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W31 = true := by decide +kernel
