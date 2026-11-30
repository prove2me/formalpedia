-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w106
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.377221+00:00
-- url     : https://prove2.me/submissions/1a155510-a59a-48f9-a053-2eb1f0f28e16

import Definitions.hex_60.hex_15.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w106

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W106 = true := by decide +kernel
