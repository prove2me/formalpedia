-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:44:39.956209+00:00
-- url     : https://prove2.me/submissions/7cd21ed8-c664-4bb0-bade-078773ba9a83

import Definitions.hex_42.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m5D8_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W19 = true := by decide +kernel
