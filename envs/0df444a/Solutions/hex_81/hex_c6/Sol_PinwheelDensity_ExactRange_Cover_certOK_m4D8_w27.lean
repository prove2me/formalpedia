-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:23.997161+00:00
-- url     : https://prove2.me/submissions/dedd0e32-b3d5-4d6b-b7fa-db08c33b5867

import Definitions.hex_4e.hex_24.Def_PinwheelDensity_ExactRange_Cert_m4D8_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W27 = true := by decide +kernel
