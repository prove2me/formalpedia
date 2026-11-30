-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:44:40.120623+00:00
-- url     : https://prove2.me/submissions/3883f919-160d-4f2d-b7df-278db957d985

import Definitions.hex_98.hex_71.Def_PinwheelDensity_ExactRange_Cert_m5D8_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W31 = true := by decide +kernel
