-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D8_w45
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:56:10.998219+00:00
-- url     : https://prove2.me/submissions/4e9c7fcb-ed53-4873-b5bf-1d1d476f1911

import Definitions.hex_a4.hex_53.Def_PinwheelDensity_ExactRange_Cert_m4D8_w45

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D8W45 = true := by decide +kernel
