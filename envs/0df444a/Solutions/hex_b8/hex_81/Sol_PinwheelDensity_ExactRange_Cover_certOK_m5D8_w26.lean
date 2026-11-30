-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w26
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:56:53.166179+00:00
-- url     : https://prove2.me/submissions/07e74a32-c83b-492d-aca7-2647a48a8e48

import Definitions.hex_89.hex_cf.Def_PinwheelDensity_ExactRange_Cert_m5D8_w26

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W26 = true := by decide +kernel
