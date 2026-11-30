-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w27
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:14.331131+00:00
-- url     : https://prove2.me/submissions/4f603a4e-5625-4b90-9f65-b2782f5972f7

import Definitions.hex_e4.hex_27.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w27

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W27 = true := by decide +kernel
