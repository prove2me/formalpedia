-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w143
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:38.563935+00:00
-- url     : https://prove2.me/submissions/c23b10a8-1c55-48b8-be98-ff369c5827c9

import Definitions.hex_8a.hex_e7.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w143

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W143 = true := by decide +kernel
