-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w189
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:46.16453+00:00
-- url     : https://prove2.me/submissions/280227aa-1d7b-485e-b373-f232916175b4

import Definitions.hex_3b.hex_bf.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w189

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W189 = true := by decide +kernel
