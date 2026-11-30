-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:17:59.540781+00:00
-- url     : https://prove2.me/submissions/51d7a3ea-c178-49c5-8b75-b8a2166e8a91

import Definitions.hex_3f.hex_b8.Def_PinwheelDensity_ExactRange_Cert_m4D9_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W5 = true := by decide +kernel
