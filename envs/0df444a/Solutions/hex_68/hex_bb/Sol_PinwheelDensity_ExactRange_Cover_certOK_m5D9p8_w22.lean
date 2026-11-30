-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:03.175926+00:00
-- url     : https://prove2.me/submissions/3c5fb5cb-de20-4ff2-a9d1-9fd2ea326bd0

import Definitions.hex_6f.hex_15.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W22 = true := by decide +kernel
