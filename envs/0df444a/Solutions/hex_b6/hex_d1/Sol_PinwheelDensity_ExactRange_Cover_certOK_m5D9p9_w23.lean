-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:13:52.881275+00:00
-- url     : https://prove2.me/submissions/e89b6755-24d7-4499-8401-67481239d3c1

import Definitions.hex_09.hex_67.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w23

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W23 = true := by decide +kernel
