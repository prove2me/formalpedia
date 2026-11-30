-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w101
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:03.578787+00:00
-- url     : https://prove2.me/submissions/3f960bba-ee62-490b-8e79-5732eb860a30

import Definitions.hex_4a.hex_2d.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w101

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W101 = true := by decide +kernel
