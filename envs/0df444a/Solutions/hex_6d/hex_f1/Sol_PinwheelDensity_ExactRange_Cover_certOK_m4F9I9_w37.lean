-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w37
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:33:27.064672+00:00
-- url     : https://prove2.me/submissions/ce5bf48a-30e7-4a68-958d-bac6e1dccc1d

import Definitions.hex_bd.hex_87.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w37

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W37 = true := by decide +kernel
