-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w77
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:44:27.981707+00:00
-- url     : https://prove2.me/submissions/1d865771-5489-4c2f-a6e3-14627e83c469

import Definitions.hex_48.hex_14.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w77

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W77 = true := by decide +kernel
