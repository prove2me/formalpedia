-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w147
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:13.343267+00:00
-- url     : https://prove2.me/submissions/05129456-18f9-40f8-80f5-b8685c7a1ead

import Definitions.hex_61.hex_81.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w147

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W147 = true := by decide +kernel
