-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:24:07.696944+00:00
-- url     : https://prove2.me/submissions/49435eae-f1c9-4200-ad55-8a199f8df1d0

import Definitions.hex_b9.hex_19.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w5

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W5 = true := by decide +kernel
