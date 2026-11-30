-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w78
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:36.014371+00:00
-- url     : https://prove2.me/submissions/3b0160d7-562f-4158-82e8-a44b04bf3b54

import Definitions.hex_46.hex_dc.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w78

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W78 = true := by decide +kernel
