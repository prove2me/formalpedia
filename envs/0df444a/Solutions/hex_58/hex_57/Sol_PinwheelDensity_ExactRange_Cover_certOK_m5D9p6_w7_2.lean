-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.792241+00:00
-- url     : https://prove2.me/submissions/32381ef3-a51b-44bc-bf05-b7dc248984e4

import Definitions.hex_55.hex_7a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W7 = true := by decide +kernel
