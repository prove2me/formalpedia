-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w89
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:06.917426+00:00
-- url     : https://prove2.me/submissions/cf0481f1-58c9-48f4-829b-209dd9a72988

import Definitions.hex_e5.hex_c3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w89

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W89 = true := by decide +kernel
