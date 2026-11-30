-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:24:12.045238+00:00
-- url     : https://prove2.me/submissions/ceab30f0-7768-44c4-8f22-0b2aca5dc283

import Definitions.hex_09.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w14

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W14 = true := by decide +kernel
