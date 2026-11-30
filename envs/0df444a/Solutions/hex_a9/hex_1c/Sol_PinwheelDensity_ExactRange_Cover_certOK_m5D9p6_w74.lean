-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w74
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.56279+00:00
-- url     : https://prove2.me/submissions/3e54079d-3804-4091-b9aa-ec65130c8765

import Definitions.hex_15.hex_46.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w74

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W74 = true := by decide +kernel
