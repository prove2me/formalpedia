-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I6_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:01.892378+00:00
-- url     : https://prove2.me/submissions/c709cc82-51c1-4966-a185-21c82434f646

import Definitions.hex_bc.hex_68.Def_PinwheelDensity_ExactRange_Cert_m4F9I6_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I6W30 = true := by decide +kernel
