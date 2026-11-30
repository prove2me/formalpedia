-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w48
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:17.592806+00:00
-- url     : https://prove2.me/submissions/3c02ce49-3b30-4f97-b39e-55046be12ccb

import Definitions.hex_5b.hex_77.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w48

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W48 = true := by decide +kernel
