-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:16:36.036978+00:00
-- url     : https://prove2.me/submissions/3c55593b-6d26-4576-bb07-b658bd8e73e5

import Definitions.hex_8b.hex_35.Def_PinwheelDensity_ExactRange_Cert_m4D9_w7

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W7 = true := by decide +kernel
