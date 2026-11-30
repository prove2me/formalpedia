-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:23:34.08645+00:00
-- url     : https://prove2.me/submissions/7a981696-00aa-4ebc-9629-894031cfa382

import Definitions.hex_f4.hex_fc.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W2 = true := by decide +kernel
