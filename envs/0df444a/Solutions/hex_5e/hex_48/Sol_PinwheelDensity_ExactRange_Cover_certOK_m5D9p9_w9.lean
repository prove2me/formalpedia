-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:19:35.796423+00:00
-- url     : https://prove2.me/submissions/55f7dc8f-2585-42d2-82d2-4cbdb00ec8aa

import Definitions.hex_70.hex_d8.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w9

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W9 = true := by decide +kernel
