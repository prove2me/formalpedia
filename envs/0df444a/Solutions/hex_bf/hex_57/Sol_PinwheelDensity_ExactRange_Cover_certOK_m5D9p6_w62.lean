-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w62
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:45.717382+00:00
-- url     : https://prove2.me/submissions/fad8a5dc-1f3c-4b05-b537-70f9a2c2d5f1

import Definitions.hex_f8.hex_2a.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w62

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W62 = true := by decide +kernel
