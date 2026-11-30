-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:24:07.587897+00:00
-- url     : https://prove2.me/submissions/dee2ae0f-42e1-4d02-bfe9-6a03f23be7d0

import Definitions.hex_49.hex_8b.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W19 = true := by decide +kernel
