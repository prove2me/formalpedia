-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:10:42.286889+00:00
-- url     : https://prove2.me/submissions/e33ffbf0-8892-41b1-8b71-04413620c3d4

import Definitions.hex_3c.hex_46.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w12

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W12 = true := by decide +kernel
