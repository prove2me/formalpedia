-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w28
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:28:21.906269+00:00
-- url     : https://prove2.me/submissions/9b0c57a3-b821-4000-bc14-04d97b0e47da

import Definitions.hex_90.hex_be.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w28

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W28 = true := by decide +kernel
