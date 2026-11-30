-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w60
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:36.050706+00:00
-- url     : https://prove2.me/submissions/256e86ed-e020-47b8-a290-1e263b3dcb65

import Definitions.hex_05.hex_e1.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w60

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W60 = true := by decide +kernel
