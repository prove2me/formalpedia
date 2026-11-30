-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:38:41.137693+00:00
-- url     : https://prove2.me/submissions/53a02fb0-75c6-4d79-af6c-0e630f0def70

import Definitions.hex_9c.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W1 = true := by decide +kernel
