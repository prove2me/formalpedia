-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w129
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.201717+00:00
-- url     : https://prove2.me/submissions/1dd6ff01-2673-4763-9695-a19f9106850c

import Definitions.hex_71.hex_99.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w129

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W129 = true := by decide +kernel
