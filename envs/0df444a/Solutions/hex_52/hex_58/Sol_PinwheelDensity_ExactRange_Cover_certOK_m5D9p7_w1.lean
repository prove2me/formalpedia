-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:42.289288+00:00
-- url     : https://prove2.me/submissions/64ac9b69-9bd0-42f1-9d40-20f3e69ff458

import Definitions.hex_4f.hex_0a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W1 = true := by decide +kernel
