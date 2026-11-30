-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w65
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.426893+00:00
-- url     : https://prove2.me/submissions/3d896452-cd73-4aad-a694-569981407513

import Definitions.hex_5b.hex_c0.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w65

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W65 = true := by decide +kernel
