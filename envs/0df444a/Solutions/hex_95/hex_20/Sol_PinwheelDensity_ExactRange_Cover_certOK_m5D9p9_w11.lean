-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:42:22.39123+00:00
-- url     : https://prove2.me/submissions/9ff54db4-e465-45d4-802e-8b498ad33037

import Definitions.hex_05.hex_50.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w11

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W11 = true := by decide +kernel
