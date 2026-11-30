-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:56.581151+00:00
-- url     : https://prove2.me/submissions/da56fb5a-a58b-461c-8f8a-d9db5c617a69

import Definitions.hex_87.hex_43.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W30 = true := by decide +kernel
