-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w58
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:53.833041+00:00
-- url     : https://prove2.me/submissions/9babaf04-8ae3-41f4-b9db-4d7c0e7de29c

import Definitions.hex_20.hex_1e.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w58

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W58 = true := by decide +kernel
