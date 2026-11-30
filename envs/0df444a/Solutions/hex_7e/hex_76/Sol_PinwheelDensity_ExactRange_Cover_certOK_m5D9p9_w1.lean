-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:51.093123+00:00
-- url     : https://prove2.me/submissions/62d7b701-3b08-4d4c-b928-c538e2ed901b

import Definitions.hex_91.hex_c4.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w1

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W1 = true := by decide +kernel
