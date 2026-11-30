-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w43
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:48:44.995506+00:00
-- url     : https://prove2.me/submissions/c7856625-d08d-47e8-9b36-322a29b2039f

import Definitions.hex_66.hex_39.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w43

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W43 = true := by decide +kernel
