-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w118
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:39:49.165184+00:00
-- url     : https://prove2.me/submissions/455779bf-5323-402a-834a-8dd0164ea361

import Definitions.hex_50.hex_bc.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w118

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W118 = true := by decide +kernel
