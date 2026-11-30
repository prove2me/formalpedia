-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w150
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.439074+00:00
-- url     : https://prove2.me/submissions/1615fbea-4af9-4ad8-8201-236e23026c03

import Definitions.hex_70.hex_f4.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w150

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW150 = true := by decide +kernel
