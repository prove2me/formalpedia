-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w61
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:11.841878+00:00
-- url     : https://prove2.me/submissions/bf66b849-f874-4d83-9d77-28ca2061443e

import Definitions.hex_f7.hex_85.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w61

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW61 = true := by decide +kernel
