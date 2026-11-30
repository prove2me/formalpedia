-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w51
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:11.735015+00:00
-- url     : https://prove2.me/submissions/d20e637a-b649-4122-89cd-03a8bd94bd4a

import Definitions.hex_75.hex_96.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w51

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW51 = true := by decide +kernel
