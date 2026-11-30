-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w69
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.565739+00:00
-- url     : https://prove2.me/submissions/7be26261-bf48-4b80-ad5c-55c3fbc559fa

import Definitions.hex_1c.hex_ac.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w69

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW69 = true := by decide +kernel
