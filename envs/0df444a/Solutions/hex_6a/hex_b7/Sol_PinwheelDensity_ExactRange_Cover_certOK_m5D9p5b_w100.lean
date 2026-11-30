-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w100
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:08.856141+00:00
-- url     : https://prove2.me/submissions/9ad275af-a5cd-45da-88f6-4018382ad138

import Definitions.hex_cf.hex_af.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w100

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW100 = true := by decide +kernel
