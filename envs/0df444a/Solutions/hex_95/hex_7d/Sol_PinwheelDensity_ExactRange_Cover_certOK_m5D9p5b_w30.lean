-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:18:38.186126+00:00
-- url     : https://prove2.me/submissions/37e8feba-2d09-4430-a315-478804ab1e21

import Definitions.hex_b6.hex_7f.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW30 = true := by decide +kernel
