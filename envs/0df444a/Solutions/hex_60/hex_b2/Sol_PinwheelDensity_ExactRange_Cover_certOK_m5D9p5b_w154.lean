-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w154
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:29:25.692717+00:00
-- url     : https://prove2.me/submissions/cb8933a5-49c6-4144-937f-dae9dbc5c860

import Definitions.hex_9e.hex_9b.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w154

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW154 = true := by decide +kernel
