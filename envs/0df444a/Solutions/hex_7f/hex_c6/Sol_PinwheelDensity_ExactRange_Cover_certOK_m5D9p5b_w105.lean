-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w105
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.440799+00:00
-- url     : https://prove2.me/submissions/a5ebce22-dc5a-48b0-92a9-9c2cc389226c

import Definitions.hex_ff.hex_78.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w105

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW105 = true := by decide +kernel
