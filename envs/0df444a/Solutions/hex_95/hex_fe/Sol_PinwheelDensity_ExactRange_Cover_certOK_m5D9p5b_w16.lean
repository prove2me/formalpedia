-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:26:47.226272+00:00
-- url     : https://prove2.me/submissions/5a4d62de-3de0-4147-9e58-4cae234ca850

import Definitions.hex_ec.hex_b6.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w16

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW16 = true := by decide +kernel
