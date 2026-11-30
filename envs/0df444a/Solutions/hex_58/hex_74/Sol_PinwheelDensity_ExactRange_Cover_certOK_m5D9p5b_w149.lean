-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w149
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:13:12.384566+00:00
-- url     : https://prove2.me/submissions/4bd1fe57-4cad-4720-9cef-b2d8dba0e3ac

import Definitions.hex_fc.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w149

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW149 = true := by decide +kernel
