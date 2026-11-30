-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:21:32.695156+00:00
-- url     : https://prove2.me/submissions/dd3a99e1-3afc-44c2-b647-00009dc34445

import Definitions.hex_b3.hex_de.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w46

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p5bW46 = true := by decide +kernel
