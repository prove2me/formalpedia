-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:17:55.135914+00:00
-- url     : https://prove2.me/submissions/5b3bc07f-839b-4f3e-a227-51aef4ea09f9

import Definitions.hex_f1.hex_3b.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W42 = true := by decide +kernel
