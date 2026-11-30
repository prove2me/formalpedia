-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p6_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:01.623749+00:00
-- url     : https://prove2.me/submissions/e1ea58be-e61f-4e7b-b4a9-0f8abfca59b5

import Definitions.hex_ff.hex_ef.Def_PinwheelDensity_ExactRange_Cert_m5D9p6_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p6W42 = true := by decide +kernel
