-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w38
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:13:32.038076+00:00
-- url     : https://prove2.me/submissions/a0ab94fc-4766-434e-91ed-7249efc01bfa

import Definitions.hex_df.hex_11.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w38

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W38 = true := by decide +kernel
