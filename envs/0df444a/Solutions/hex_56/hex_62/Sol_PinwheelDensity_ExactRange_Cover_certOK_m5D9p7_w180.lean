-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w180
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:41:13.54301+00:00
-- url     : https://prove2.me/submissions/8b626592-e2ca-4e89-b169-48bfbe727023

import Definitions.hex_f8.hex_30.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w180

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W180 = true := by decide +kernel
