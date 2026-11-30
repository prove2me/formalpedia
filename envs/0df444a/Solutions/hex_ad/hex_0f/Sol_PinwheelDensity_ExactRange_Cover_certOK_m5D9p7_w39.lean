-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:51.9113+00:00
-- url     : https://prove2.me/submissions/e53492df-7ac7-469c-a378-9a65bde3dce3

import Definitions.hex_c3.hex_a3.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W39 = true := by decide +kernel
