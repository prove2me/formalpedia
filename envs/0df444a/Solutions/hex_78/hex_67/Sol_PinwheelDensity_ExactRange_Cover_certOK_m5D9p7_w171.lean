-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p7_w171
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:42:46.453389+00:00
-- url     : https://prove2.me/submissions/fcd4a744-53c8-42f3-949d-7ac05f17eef5

import Definitions.hex_f5.hex_1a.Def_PinwheelDensity_ExactRange_Cert_m5D9p7_w171

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p7W171 = true := by decide +kernel
