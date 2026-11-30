-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I3b_w39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:10:00.529731+00:00
-- url     : https://prove2.me/submissions/58b26838-92db-4d12-863f-7fc2e6311efd

import Definitions.hex_bb.hex_b5.Def_PinwheelDensity_ExactRange_Cert_m4F9I3b_w39

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I3bW39 = true := by decide +kernel
