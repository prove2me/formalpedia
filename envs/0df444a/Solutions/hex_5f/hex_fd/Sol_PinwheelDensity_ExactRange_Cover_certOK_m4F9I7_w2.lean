-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:20:59.471007+00:00
-- url     : https://prove2.me/submissions/eea498ea-1000-4470-b02c-ba4c1af566d9

import Definitions.hex_db.hex_e3.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W2 = true := by decide +kernel
