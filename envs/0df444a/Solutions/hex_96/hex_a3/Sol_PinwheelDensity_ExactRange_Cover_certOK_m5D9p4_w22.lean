-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:11.798907+00:00
-- url     : https://prove2.me/submissions/37e4af0c-d13c-4d86-929d-fbcdd98c6c16

import Definitions.hex_4b.hex_9f.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W22 = true := by decide +kernel
