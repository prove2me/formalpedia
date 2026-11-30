-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p4_w70
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:30:57.085263+00:00
-- url     : https://prove2.me/submissions/46bc6e99-f08b-44d7-8874-164eb8806c9a

import Definitions.hex_b9.hex_30.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_w70

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p4W70 = true := by decide +kernel
