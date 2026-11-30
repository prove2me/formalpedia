-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.507954+00:00
-- url     : https://prove2.me/submissions/5c282744-4c65-4910-b3ac-2dd8232b389f

import Definitions.hex_35.hex_ca.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w19

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I8W19 = true := by decide +kernel
