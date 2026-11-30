-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I5_w31
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:41:28.36598+00:00
-- url     : https://prove2.me/submissions/657aec51-5c2a-4460-9e77-0c4b5bc6fca7

import Definitions.hex_86.hex_c8.Def_PinwheelDensity_ExactRange_Cert_m4F9I5_w31

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I5W31 = true := by decide +kernel
