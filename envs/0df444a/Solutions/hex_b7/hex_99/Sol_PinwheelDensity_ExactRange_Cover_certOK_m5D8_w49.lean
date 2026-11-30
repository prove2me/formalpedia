-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w49
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:28:39.726476+00:00
-- url     : https://prove2.me/submissions/b97d58b0-ee22-4dcb-9bcc-3515fcea4a96

import Definitions.hex_0e.hex_72.Def_PinwheelDensity_ExactRange_Cert_m5D8_w49

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D8W49 = true := by decide +kernel
