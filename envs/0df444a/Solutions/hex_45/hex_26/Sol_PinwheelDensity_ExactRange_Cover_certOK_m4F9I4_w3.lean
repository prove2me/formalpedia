-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I4_w3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:08:16.073268+00:00
-- url     : https://prove2.me/submissions/7fd7306c-4766-4302-9a5a-79ccf9c21c56

import Definitions.hex_a8.hex_9a.Def_PinwheelDensity_ExactRange_Cert_m4F9I4_w3

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I4W3 = true := by decide +kernel
