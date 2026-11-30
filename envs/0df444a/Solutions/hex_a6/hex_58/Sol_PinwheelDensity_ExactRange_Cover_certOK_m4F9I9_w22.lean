-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:42:30.066132+00:00
-- url     : https://prove2.me/submissions/bffbc6c6-d2a9-4614-9ae0-0751d14bcfb6

import Definitions.hex_bf.hex_a6.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w22

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I9W22 = true := by decide +kernel
