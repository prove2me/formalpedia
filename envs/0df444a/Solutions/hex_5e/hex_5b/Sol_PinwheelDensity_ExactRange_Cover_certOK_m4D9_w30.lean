-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w30
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:35.213923+00:00
-- url     : https://prove2.me/submissions/b14fee9a-d9c7-46ba-968c-c1a91d2cd74f

import Definitions.hex_2b.hex_6f.Def_PinwheelDensity_ExactRange_Cert_m4D9_w30

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4D9W30 = true := by decide +kernel
