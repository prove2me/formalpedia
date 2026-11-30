-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:28:46.888663+00:00
-- url     : https://prove2.me/submissions/0a665437-aa8c-4fd7-9152-89f06b54dc69

import Definitions.hex_ac.hex_22.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w20

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p9W20 = true := by decide +kernel
