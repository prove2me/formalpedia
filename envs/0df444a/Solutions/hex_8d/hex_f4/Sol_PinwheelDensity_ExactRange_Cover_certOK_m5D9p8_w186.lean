-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p8_w186
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:26:04.880818+00:00
-- url     : https://prove2.me/submissions/e28b3e4b-17d1-48ec-9182-cfbaaf6c5c74

import Definitions.hex_fd.hex_9e.Def_PinwheelDensity_ExactRange_Cert_m5D9p8_w186

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM5D9p8W186 = true := by decide +kernel
