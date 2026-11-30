-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:30.54592+00:00
-- url     : https://prove2.me/submissions/0fbefeba-43e1-42fb-85ee-a8b5cb036390

import Definitions.hex_de.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w42

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem solution : PinwheelDensity.ExactRange.Cover.btOK PinwheelDensity.ExactRange.Cover.certM4F9I7W42 = true := by decide +kernel
