-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_w1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:44.071649+00:00
-- url     : https://prove2.me/submissions/2434504a-fd41-4dc8-9ee2-105e14a18e93

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_b1.hex_88.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w1
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I1W1 = true := by
  first | rfl | decide
