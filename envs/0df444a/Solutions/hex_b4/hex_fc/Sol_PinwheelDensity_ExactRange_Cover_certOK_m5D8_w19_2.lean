-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:21.194834+00:00
-- url     : https://prove2.me/submissions/96c2969c-932a-4aec-8235-162ae8d5ee68

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_42.hex_eb.Def_PinwheelDensity_ExactRange_Cert_m5D8_w19
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W19 = true := by
  first | rfl | decide
