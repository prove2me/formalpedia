-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:35.297253+00:00
-- url     : https://prove2.me/submissions/0f45c77a-3ba2-4879-8cab-4c7a11789681

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0f.hex_ba.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w10
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I7W10 = true := by
  first | rfl | decide
