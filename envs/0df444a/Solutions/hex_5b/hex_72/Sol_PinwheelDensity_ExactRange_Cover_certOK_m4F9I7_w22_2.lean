-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:34.874966+00:00
-- url     : https://prove2.me/submissions/443d15c4-92d3-4535-97f1-ec4907aaf319

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_78.hex_a7.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w22
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I7W22 = true := by
  first | rfl | decide
