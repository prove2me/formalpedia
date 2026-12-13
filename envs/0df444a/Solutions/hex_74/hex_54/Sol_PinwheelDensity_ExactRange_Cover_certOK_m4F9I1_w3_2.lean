-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I1_w3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:44.303096+00:00
-- url     : https://prove2.me/submissions/8fff34ab-0989-455f-848d-483578ebd6ec

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e0.hex_e0.Def_PinwheelDensity_ExactRange_Cert_m4F9I1_w3
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I1W3 = true := by
  first | rfl | decide
