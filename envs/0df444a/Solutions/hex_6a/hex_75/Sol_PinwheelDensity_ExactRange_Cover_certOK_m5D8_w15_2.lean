-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:20.935669+00:00
-- url     : https://prove2.me/submissions/53f5a2dd-018d-48f5-b7cb-5853c3f627e0

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_31.hex_18.Def_PinwheelDensity_ExactRange_Cert_m5D8_w15
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W15 = true := by
  first | rfl | decide
