-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p9_w3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:42.595104+00:00
-- url     : https://prove2.me/submissions/82dc4d27-1229-49fc-8b2b-507d92d491fc

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_50.hex_23.Def_PinwheelDensity_ExactRange_Cert_m5D9p9_w3
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p9W3 = true := by
  first | rfl | decide
