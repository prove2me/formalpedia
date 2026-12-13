-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D8_w0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:13.046462+00:00
-- url     : https://prove2.me/submissions/103642b2-ef1a-4ca2-af9a-fbfe31e655d4

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_0f.hex_56.Def_PinwheelDensity_ExactRange_Cert_m5D8_w0
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D8W0 = true := by
  first | rfl | decide
