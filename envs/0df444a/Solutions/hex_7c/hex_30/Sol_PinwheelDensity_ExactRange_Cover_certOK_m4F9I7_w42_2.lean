-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I7_w42
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:19:34.629193+00:00
-- url     : https://prove2.me/submissions/e3e6c26e-dcc3-408b-9417-8c5c0611e39a

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_de.hex_b0.Def_PinwheelDensity_ExactRange_Cert_m4F9I7_w42
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I7W42 = true := by
  first | rfl | decide
