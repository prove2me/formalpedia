-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w32
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:31.985351+00:00
-- url     : https://prove2.me/submissions/33c67fde-3a21-4bb9-aa90-3b1257bb80dc

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_dd.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m4D9_w32
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W32 = true := by
  first | rfl | decide
