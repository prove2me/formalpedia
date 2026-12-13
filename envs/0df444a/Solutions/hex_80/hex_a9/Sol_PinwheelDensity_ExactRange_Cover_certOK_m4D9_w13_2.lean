-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4D9_w13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:12:23.202628+00:00
-- url     : https://prove2.me/submissions/cdd6f9e2-001c-4b28-8b39-cfed39972861

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d4.hex_f2.Def_PinwheelDensity_ExactRange_Cert_m4D9_w13
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4D9W13 = true := by
  first | rfl | decide
