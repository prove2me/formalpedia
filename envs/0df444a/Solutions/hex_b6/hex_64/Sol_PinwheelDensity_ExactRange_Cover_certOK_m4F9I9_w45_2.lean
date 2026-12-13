-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I9_w45
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:49.953733+00:00
-- url     : https://prove2.me/submissions/caa0d87b-eea9-48d8-abdd-b1cd91e4a16e

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_d1.hex_17.Def_PinwheelDensity_ExactRange_Cert_m4F9I9_w45
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I9W45 = true := by
  first | rfl | decide
