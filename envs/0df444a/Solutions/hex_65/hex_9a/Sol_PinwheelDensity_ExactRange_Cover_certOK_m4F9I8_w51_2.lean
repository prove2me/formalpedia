-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m4F9I8_w51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:16:51.862417+00:00
-- url     : https://prove2.me/submissions/b3b2e691-2b53-4602-9c6d-42c895e8ba58

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_5b.hex_25.Def_PinwheelDensity_ExactRange_Cert_m4F9I8_w51
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM4F9I8W51 = true := by
  first | rfl | decide
