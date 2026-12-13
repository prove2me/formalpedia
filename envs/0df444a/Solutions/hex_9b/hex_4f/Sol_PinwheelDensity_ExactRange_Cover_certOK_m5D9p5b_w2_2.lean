-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:14:50.376747+00:00
-- url     : https://prove2.me/submissions/47fda6da-17d6-4b8d-a0e4-b7d718a4cb9c

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_c8.hex_d5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w2
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW2 = true := by
  first | rfl | decide
