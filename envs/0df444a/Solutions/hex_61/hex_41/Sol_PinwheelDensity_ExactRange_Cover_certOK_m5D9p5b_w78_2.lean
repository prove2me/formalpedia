-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w78
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:24:43.280936+00:00
-- url     : https://prove2.me/submissions/c4f89c24-8e6c-4eab-a4e7-4557c5ce7cd5

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_9d.hex_e5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w78
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW78 = true := by
  first | rfl | decide
