-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w128
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:37.832189+00:00
-- url     : https://prove2.me/submissions/659b0ba1-620a-4659-82da-3b1cda16a016

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_46.hex_f5.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w128
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW128 = true := by
  first | rfl | decide
