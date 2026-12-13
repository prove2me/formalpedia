-- Prove2me | solution 2 for PinwheelDensity.ExactRange.Cover.certOK_m5D9p5b_w151
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:28:38.031734+00:00
-- url     : https://prove2.me/submissions/ba3fd3c8-fdf5-4f5d-af75-6ac2dc9c597f

import Mathlib
import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_69.hex_89.Def_PinwheelDensity_ExactRange_Cert_m5D9p5b_w151
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
open PinwheelDensity.ExactRange.Cover
theorem solution :
    btOK certM5D9p5bW151 = true := by
  first | rfl | decide
