-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.tie_pos_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:41:29.028949+00:00
-- url     : https://prove2.me/submissions/ae4c2e38-6387-4cb9-bd75-73690e9b9475

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot 3 2 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
