-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.tie_neg_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:49.818076+00:00
-- url     : https://prove2.me/submissions/d915b92a-3909-47c4-8257-d2c03b492a01

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot (-1) 2 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
