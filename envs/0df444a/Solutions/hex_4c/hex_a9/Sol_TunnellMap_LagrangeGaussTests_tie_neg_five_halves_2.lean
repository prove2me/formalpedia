-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.tie_neg_five_halves
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:18.491225+00:00
-- url     : https://prove2.me/submissions/e623c773-96a6-445a-bdd7-33e0fb9b98c7

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot (-10) 4 = -2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
