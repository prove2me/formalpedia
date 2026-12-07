-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.nontie_pos_large
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:43.62148+00:00
-- url     : https://prove2.me/submissions/ef834807-2b59-4b98-b9d3-2a5d9e0e5a1a

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot 7 5 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
