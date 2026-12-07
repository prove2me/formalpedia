-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.nontie_neg_small
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:50.262533+00:00
-- url     : https://prove2.me/submissions/a218807c-bcf7-4dd0-85da-dfcf7d40145c

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot (-3) 5 = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
