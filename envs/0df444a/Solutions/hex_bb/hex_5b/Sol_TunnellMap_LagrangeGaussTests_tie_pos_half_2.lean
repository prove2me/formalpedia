-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.tie_pos_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:44.048489+00:00
-- url     : https://prove2.me/submissions/c9045cfa-b308-471f-9093-3e78def3a5b3

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : nearestQuot 1 2 = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
