-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.lgReduce_equal_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:57:10.829463+00:00
-- url     : https://prove2.me/submissions/3647ce2a-3d83-439c-8c36-208ee6101bae

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution :
    lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ = (⟨0, 1, 0⟩, ⟨-1, 0, 0⟩) := by
  rw [← lgReduceK_eq]; decide
end TunnellMap.LagrangeGaussTests
