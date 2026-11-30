-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.lgNext_tie_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:06:42.119941+00:00
-- url     : https://prove2.me/submissions/8406f040-b42e-4eea-93bb-d4d3b4a274c1

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : lgNext ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ = ⟨1, 0, 0⟩ := by decide
end TunnellMap.LagrangeGaussTests
