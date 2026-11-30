-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_loop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:09:09.512807+00:00
-- url     : https://prove2.me/submissions/78e7a4b2-9669-4c47-b8d1-7162ae6d178f

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution :
    lgReduce ⟨2, 0, 0⟩ ⟨1, 1, 0⟩ = (⟨1, -1, 0⟩, ⟨1, 1, 0⟩) := by
  rw [← lgReduceK_eq]; decide
end TunnellMap.LagrangeGaussTests
