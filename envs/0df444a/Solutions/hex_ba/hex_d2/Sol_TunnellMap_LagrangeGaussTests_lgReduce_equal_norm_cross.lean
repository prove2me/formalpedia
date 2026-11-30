-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.lgReduce_equal_norm_cross
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:08:57.490077+00:00
-- url     : https://prove2.me/submissions/efaa18a2-f922-4960-890d-71bfd9899e9a

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
import Theorems.hex_b6.hex_4a.Thm_TunnellMap_LagrangeGaussTests_lgReduce_equal_norm

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution :
    cross (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).1 (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).2 =
      cross ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ := by
  rw [lgReduce_equal_norm]; decide
end TunnellMap.LagrangeGaussTests
