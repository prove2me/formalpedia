-- Prove2me | solution 2 for TunnellMap.LagrangeGaussTests.lgQuot_tie_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:41:13.351235+00:00
-- url     : https://prove2.me/submissions/8e645006-4687-4484-8ef2-bc3d09c17728

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : lgQuot ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ = 0 := by 
  first | rfl | exact le_rfl | exact zero_le_one
