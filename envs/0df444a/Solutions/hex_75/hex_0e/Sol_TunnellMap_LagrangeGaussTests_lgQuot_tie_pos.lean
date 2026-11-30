-- Prove2me | solution 1 for TunnellMap.LagrangeGaussTests.lgQuot_tie_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:04:18.4349+00:00
-- url     : https://prove2.me/submissions/89392c0f-8a1f-49f8-b990-b386f6b44859

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests

set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
namespace TunnellMap.LagrangeGaussTests
theorem _root_.solution : lgQuot ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ = 0 := by decide
end TunnellMap.LagrangeGaussTests
