-- Prove2me | solution 2 for TunnellMap.Examples41.even_branch_example
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:22.388675+00:00
-- url     : https://prove2.me/submissions/380c4bf5-e58d-4510-8f1d-98b939a31785

import Definitions.hex_55.hex_57.Def_TunnellMap_ControlCost
import Definitions.hex_eb.hex_8b.Def_TunnellMap_Finiteness
import Definitions.hex_4a.hex_25.Def_TunnellMap_PureCoordinates
import Definitions.hex_33.hex_a6.Def_TunnellMap_ResidualDeferredAcceptance
import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000
theorem solution :
    (evenEquiv 41 evenSource41).1 = ⟨2, -1, 1⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
