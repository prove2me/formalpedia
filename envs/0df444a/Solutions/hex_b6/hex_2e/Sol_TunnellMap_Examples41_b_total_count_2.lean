-- Prove2me | solution 2 for TunnellMap.Examples41.b_total_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:46.012748+00:00
-- url     : https://prove2.me/submissions/9f65034f-b746-433b-9ce9-3c83803fcc74

import Definitions.hex_55.hex_57.Def_TunnellMap_ControlCost
import Definitions.hex_eb.hex_8b.Def_TunnellMap_Finiteness
import Definitions.hex_4a.hex_25.Def_TunnellMap_PureCoordinates
import Definitions.hex_33.hex_a6.Def_TunnellMap_ResidualDeferredAcceptance
import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000
theorem solution : bRepresentations41.card = 32 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
