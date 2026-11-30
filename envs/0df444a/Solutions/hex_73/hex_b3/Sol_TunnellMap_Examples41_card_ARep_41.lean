-- Prove2me | solution 1 for TunnellMap.Examples41.card_ARep_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:24:49.775761+00:00
-- url     : https://prove2.me/submissions/48ecad9d-eb6c-4632-801b-44d2f5443c76

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_9e.hex_c5.Thm_TunnellMap_card_aRep


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : Fintype.card (ARep 41) = 16 := by
  rw [card_aRep]
  decide +kernel
end TunnellMap.Examples41
