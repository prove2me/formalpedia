-- Prove2me | solution 1 for TunnellMap.Examples41.card_BRep_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:24:47.218888+00:00
-- url     : https://prove2.me/submissions/2345f5df-5564-4da2-a909-1f9f2320620f

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_e7.hex_dd.Thm_TunnellMap_card_bRep


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution : Fintype.card (BRep 41) = 32 := by
  rw [card_bRep]
  decide +kernel
end TunnellMap.Examples41
