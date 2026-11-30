-- Prove2me | solution 1 for TunnellMap.Examples41.aTriples_41_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:30:47.91913+00:00
-- url     : https://prove2.me/submissions/f32fb47e-758f-438e-8daf-dfec7a76d55b

import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_a3.hex_a5.Def_TunnellMap_Examples41Deterministic
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Theorems.hex_73.hex_b3.Thm_TunnellMap_Examples41_card_ARep_41

set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (aDirectTriples 41).length + (aResidualTriples 41).length =
      Fintype.card (ARep 41) := by
  rw [card_ARep_41]
  decide +kernel
end TunnellMap.Examples41
