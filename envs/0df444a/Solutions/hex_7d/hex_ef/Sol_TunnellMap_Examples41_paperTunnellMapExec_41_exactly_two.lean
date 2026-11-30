-- Prove2me | solution 1 for TunnellMap.Examples41.paperTunnellMapExec_41_exactly_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:39:42.937628+00:00
-- url     : https://prove2.me/submissions/7e56d29a-1471-479b-b347-c84df8bbf8d9

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Theorems.hex_16.hex_4b.Thm_TunnellMap_Examples41_balance_41
import Theorems.hex_2e.hex_d6.Thm_TunnellMap_Examples41_odd41
import Theorems.hex_47.hex_1e.Thm_TunnellMap_paperTunnellMapExec_exactly_two


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000
namespace TunnellMap.Examples41
theorem _root_.solution (a : ARep 41) :
    ∃ p₁ p₂,
      p₁ ≠ p₂ ∧
      paperTunnellMapExec pos41 squarefree41 t1 p₁ = a ∧
      paperTunnellMapExec pos41 squarefree41 t1 p₂ = a ∧
      ∀ p, paperTunnellMapExec pos41 squarefree41 t1 p = a ↔ p = p₁ ∨ p = p₂ :=
  paperTunnellMapExec_exactly_two odd41 pos41 squarefree41 balance_41 t1 a
end TunnellMap.Examples41
