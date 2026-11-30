-- Prove2me | solution 1 for N4Code.exists_type_of_count_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:38.086324+00:00
-- url     : https://prove2.me/submissions/17e61107-d796-4e14-97dc-9fe0f578c839

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C : Code n} {i : ℕ} (h : 0 < count C i) :
    ∃ t : Fin n, colVal (C t) = i := by
  rcases Finset.card_pos.mp (by rw [← count_eq_card C i]; exact h) with ⟨t, ht⟩
  exact ⟨t, (Finset.mem_filter.mp ht).2⟩
end N4Code
