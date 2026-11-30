-- Prove2me | solution 1 for N4Code.exists_col_of_colVal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:34.583094+00:00
-- url     : https://prove2.me/submissions/fcb93346-313c-4234-a300-ac97c977bb85

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (i : ℕ) (h : 1 ≤ count C i) :
    ∃ t : Fin n, colVal (C t) = i := by
  have hcard : 1 ≤ (Finset.univ.filter fun t : Fin n => colVal (C t) = i).card := by
    simpa [count_eq_card] using h
  rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun t : Fin n => colVal (C t) = i).card) with ⟨t, ht⟩
  exact ⟨t, (Finset.mem_filter.mp ht).2⟩
end N4Code
