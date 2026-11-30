-- Prove2me | solution 1 for N4Code.exists_col1_of_count_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:01.943965+00:00
-- url     : https://prove2.me/submissions/34a4e082-1705-4b3d-8337-edbb2df04143

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_5e.hex_82.Thm_N4Code_count_pos_iff_exists


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : 1 ≤ count C 1) :
    ∃ t : Fin n, C t = col1 := by
  rcases (count_pos_iff_exists C 1).mp (by omega : count C 1 > 0) with ⟨t, ht⟩
  exact ⟨t, (colVal_eq_one_iff_col1 (C t)).mp ht⟩
end N4Code
