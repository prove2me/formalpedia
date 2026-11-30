-- Prove2me | solution 1 for N4Code.totalCounts_replace_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:11:39.493921+00:00
-- url     : https://prove2.me/submissions/aa0bda17-713e-4580-967b-538df2341e8d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7e.hex_67.Thm_N4Code_totalCounts_eq_sum_indicator

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (s' : Column) (S : Finset ℕ)
    (ha : colVal (C t) ∈ S) (hb : colVal s' ∈ S) :
    totalCounts (replaceColumn C t s') S = totalCounts C S := by
  rw [totalCounts_eq_sum_indicator, totalCounts_eq_sum_indicator]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u = t
  · subst u
    simp [replaceColumn, ha, hb]
  · simp [replaceColumn, hu]
end N4Code
