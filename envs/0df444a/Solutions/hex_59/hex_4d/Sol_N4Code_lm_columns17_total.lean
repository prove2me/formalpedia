-- Prove2me | solution 1 for N4Code.lm_columns17_total
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:47.605835+00:00
-- url     : https://prove2.me/submissions/9f12e85f-5566-4a20-a9d5-8440f297dc3d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    totalCounts C ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) = n := by
  unfold totalCounts count
  rw [Finset.sum_comm]
  calc
    (∑ t : Fin n, ∑ i ∈ ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ), if colVal (C t) = i then 1 else 0)
        = ∑ t : Fin n, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro u _
          rcases hcols u with ⟨hge, hle⟩
          interval_cases colVal (C u) <;> simp
    _ = n := by simp
end N4Code
