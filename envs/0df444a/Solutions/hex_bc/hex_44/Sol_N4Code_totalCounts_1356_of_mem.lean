-- Prove2me | solution 1 for N4Code.totalCounts_1356_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:06.815511+00:00
-- url     : https://prove2.me/submissions/0ec8b1eb-2227-465e-bd2c-c4e5607dfb28

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    totalCounts C {1,3,5,6} = n := by
  unfold totalCounts count
  rw [Finset.sum_comm]
  calc
    (∑ t : Fin n, ∑ i ∈ ({1,3,5,6} : Finset ℕ), if colVal (C t) = i then 1 else 0)
        = ∑ t : Fin n, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro u _
          rcases htypes u with h1 | h3 | h5 | h6
          · simp [h1]
          · simp [h3]
          · simp [h5]
          · simp [h6]
    _ = n := by simp
end N4Code
