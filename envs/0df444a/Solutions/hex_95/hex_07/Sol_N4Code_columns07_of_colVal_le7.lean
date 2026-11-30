-- Prove2me | solution 1 for N4Code.columns07_of_colVal_le7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:15:33.073695+00:00
-- url     : https://prove2.me/submissions/a4857196-ea25-4240-82af-c669d6c31bc0

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (hcols : ∀ t : Fin n, colVal (C t) ≤ 7) : Columns07 C := by
  intro t
  by_cases ht : (C t) (0 : Fin 4) = true
  · have hterm : 8 ≤ if (C t) (0 : Fin 4) then 2 ^ (3 - (0 : Fin 4).val) else 0 := by
      simp [ht]
    have hge : 8 ≤ colVal (C t) := by
      unfold colVal
      have hsingle : (if (C t) (0 : Fin 4) then 2 ^ (3 - (0 : Fin 4).val) else 0) ≤
          ∑ j : Fin 4, if (C t) j then 2 ^ (3 - j.val) else 0 := by
        have hnonneg : ∀ j : Fin 4, j ∈ Finset.univ →
            0 ≤ if (C t) j then 2 ^ (3 - j.val) else 0 := by
          intro j _
          by_cases hj : (C t) j <;> simp [hj]
        exact Finset.single_le_sum hnonneg (Finset.mem_univ (0 : Fin 4))
      exact le_trans hterm hsingle
    have hle := hcols t
    omega
  · cases h : (C t) (0 : Fin 4)
    · rfl
    · exfalso; exact ht h
end N4Code
