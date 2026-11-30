-- Prove2me | solution 1 for N4Code.dRow23_sum_decomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:44.059061+00:00
-- url     : https://prove2.me/submissions/7a6de697-98eb-494f-b0b4-b75d07abba24

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_2b.hex_06.Thm_N4Code_dRow_eq_indicator_sum


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (y : Word n) :
    ∃ K : ℕ, dRow C 2 y + dRow C 3 y =
      hammingDist (row2 C) (row3 C) + 2 * K := by
  refine ⟨∑ u : Fin n, if colBit 2 (C u) = colBit 3 (C u) then
    (if Bool.xor (colBit 2 (C u)) (y u) = true then 1 else 0) else 0, ?_⟩
  rw [dRow_eq_indicator_sum, dRow_eq_indicator_sum]
  rw [← Finset.sum_add_distrib]
  rw [hammingDist, hammingWeight]
  rw [show 2 * (∑ u : Fin n, if colBit 2 (C u) = colBit 3 (C u) then
        (if Bool.xor (colBit 2 (C u)) (y u) = true then 1 else 0) else 0) =
      ∑ u : Fin n, 2 * (if colBit 2 (C u) = colBit 3 (C u) then
        (if Bool.xor (colBit 2 (C u)) (y u) = true then 1 else 0) else 0) by
        rw [Finset.mul_sum]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hper : (if colBit 2 (C u) ≠ y u then 1 else 0) +
        (if colBit 3 (C u) ≠ y u then 1 else 0) =
      (if colBit 2 (C u) ≠ colBit 3 (C u) then 1 else 0) +
        2 * (if colBit 2 (C u) = colBit 3 (C u) then
           (if Bool.xor (colBit 2 (C u)) (y u) = true then 1 else 0) else 0) := by
    cases h2 : colBit 2 (C u) <;> cases h3 : colBit 3 (C u) <;> cases hy : y u <;>
      simp [Bool.xor]
  rw [hper]
  cases h2 : colBit 2 (C u) <;> cases h3 : colBit 3 (C u) <;>
    simp [row, row2, row3, bitXor, Bool.xor, h2, h3]
end N4Code
