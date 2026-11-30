-- Prove2me | solution 1 for N4Code.count_rowPermutedCode_of_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:02.279591+00:00
-- url     : https://prove2.me/submissions/5bab301e-0f33-4556-85f1-030a30080896

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n)
    (S : Finset ℕ) (i j : ℕ)
    (hS : ∀ t : Fin n, colVal (C t) ∈ S)
    (hmap : ∀ v ∈ S, colVal (rowPermute ρ (colOfNat v)) = i ↔ v = j) :
    count (rowPermutedCode ρ C) i = count C j := by
  unfold count rowPermutedCode
  apply Finset.sum_congr rfl
  intro t _
  have hcv : colVal (C t) ∈ S := hS t
  rw [show rowPermute ρ (C t) = rowPermute ρ (colOfNat (colVal (C t))) by rw [colOfNat_colVal (C t)]]
  have hiff := hmap (colVal (C t)) hcv
  by_cases hcol : colVal (rowPermute ρ (colOfNat (colVal (C t)))) = i
  · have hj : colVal (C t) = j := hiff.mp hcol
    rw [if_pos hcol, if_pos hj]
  · have hj : ¬ colVal (C t) = j := fun hj => hcol (hiff.mpr hj)
    rw [if_neg hcol, if_neg hj]
end N4Code
