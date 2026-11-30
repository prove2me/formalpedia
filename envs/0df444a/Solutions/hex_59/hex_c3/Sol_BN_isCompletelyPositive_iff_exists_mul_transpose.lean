-- Prove2me | solution 1 for BN.isCompletelyPositive_iff_exists_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:21:44.974855+00:00
-- url     : https://prove2.me/submissions/54574fa9-2083-42ef-b317-f491b46d786d

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Theorems.hex_72.hex_07.Thm_BN_mul_transpose_eq_sum_vecMulVec

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]
namespace BN
theorem _root_.solution {C : Matrix n n ℝ} :
    IsCompletelyPositive C ↔
      ∃ (r : ℕ) (A : Matrix n (Fin r) ℝ), (∀ i j, 0 ≤ A i j) ∧ C = A * Aᵀ := by
  constructor
  · rintro ⟨q, p, hp, rfl⟩
    refine ⟨q, .of fun i a ↦ p a i, fun i a ↦ hp a i, ?_⟩
    rw [mul_transpose_eq_sum_vecMulVec]
    congr!
  · rintro ⟨r, A, hA, rfl⟩
    exact ⟨r, A.col, fun a i ↦ hA i a, mul_transpose_eq_sum_vecMulVec A⟩
end BN
