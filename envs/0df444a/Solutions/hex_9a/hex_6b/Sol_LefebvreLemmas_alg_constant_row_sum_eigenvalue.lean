-- Prove2me | solution 1 for LefebvreLemmas.alg_constant_row_sum_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:47:00.414326+00:00
-- url     : https://prove2.me/submissions/4327f623-e861-4376-aaa7-499ea70a3c78

import Mathlib

set_option autoImplicit false
theorem solution {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n K) (s : K) (h : ∀ i, ∑ j, A i j = s) : (A - s • (1 : Matrix n n K)).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro e
    have := congrFun e (Classical.choice (inferInstance : Nonempty n))
    simpa using this
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp [Matrix.mulVec, dotProduct, h]
