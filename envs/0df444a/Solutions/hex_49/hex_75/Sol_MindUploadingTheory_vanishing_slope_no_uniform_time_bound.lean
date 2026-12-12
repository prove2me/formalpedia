-- Prove2me | solution 1 for MindUploadingTheory.vanishing_slope_no_uniform_time_bound
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:30:57.032665+00:00
-- url     : https://prove2.me/submissions/f89e2136-28bc-49c1-a14e-ecaa9b95d507

import Mathlib.Data.Real.Basic

theorem solution
    (ε B : ℝ) (hε : 0 < ε) (hB : 0 < B) :
    ∃ v t : ℝ, 0 < v ∧ B < t ∧ v * t - ε = 0 ∧
      (∀ s : ℝ, |(v * s - ε) - v * s| = ε) := by
  have ht : 0 < B + 1 := add_pos hB zero_lt_one
  refine ⟨ε / (B + 1), B + 1, div_pos hε ht, lt_add_one B, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ ht.ne', sub_self]
  · intro s
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos hε]
