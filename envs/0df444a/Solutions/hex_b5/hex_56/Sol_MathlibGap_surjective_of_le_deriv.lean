-- Prove2me | solution 1 for MathlibGap.surjective_of_le_deriv
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-05T20:25:21.989901+00:00
-- url     : https://prove2.me/submissions/3bb0f7d2-d6ac-4da2-8e9a-7fce72680864

import Mathlib

open Filter Set

theorem solution {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hφ : Differentiable ℝ φ)
    (hd : ∀ t, c ≤ deriv φ t) : Function.Surjective φ := by
  have key : ∀ x y, x ≤ y → c * (y - x) ≤ φ y - φ x := fun x y hxy =>
    convex_univ.mul_sub_le_image_sub_of_le_deriv hφ.continuous.continuousOn
      hφ.differentiableOn (by simpa using fun x => hd x) x (mem_univ _) y (mem_univ _) hxy
  apply hφ.continuous.surjective
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (φ 0)
      ((tendsto_id.const_mul_atTop hc)))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := key 0 t ht
    simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (φ 0)
      ((tendsto_const_mul_atBot_of_pos hc).2 tendsto_id))
    filter_upwards [eventually_le_atBot 0] with t ht
    have := key t 0 ht
    simp only [id]; linarith
