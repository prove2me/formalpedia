-- Prove2me | solution 2 for LefebvreLemmas.ineq_log_one_add_le_cubic
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:47:47.060365+00:00
-- url     : https://prove2.me/submissions/94bd5962-6d49-46d1-a18d-bd9adbfb29c5

import Mathlib

set_option autoImplicit false

theorem solution (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t))
      (1 - t + t ^ 2 - 1 / (1 + t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id' t).const_add 1
    have h2 := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 3)).sub (h1.log (by positivity))
    exact h2.congr_deriv (by ring)
  have hm : MonotoneOn (fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 1 - t + t ^ 2 - 1 / (1 + t))
      (convex_Ici 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact (hd t (le_of_lt ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have ht' : 0 < t := ht
      have e : 1 - t + t ^ 2 - 1 / (1 + t) = t ^ 3 / (1 + t) := by field_simp; ring
      simp only [e]
      positivity
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  simp at this
  linarith
