-- Prove2me | solution 1 for LefebvreLemmas.ineq_log_one_add_le_cubic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:46:20.362481+00:00
-- url     : https://prove2.me/submissions/9d4192a8-468f-4030-9b66-8252209e78b4

import Mathlib
set_option autoImplicit false
theorem solution (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let F := fun t : ℝ => (t - t ^ 2 / 2) + t ^ 3 / 3 - Real.log (1 + t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (t ^ 3 / (1 + t)) t := by
    have hn : 1 + t ≠ 0 := by linarith
    dsimp only [F]
    convert! (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).add (((hasDerivAt_id t).pow 3).div_const 3)).sub (((hasDerivAt_id t).const_add 1).log hn) using 1 <;> dsimp <;> field_simp [hn] <;> ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    positivity
  have h := hm (le_refl (0:ℝ)) hx hx
  norm_num [F] at h
  linarith
