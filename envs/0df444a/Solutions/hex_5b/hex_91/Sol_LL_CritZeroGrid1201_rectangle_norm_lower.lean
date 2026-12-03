-- Prove2me | solution 1 for LL_CritZeroGrid1201.rectangle_norm_lower
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-03T01:30:23.054705+00:00
-- url     : https://prove2.me/submissions/b808f7c8-27d1-4b98-9fba-29430b405afd

import Mathlib

theorem solution (z : ℂ) (a b c d r : ℝ)
    (ha : a ≤ z.re) (hb : z.re ≤ b) (hc : c ≤ z.im) (hd : z.im ≤ d)
    (hr : 0 ≤ r)
    (h : r ^ 2 ≤ (max 0 (max a (-b))) ^ 2 + (max 0 (max c (-d))) ^ 2) :
    r ≤ ‖z‖ := by
  have bound (l u x : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
      (max 0 (max l (-u))) ^ 2 ≤ x ^ 2 := by
    have hm : max 0 (max l (-u)) ≤ |x| :=
      max_le (abs_nonneg _) (max_le (hl.trans (le_abs_self _))
        ((neg_le_neg hu).trans (neg_le_abs _)))
    rw [← sq_abs x]
    exact (sq_le_sq₀ (le_max_left _ _) (abs_nonneg _)).2 hm
  have hs : r ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    apply h.trans
    simpa only [pow_two] using add_le_add (bound a b z.re ha hb) (bound c d z.im hc hd)
  exact (sq_le_sq₀ hr (norm_nonneg _)).1 hs
