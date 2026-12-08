-- Prove2me | solution 2 for Noba2018.Periodic.nonnegativeFromProfileSlopes
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:30:23.709189+00:00
-- url     : https://prove2.me/submissions/79baa461-6352-4021-a37e-f0b477ed8ce3

import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b) (hF0 : 0 ≤ f 0)
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ x > 0, DifferentiableAt ℝ f x)
    (hn : ∀ x < 0, f x = 0)
    (hleft : ∀ x, 0 < x → x < b → 0 ≤ deriv f x)
    (hright : ∀ x > b, 0 ≤ deriv f x) :
    ∀ x, 0 ≤ f x := by
  intro x
  by_cases hx : x < 0
  · rw [hn x hx]
  · have hx0 : 0 ≤ x := not_lt.mp hx
    -- Monotonicity on `[0, b]`: interior slopes are nonnegative by `hleft`.
    have hmono1 : MonotoneOn f (Icc 0 b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
      · exact hc.mono (fun y hy => hy.1)
      · rw [interior_Icc]
        intro y hy
        exact (hd y hy.1).differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        exact hleft y hy.1 hy.2
    have hfb : f 0 ≤ f b := by
      apply hmono1 (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
    by_cases hxb : x ≤ b
    · have hfx : f 0 ≤ f x := by
        apply hmono1 (left_mem_Icc.mpr hb) ⟨hx0, hxb⟩ hx0
      exact le_trans hF0 hfx
    · -- Monotonicity on `[b, x]`: interior slopes are nonnegative by `hright`.
      have hbx : b ≤ x := (not_le.mp hxb).le
      have hmono2 : MonotoneOn f (Icc b x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc b x)
        · exact hc.mono (fun y hy => le_trans hb hy.1)
        · rw [interior_Icc]
          intro y hy
          exact (hd y (lt_of_le_of_lt hb hy.1)).differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          exact hright y hy.1
      have hfx : f b ≤ f x := by
        apply hmono2 (left_mem_Icc.mpr hbx) (right_mem_Icc.mpr hbx) hbx
      exact le_trans hF0 (le_trans hfb hfx)
