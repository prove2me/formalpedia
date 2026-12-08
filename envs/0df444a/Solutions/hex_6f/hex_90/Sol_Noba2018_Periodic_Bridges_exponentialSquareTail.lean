-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.exponentialSquareTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:16.405481+00:00
-- url     : https://prove2.me/submissions/c46b8ba1-a94a-4651-a5fe-93cbf8fea0df

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false

theorem solution (s d : ℝ) (hs : 0 < s) (hd : 0 < d) :
    ∃ C > 0, ∀ z : ℝ, d ≤ |z| →
      1 + Real.exp (s*z) ≤ C * (Real.exp (s*z) - 1)^2 := by
  let c := min (Real.exp (s*d)-1) (1-Real.exp (-s*d))
  have hc : 0 < c := by
    refine lt_min (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hs hd))) ?_
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) hd))
  refine ⟨2/c^2+1/c, by positivity, ?_⟩
  intro z hz
  let u := |Real.exp (s*z)-1|
  have hcu : c ≤ u := by
    by_cases hz' : 0 ≤ z
    · have hdz : d ≤ z := by simpa only [abs_of_nonneg hz'] using hz
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdz hs.le)
      exact (min_le_left _ _).trans ((sub_le_sub_right he 1).trans (le_abs_self _))
    · have hdz : z ≤ -d := by
        rw [abs_of_neg (lt_of_not_ge hz')] at hz
        linarith
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdz hs.le)
      rw [mul_neg, ← neg_mul] at he
      refine (min_le_right _ _).trans ((sub_le_sub_left he 1).trans ?_)
      have h := neg_le_abs (Real.exp (s*z)-1)
      change 1-Real.exp (s*z) ≤ |Real.exp (s*z)-1|
      linarith
  have hcu2 : c^2 ≤ u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hcu) (add_nonneg hc.le (hc.le.trans hcu))]
  have h1 : (2:ℝ) ≤ (2/c^2)*u^2 := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith)
  have h2 : u ≤ (1/c)*u^2 := by
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hc).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hcu) (hc.le.trans hcu)])
  calc
    _ ≤ 2+u := by dsimp [u]; linarith [le_abs_self (Real.exp (s*z)-1)]
    _ ≤ (2/c^2)*u^2+(1/c)*u^2 := add_le_add h1 h2
    _ = _ := by rw [← add_mul, show u^2 = (Real.exp (s*z)-1)^2 from sq_abs _]
