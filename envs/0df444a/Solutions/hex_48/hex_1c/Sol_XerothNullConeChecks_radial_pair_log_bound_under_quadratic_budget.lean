-- Prove2me | solution 1 for XerothNullConeChecks.radial_pair_log_bound_under_quadratic_budget
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:50:16.083024+00:00
-- url     : https://prove2.me/submissions/dd4acf38-c9c1-46bf-980f-c7247cadfe2a

import Mathlib

open scoped BigOperators

theorem solution (N : ℕ) (s D : ℝ) (hN : 0 < N) (hs : 0 < s)
    (budget : (N : ℝ)^2 ≤ D*s) :
    (∑ k ∈ Finset.Icc 1 N, (s / 2) * Real.sin (2 * (k : ℝ) / s) / (k : ℝ)^2)
      ≤ 1 + (Real.log D + Real.log s) / 2 := by
  have npos : 0 < (N : ℝ) := by exact_mod_cast hN
  have prodpos : 0 < D*s := lt_of_lt_of_le (sq_pos_of_pos npos) budget
  have dpos : 0 < D := pos_of_mul_pos_left prodpos hs.le
  have phaseBound (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
      (s / 2) * Real.sin (2 * (k : ℝ) / s) / (k : ℝ)^2 ≤ (k : ℝ)⁻¹ := by
    have kpos : 0 < (k : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).1
    have zpos : 0 ≤ 2 * (k : ℝ) / s := by positivity
    have phase : Real.sin (2 * (k : ℝ) / s) ≤ 2 * (k : ℝ) / s :=
      (le_abs_self _).trans (Real.abs_sin_le_abs.trans (abs_of_nonneg zpos).le)
    calc
      _ ≤ (s / 2) * (2 * (k : ℝ) / s) / (k : ℝ)^2 := by gcongr
      _ = (k : ℝ)⁻¹ := by field_simp
  have harmonicBound := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at harmonicBound
  have logBudget := Real.log_le_log (sq_pos_of_pos npos) budget
  rw [Real.log_pow, Real.log_mul dpos.ne' hs.ne'] at logBudget
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := Finset.sum_le_sum phaseBound
    _ ≤ 1 + Real.log (N : ℝ) := harmonicBound
    _ ≤ _ := by push_cast at logBudget; linarith
