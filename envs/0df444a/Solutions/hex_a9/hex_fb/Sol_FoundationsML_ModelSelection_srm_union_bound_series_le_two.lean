-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_union_bound_series_le_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:52.269832+00:00
-- url     : https://prove2.me/submissions/2900ded1-8ffa-4cce-8c29-5ca6de61a2b5

import Mathlib
import Theorems.hex_f8.hex_ce.Thm_FoundationsML_ModelSelection_cv_union_bound_weight

open Real

open FoundationsML.ModelSelection in
theorem solution (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε) :
    ∑' k : ℕ, Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2)) ≤
        π ^ 2 / 6 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) ∧
      π ^ 2 / 6 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) ≤ 2 * Real.exp (-(2 * (n : ℝ) * ε ^ 2)) := by
  set E := Real.exp (-(2 * (n : ℝ) * ε ^ 2)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  -- the shifted zeta series
  have hz : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at h
    simpa [Finset.sum_range_one] using h
  have hg : HasSum (fun k : ℕ => E * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)) (E * (π ^ 2 / 6)) :=
    hz.mul_left E
  have hbound : ∀ k : ℕ,
      Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2)) ≤
        E * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have h := cv_union_bound_weight n hn (k + 1) (by omega) ε hε
    push_cast at h
    rw [← hE] at h
    rw [mul_one_div]
    exact h
  have hnn : ∀ k : ℕ, 0 ≤
      Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2)) :=
    fun k => by positivity
  have hsum : Summable (fun k : ℕ =>
      Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log ((k : ℝ) + 1) / n)) ^ 2))) :=
    Summable.of_nonneg_of_le hnn hbound hg.summable
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑' k : ℕ, E * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
          hsum.tsum_le_tsum hbound hg.summable
      _ = E * (π ^ 2 / 6) := hg.tsum_eq
      _ = π ^ 2 / 6 * E := by ring
  · have hpi : π ^ 2 < 12 := by
      have h1 := Real.pi_lt_d2
      have h0 := Real.pi_pos
      nlinarith
    have : π ^ 2 / 6 ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this hEpos.le
