-- Prove2me | solution 1 for AgnosticTNS.Aux.E216.copy_budget_tail_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:18:29.94631+00:00
-- url     : https://prove2.me/submissions/6fadefdf-913d-4e1d-909d-5d986b0bd8f1

import Mathlib

theorem solution (N mB μl μ η δ : ℝ) (hN : 0 ≤ N) (hμl : 0 < μl) (hμ : μl ≤ μ) (hη : 0 < η)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hm : 2 * N / μl + 8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ) ≤ mB) :
    2 * N + 8 * Real.log (3 / δ) ≤ mB * μ ∧
      Real.exp (-(mB * μ) / 8) ≤ δ / 3 ∧
      2 * Real.exp (-(mB * η ^ 2) / 2) ≤ δ / 3 := by
  have hl3 : 0 < Real.log (3 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hl6 : 0 < Real.log (6 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have t1 : 0 ≤ 2 * N / μl := by positivity
  have t2 : 0 ≤ 8 / μl * Real.log (3 / δ) := by positivity
  have t3 : 0 ≤ 2 / η ^ 2 * Real.log (6 / δ) := by positivity
  have hmB : 2 * N / μl + 8 / μl * Real.log (3 / δ) ≤ mB := by linarith
  have ha : 2 * N + 8 * Real.log (3 / δ) ≤ mB * μ := by
    have h1 : 2 * N + 8 * Real.log (3 / δ) = (2 * N / μl + 8 / μl * Real.log (3 / δ)) * μl := by
      field_simp
    rw [h1]
    have hm0 : 0 ≤ mB := by linarith
    calc (2 * N / μl + 8 / μl * Real.log (3 / δ)) * μl ≤ mB * μl :=
          mul_le_mul_of_nonneg_right hmB hμl.le
      _ ≤ mB * μ := mul_le_mul_of_nonneg_left hμ hm0
  refine ⟨ha, ?_, ?_⟩
  · have : -(mB * μ) / 8 ≤ Real.log (δ / 3) := by
      rw [Real.log_div hδ.ne' (by norm_num), ← neg_sub, ← Real.log_div (by norm_num) hδ.ne']
      linarith
    calc Real.exp (-(mB * μ) / 8) ≤ Real.exp (Real.log (δ / 3)) := Real.exp_le_exp.2 this
      _ = δ / 3 := Real.exp_log (by positivity)
  · have h2 : 2 / η ^ 2 * Real.log (6 / δ) ≤ mB := by linarith
    have h3 : Real.log (6 / δ) ≤ mB * η ^ 2 / 2 := by
      have hη2 : 0 < η ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ η ^ 2 / 2)
      calc Real.log (6 / δ) = 2 / η ^ 2 * Real.log (6 / δ) * (η ^ 2 / 2) := by field_simp
        _ ≤ mB * (η ^ 2 / 2) := this
        _ = mB * η ^ 2 / 2 := by ring
    have : -(mB * η ^ 2) / 2 ≤ Real.log (δ / 6) := by
      rw [Real.log_div hδ.ne' (by norm_num), ← neg_sub, ← Real.log_div (by norm_num) hδ.ne']
      linarith
    have := Real.exp_le_exp.2 this
    rw [Real.exp_log (by positivity)] at this
    linarith
