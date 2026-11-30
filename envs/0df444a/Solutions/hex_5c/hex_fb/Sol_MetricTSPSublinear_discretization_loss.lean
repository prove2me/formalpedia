-- Prove2me | solution 1 for MetricTSPSublinear.discretization_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:54:09.035437+00:00
-- url     : https://prove2.me/submissions/8d3a6773-c188-4d79-9929-56001ee563ba

import Mathlib

theorem solution {ι : Type} (E : Finset ι) (wT wstar : ι → ℝ) (σ : ℝ) (hσ : 0 < σ) (n : ℕ)
    (hE : E.card ≤ n) :
    (∀ e, σ * (⌊wstar e / σ⌋ : ℝ) ≤ wstar e ∧ wstar e - σ < σ * (⌊wstar e / σ⌋ : ℝ)) ∧
    (∑ e ∈ E, wT e) - ∑ e ∈ E, σ * (⌊wstar e / σ⌋ : ℝ) ≤
      (∑ e ∈ E, wT e) - ∑ e ∈ E, wstar e + n * σ := by
  have hpt : ∀ e, σ * (⌊wstar e / σ⌋ : ℝ) ≤ wstar e ∧ wstar e - σ < σ * (⌊wstar e / σ⌋ : ℝ) := by
    intro e
    have h1 := Int.floor_le (wstar e / σ)
    have h2 := Int.lt_floor_add_one (wstar e / σ)
    have e1 : σ * (wstar e / σ) = wstar e := by field_simp
    constructor
    · calc σ * (⌊wstar e / σ⌋ : ℝ) ≤ σ * (wstar e / σ) := mul_le_mul_of_nonneg_left h1 hσ.le
        _ = wstar e := e1
    · have := mul_lt_mul_of_pos_left h2 hσ
      rw [e1, mul_add, mul_one] at this
      linarith
  refine ⟨hpt, ?_⟩
  have hsum : ∑ e ∈ E, wstar e - ∑ e ∈ E, σ * (⌊wstar e / σ⌋ : ℝ) ≤ n * σ := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ e ∈ E, (wstar e - σ * (⌊wstar e / σ⌋ : ℝ)) ≤ ∑ _e ∈ E, σ :=
          Finset.sum_le_sum fun e _ => by linarith [(hpt e).2]
      _ = E.card * σ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * σ := mul_le_mul_of_nonneg_right (by exact_mod_cast hE) hσ.le
  linarith
