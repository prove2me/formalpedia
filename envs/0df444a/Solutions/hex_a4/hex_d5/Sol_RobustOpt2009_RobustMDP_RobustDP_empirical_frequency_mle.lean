-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.empirical_frequency_mle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:41:04.561734+00:00
-- url     : https://prove2.me/submissions/bb3afe43-85e9-456d-8bb8-f1a695778136

import Mathlib

theorem solution {n : ℕ} (c : Fin n → ℕ) (hT : 0 < ∑ j, c j) :
    let T : ℝ := ∑ j, (c j : ℝ)
    let q : Fin n → ℝ := fun j => (c j : ℝ) / T
    q ∈ stdSimplex ℝ (Fin n) ∧
    ∀ p ∈ stdSimplex ℝ (Fin n), (∀ j, 0 < c j → 0 < p j) →
      ∑ j, (c j : ℝ) * Real.log (p j) ≤ ∑ j, (c j : ℝ) * Real.log (q j) := by
  intro T q
  have hTpos : 0 < T := by
    simp only [T]; exact_mod_cast hT
  refine ⟨⟨fun j => div_nonneg (Nat.cast_nonneg _) hTpos.le, ?_⟩, ?_⟩
  · simp only [q, ← Finset.sum_div]; exact div_self hTpos.ne'
  · intro p hp hpos
    have term : ∀ j, (c j : ℝ) * Real.log (p j) - (c j : ℝ) * Real.log (q j) ≤ T * p j - c j := by
      intro j
      rcases Nat.eq_zero_or_pos (c j) with h0 | h0
      · rw [h0]; simp; exact mul_nonneg hTpos.le (hp.1 j)
      · have hc : (0 : ℝ) < c j := by exact_mod_cast h0
        have hpj := hpos j h0
        have hqj : 0 < q j := div_pos hc hTpos
        have hx : 0 < p j / q j := div_pos hpj hqj
        have hl := Real.log_le_sub_one_of_pos hx
        rw [Real.log_div hpj.ne' hqj.ne'] at hl
        have e : (c j : ℝ) * (p j / q j) = T * p j := by
          simp only [q]; field_simp
        have := mul_le_mul_of_nonneg_left hl hc.le
        nlinarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => term j
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2] at hsum
    simp only [T] at hsum
    linarith
