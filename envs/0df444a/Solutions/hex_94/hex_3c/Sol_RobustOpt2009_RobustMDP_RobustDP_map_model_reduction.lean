-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.map_model_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:48:45.333009+00:00
-- url     : https://prove2.me/submissions/dc5dbc00-c5c6-4c22-ba87-7fb7e9f83e5c

import Mathlib

theorem solution {n : ℕ} (q : Fin n → ℝ) (K ρ : ℝ) (hK : 0 < K) (α : Fin n → ℝ) :
    let Lik : ℝ → Set (Fin n → ℝ) := fun r => {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) ≤ r}
    let MAP : Set (Fin n → ℝ) := {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
      ∑ j, q j * Real.log (q j / p j) - Real.log (K * ∏ j, p j ^ (α j - 1)) ≤ ρ}
    ((∀ j, α j = 1) → MAP = Lik (ρ + Real.log K)) ∧
      ((∀ j, 1 ≤ α j) → MAP ⊆ Lik (ρ + Real.log K)) := by
  intro Lik MAP
  have hlog : ∀ p : Fin n → ℝ, (∀ j, 0 < p j) →
      Real.log (K * ∏ j, p j ^ (α j - 1)) = Real.log K + ∑ j, (α j - 1) * Real.log (p j) := by
    intro p hp
    rw [Real.log_mul hK.ne' (Finset.prod_ne_zero_iff.mpr fun j _ => (Real.rpow_pos_of_pos (hp j) _).ne'),
      Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hp j) _).ne')]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Real.log_rpow (hp j) _
  constructor
  · intro hα
    ext p
    constructor
    · rintro ⟨hp, hpos, h⟩
      refine ⟨hp, hpos, ?_⟩
      rw [hlog p hpos] at h
      simp only [hα, sub_self, zero_mul, Finset.sum_const_zero, add_zero] at h
      linarith
    · rintro ⟨hp, hpos, h⟩
      refine ⟨hp, hpos, ?_⟩
      rw [hlog p hpos]
      simp only [hα, sub_self, zero_mul, Finset.sum_const_zero, add_zero]
      linarith
  · intro hα p ⟨hp, hpos, h⟩
    refine ⟨hp, hpos, ?_⟩
    rw [hlog p hpos] at h
    have hle : ∑ j, (α j - 1) * Real.log (p j) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      have h1 : p j ≤ 1 := by
        rw [← hp.2]; exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hα j]) (Real.log_nonpos (hpos j).le h1)
    linarith
