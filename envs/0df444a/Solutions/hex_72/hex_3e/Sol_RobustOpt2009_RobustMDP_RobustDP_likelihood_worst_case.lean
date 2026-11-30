-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_worst_case
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:59:34.516784+00:00
-- url     : https://prove2.me/submissions/1e43b07a-d048-48d2-ba39-646642dd872b

import Mathlib
import Theorems.hex_e5.hex_b0.Thm_RobustOpt2009_RobustMDP_RobustDP_likelihood_weak_duality

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (η μ ρ : ℝ) (hη : 0 < η) (hμ : ∀ j, v j < μ)
    (hsum : ∑ j, η * q j / (μ - v j) = 1)
    (hρ : ∑ j, q j * Real.log (q j / (η * q j / (μ - v j))) = ρ) :
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧ ∑ j, q j * Real.log (q j / p j) ≤ ρ})
      (μ - η) := by
  set p : Fin n → ℝ := fun j => η * q j / (μ - v j) with hp
  have ha : ∀ j, 0 < μ - v j := fun j => sub_pos.mpr (hμ j)
  have hppos : ∀ j, 0 < p j := fun j => div_pos (mul_pos hη (hqpos j)) (ha j)
  have hpS : p ∈ stdSimplex ℝ (Fin n) := ⟨fun j => (hppos j).le, hsum⟩
  refine ⟨⟨p, ⟨hpS, hppos, le_of_eq hρ⟩, ?_⟩, ?_⟩
  · show ∑ j, p j * v j = μ - η
    have e : ∀ j, p j * v j = μ * p j - η * q j := by
      intro j; simp only [p]; field_simp [(ha j).ne']; ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum, hq.2]; ring
  · rintro _ ⟨x, hx, rfl⟩
    have hb := RobustOpt2009.RobustMDP.RobustDP.likelihood_weak_duality q hq hqpos ρ η μ hη v hμ x hx
    have hl : ∑ j, q j * Real.log (η / (μ - v j)) = -ρ := by
      rw [← hρ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : q j / (η * q j / (μ - v j)) = (μ - v j) / η := by
        field_simp [(hqpos j).ne', (ha j).ne', hη.ne']
      rw [h1, Real.log_div hη.ne' (ha j).ne', Real.log_div (ha j).ne' hη.ne']; ring
    rw [hl] at hb; linarith
