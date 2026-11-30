-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_saturation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:39:25.515138+00:00
-- url     : https://prove2.me/submissions/3ee12420-18d8-4783-beb1-aa226356dbe3

import Mathlib

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) (jmax : Fin n) (hmax : ∀ j, v j ≤ v jmax) (ρ : ℝ)
    (hρ : -Real.log (∑ j ∈ Finset.univ.filter (fun j => v j = v jmax), q j) ≤ ρ) :
    IsGreatest ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
        {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ}) (v jmax) := by
  set F := Finset.univ.filter (fun j => v j = v jmax) with hF
  set Q := ∑ j ∈ F, q j with hQ
  have hQpos : 0 < Q := Finset.sum_pos (fun j _ => hqpos j) ⟨jmax, by simp [hF]⟩
  set p : Fin n → ℝ := fun j => if v j = v jmax then q j / Q else 0 with hp
  have hpsum : ∑ j, p j = 1 := by
    simp only [hp]
    rw [← Finset.sum_filter, ← Finset.sum_div, ← hF, ← hQ, div_self hQpos.ne']
  have hpnn : ∀ j, 0 ≤ p j := fun j => by
    simp only [hp]; split_ifs
    · exact div_nonneg (hqpos j).le hQpos.le
    · exact le_refl 0
  have hKL : ∑ j, p j * Real.log (p j / q j) = -Real.log Q := by
    have : ∀ j, p j * Real.log (p j / q j) =
        if v j = v jmax then q j / Q * (-Real.log Q) else 0 := by
      intro j
      simp only [hp]
      split_ifs
      · have : q j / Q / q j = Q⁻¹ := by field_simp [(hqpos j).ne']
        rw [this, Real.log_inv]
      · simp
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_filter, ← Finset.sum_mul,
      ← Finset.sum_div, ← hF, ← hQ, div_self hQpos.ne', one_mul]
  have hpv : ∑ j, p j * v j = v jmax := by
    have : ∀ j, p j * v j = p j * v jmax := fun j => by
      simp only [hp]; split_ifs with h
      · rw [h]
      · simp
    rw [Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul, hpsum, one_mul]
  refine ⟨⟨p, ⟨⟨hpnn, hpsum⟩, by rw [hKL]; exact hρ⟩, hpv⟩, ?_⟩
  rintro x ⟨p', ⟨hp', -⟩, rfl⟩
  calc ∑ j, p' j * v j ≤ ∑ j, p' j * v jmax :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j) (hp'.1 j)
    _ = v jmax := by rw [← Finset.sum_mul, hp'.2, one_mul]
