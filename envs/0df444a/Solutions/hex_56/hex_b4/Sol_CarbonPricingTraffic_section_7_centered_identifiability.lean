-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_centered_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:44:45.324024+00:00
-- url     : https://prove2.me/submissions/0436f377-e186-4020-b0c2-9d15577c02f3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ) (γ : ℝ)
    (hγ : ∀ v : J → ℝ, γ * Real.sqrt (∑ j, v j ^ 2) ≤
      Real.sqrt (∑ ip : N.Path, (∑ j, v j * (g0 j ip -
        (∑ p : N.P ip.1, g0 j ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ))) ^ 2)) :
    ∀ (v : J → ℝ) (θ : N.I → ℝ),
      γ * Real.sqrt (∑ j, v j ^ 2) ≤ Real.sqrt (∑ ip, (∑ j, v j * g0 j ip - θ ip.1) ^ 2) := by
  intro v θ
  refine (hγ v).trans (Real.sqrt_le_sqrt ?_)
  set m : J → N.I → ℝ := fun j i =>
    (∑ p : N.P i, g0 j ⟨i, p⟩) / (Fintype.card (N.P i) : ℝ) with hm
  have hmean : ∀ (j : J) (i : N.I), ∑ p : N.P i, (g0 j ⟨i, p⟩ - m j i) = 0 := by
    intro j i
    have hc : (Fintype.card (N.P i) : ℝ) ≠ 0 := by
      have := Fintype.card_pos (α := N.P i)
      exact_mod_cast this.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
    simp only
    rw [mul_div_cancel₀ _ hc, sub_self]
  have hper : ∀ i : N.I,
      ∑ p : N.P i, (∑ j, v j * (g0 j ⟨i, p⟩ - m j i)) ^ 2 ≤
        ∑ p : N.P i, (∑ j, v j * g0 j ⟨i, p⟩ - θ i) ^ 2 := by
    intro i
    set c : ℝ := ∑ j, v j * m j i with hc
    set d : N.P i → ℝ := fun p => ∑ j, v j * (g0 j ⟨i, p⟩ - m j i) with hd
    have hdsum : ∑ p, d p = 0 := by
      simp only [hd]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hmean j i, mul_zero]
    have hda : ∀ p, ∑ j, v j * g0 j ⟨i, p⟩ - θ i = d p + (c - θ i) := by
      intro p
      simp only [hd, hc, mul_sub, Finset.sum_sub_distrib]
      ring
    have hexp : ∑ p : N.P i, (∑ j, v j * g0 j ⟨i, p⟩ - θ i) ^ 2 =
        ∑ p, d p ^ 2 + 2 * (c - θ i) * ∑ p, d p + ∑ _p : N.P i, (c - θ i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hda p]
      ring
    rw [hexp, hdsum, mul_zero, add_zero]
    have : 0 ≤ ∑ _p : N.P i, (c - θ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change ∑ p, d p ^ 2 ≤ _
    linarith
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  exact Finset.sum_le_sum fun i _ => hper i
