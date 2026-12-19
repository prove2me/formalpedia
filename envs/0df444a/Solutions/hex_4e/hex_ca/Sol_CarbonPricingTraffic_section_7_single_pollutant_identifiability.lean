-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_single_pollutant_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:39:29.411735+00:00
-- url     : https://prove2.me/submissions/ef02e5aa-be78-4753-921b-2792eb51952e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (g0 : Unit → N.Path → ℝ) :
    ∀ (v : Unit → ℝ) (θ : N.I → ℝ),
      Real.sqrt (∑ ip : N.Path, (g0 () ip -
          (∑ p : N.P ip.1, g0 () ⟨ip.1, p⟩) / (Fintype.card (N.P ip.1) : ℝ)) ^ 2) *
        Real.sqrt (∑ j, v j ^ 2) ≤
      Real.sqrt (∑ ip, (∑ j, v j * g0 j ip - θ ip.1) ^ 2) := by
  intro v θ
  set m : N.I → ℝ := fun i => (∑ p : N.P i, g0 () ⟨i, p⟩) / (Fintype.card (N.P i) : ℝ) with hm
  have hmean : ∀ i : N.I, ∑ p : N.P i, (g0 () ⟨i, p⟩ - m i) = 0 := by
    intro i
    have hc : (Fintype.card (N.P i) : ℝ) ≠ 0 := by
      have := Fintype.card_pos (α := N.P i)
      exact_mod_cast this.ne'
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
    simp only
    rw [mul_div_cancel₀ _ hc, sub_self]
  have hper : ∀ i : N.I, v () ^ 2 * ∑ p : N.P i, (g0 () ⟨i, p⟩ - m i) ^ 2 ≤
      ∑ p : N.P i, (v () * g0 () ⟨i, p⟩ - θ i) ^ 2 := by
    intro i
    have hexp : ∑ p : N.P i, (v () * g0 () ⟨i, p⟩ - θ i) ^ 2 =
        v () ^ 2 * ∑ p : N.P i, (g0 () ⟨i, p⟩ - m i) ^ 2 +
          2 * (v () * m i - θ i) * v () * ∑ p : N.P i, (g0 () ⟨i, p⟩ - m i) +
          ∑ _p : N.P i, (v () * m i - θ i) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hexp, hmean i, mul_zero, add_zero]
    have : 0 ≤ ∑ _p : N.P i, (v () * m i - θ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hsumv : ∑ j, v j ^ 2 = v () ^ 2 := by simp
  have hsumg : ∀ ip : N.Path, ∑ j, v j * g0 j ip = v () * g0 () ip := by intro ip; simp
  have htot : (∑ ip : N.Path, (g0 () ip - m ip.1) ^ 2) * v () ^ 2 ≤
      ∑ ip, (∑ j, v j * g0 j ip - θ ip.1) ^ 2 := by
    simp only [hsumg]
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hper i
    simp only at this ⊢
    linarith
  rw [hsumv, ← Real.sqrt_mul (Finset.sum_nonneg fun ip _ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt htot
