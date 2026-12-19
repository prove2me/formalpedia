-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_emission_price_sensitivity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:12:51.849753+00:00
-- url     : https://prove2.me/submissions/18815bcf-0462-4c8b-b87f-993de2109526

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8c.hex_fe.Thm_CarbonPricingTraffic_section_7_affine_curve_lipschitz
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧ ∀ l₁ l₂ : ℝ, l₁ ≤ l₂ → ∀ x₁ ∈ N.WE1 τ g0 l₁, ∀ x₂ ∈ N.WE1 τ g0 l₂,
      N.G1 g0 x₂ ≤ N.G1 g0 x₁ ∧
      m * (N.G1 g0 x₁ - N.G1 g0 x₂) ≤ (l₂ - l₁) * ∑ ip, g0 ip ^ 2 := by
  intro τ
  obtain ⟨m, hm, hest, -⟩ := section_7_affine_curve_lipschitz N A b g0 hA
  refine ⟨m, hm, fun l₁ l₂ hl x₁ hx₁ x₂ hx₂ => ?_⟩
  have h := hest l₁ l₂ x₁ hx₁ x₂ hx₂
  set D : ℝ := N.G1 g0 x₁ - N.G1 g0 x₂ with hD
  have hDsum : D = ∑ ip, g0 ip * (x₁ ip - x₂ ip) := by
    simp only [hD, Inst.G1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ip _ => by ring
  have hcs : D ^ 2 ≤ (∑ ip, g0 ip ^ 2) * ∑ ip, (x₂ ip - x₁ ip) ^ 2 := by
    rw [hDsum]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g0 (fun ip => x₁ ip - x₂ ip)
    calc (∑ ip, g0 ip * (x₁ ip - x₂ ip)) ^ 2
        ≤ (∑ ip, g0 ip ^ 2) * ∑ ip, (x₁ ip - x₂ ip) ^ 2 := this
      _ = (∑ ip, g0 ip ^ 2) * ∑ ip, (x₂ ip - x₁ ip) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun ip _ => by ring
  have hG0 : 0 ≤ ∑ ip, g0 ip ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (m * D) ^ 2 ≤ ((l₂ - l₁) * ∑ ip, g0 ip ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg m)
    have h2 := mul_le_mul_of_nonneg_left h hG0
    nlinarith
  have hDnn : 0 ≤ D := by
    rcases hl.lt_or_eq with hlt | heq
    · have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
          0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
        intro x _ y _
        have e : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) =
            ∑ p, (x - y) p * ∑ q, A p q * (x - y) q := by
          simp only [τ, Pi.sub_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          have : ∑ r, A p r * (x r - y r) = ∑ r, A p r * x r - ∑ r, A p r * y r := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
          rw [this]; ring
        rw [e]
        by_cases hxy : x - y = 0
        · rw [hxy]; simp
        · exact (hA _ hxy).le
      have := (lemma_4_1_monotone_costs N τ hmon (fun _ : Unit => g0) (fun _ => l₁)
        (fun _ => l₂) x₁ x₂ hx₁ hx₂).2.1
      simp only [Finset.univ_unique, Finset.sum_singleton] at this
      have hle : Inst.totalExt (Inst.constExt fun _ : Unit => g0) () x₂ ≤
          Inst.totalExt (Inst.constExt fun _ : Unit => g0) () x₁ := by
        by_contra hc
        push Not at hc
        have : 0 < (l₂ - l₁) * (Inst.totalExt (Inst.constExt fun _ : Unit => g0) () x₂ -
            Inst.totalExt (Inst.constExt fun _ : Unit => g0) () x₁) :=
          mul_pos (by linarith) (by linarith)
        linarith
      have : N.G1 g0 x₂ ≤ N.G1 g0 x₁ := hle
      linarith
    · rw [heq, sub_self, zero_mul, zero_pow two_ne_zero] at hsq
      have : m * D = 0 := by nlinarith [sq_nonneg (m * D)]
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hm.ne'
      · rw [h0]
  refine ⟨by linarith, ?_⟩
  exact (pow_le_pow_iff_left₀ (mul_nonneg hm.le hDnn)
    (mul_nonneg (by linarith) hG0) two_ne_zero).1 hsq
