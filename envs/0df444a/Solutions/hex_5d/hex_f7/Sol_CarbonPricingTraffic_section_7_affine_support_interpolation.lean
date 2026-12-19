-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_support_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:32:46.674888+00:00
-- url     : https://prove2.me/submissions/a4687bb4-ef3d-4a8e-ad32-1747eec9badf

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (x₁ x₂ : N.Flow) (l₁ l₂ : ℝ)
    (hf₁ : x₁ ∈ N.feasible) (hf₂ : x₂ ∈ N.feasible) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    (∀ (i : N.I) (p : N.P i), (0 < x₁ ⟨i, p⟩ ∨ 0 < x₂ ⟨i, p⟩) → ∀ q : N.P i,
      c l₁ x₁ ⟨i, p⟩ ≤ c l₁ x₁ ⟨i, q⟩ ∧ c l₂ x₂ ⟨i, p⟩ ≤ c l₂ x₂ ⟨i, q⟩) →
    ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      μ • x₁ + (1 - μ) • x₂ ∈ N.WE1 τ g0 (μ * l₁ + (1 - μ) * l₂) ∧
      N.G1 g0 (μ • x₁ + (1 - μ) • x₂) = μ * N.G1 g0 x₁ + (1 - μ) * N.G1 g0 x₂ := by
  intro τ c htight μ hμ0 hμ1
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      c l x ip = ∑ q, A ip q * x q + b ip + l * g0 ip := by
    intro l x ip
    simp only [c, Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
    rfl
  have hcomb : ∀ ip : N.Path,
      c (μ * l₁ + (1 - μ) * l₂) (μ • x₁ + (1 - μ) • x₂) ip =
        μ * c l₁ x₁ ip + (1 - μ) * c l₂ x₂ ip := by
    intro ip
    rw [hc, hc, hc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ q, A ip q * (μ * x₁ q) = μ * ∑ q, A ip q * x₁ q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∑ q, A ip q * ((1 - μ) * x₂ q) = (1 - μ) * ∑ q, A ip q * x₂ q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [e1, e2]; ring
  obtain ⟨h0₁, hd₁⟩ := hf₁
  obtain ⟨h0₂, hd₂⟩ := hf₂
  have hμ' : 0 ≤ 1 - μ := by linarith
  refine ⟨⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hμ0 (h0₁ ip)) (mul_nonneg hμ' (h0₂ ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hd₁ i, hd₂ i]
    ring
  · have hused : 0 < x₁ ⟨i, p⟩ ∨ 0 < x₂ ⟨i, p⟩ := by
      by_contra hno
      push Not at hno
      have : (μ • x₁ + (1 - μ) • x₂) ⟨i, p⟩ ≤ 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [h0₁ ⟨i, p⟩, h0₂ ⟨i, p⟩, hno.1, hno.2]
      linarith
    obtain ⟨t1, t2⟩ := htight i p hused q
    change c _ _ ⟨i, p⟩ ≤ c _ _ ⟨i, q⟩
    rw [hcomb, hcomb]
    nlinarith [mul_le_mul_of_nonneg_left t1 hμ0, mul_le_mul_of_nonneg_left t2 hμ']
  · show ∑ ip, g0 ip * (μ • x₁ + (1 - μ) • x₂) ip = μ * ∑ ip, g0 ip * x₁ ip +
      (1 - μ) * ∑ ip, g0 ip * x₂ ip
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun ip _ => by ring
