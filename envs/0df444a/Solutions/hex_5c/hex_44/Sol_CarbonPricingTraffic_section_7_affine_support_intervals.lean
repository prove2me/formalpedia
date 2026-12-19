-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_support_intervals
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:42:40.647064+00:00
-- url     : https://prove2.me/submissions/be3d7543-febc-4678-9563-b26d9aa05be7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5d.hex_f7.Thm_CarbonPricingTraffic_section_7_affine_support_interpolation

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ) (xf : ℝ → N.Flow) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
    let S : ℝ → Set N.Path := fun l =>
      {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
    (∀ l, 0 ≤ l → xf l ∈ N.WE1 τ g0 l) → (∀ l, 0 ≤ l → ∀ y ∈ N.WE1 τ g0 l, y = xf l) →
    ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S l₂ →
      xf (μ * l₁ + (1 - μ) * l₂) = μ • xf l₁ + (1 - μ) • xf l₂ ∧
      S (μ * l₁ + (1 - μ) * l₂) = S l₁ := by
  intro τ c S hx huniq l₁ l₂ μ h₁ h₂ hμ0 hμ1 hS
  have hμ' : 0 ≤ 1 - μ := by linarith
  have hl : 0 ≤ μ * l₁ + (1 - μ) * l₂ := add_nonneg (mul_nonneg hμ0 h₁) (mul_nonneg hμ' h₂)
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      c l x ip = ∑ q, A ip q * x q + b ip + l * g0 ip := by
    intro l x ip
    simp only [c, Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
    rfl
  have hcomb : ∀ ip : N.Path,
      c (μ * l₁ + (1 - μ) * l₂) (μ • xf l₁ + (1 - μ) • xf l₂) ip =
        μ * c l₁ (xf l₁) ip + (1 - μ) * c l₂ (xf l₂) ip := by
    intro ip
    rw [hc, hc, hc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ q, A ip q * (μ * xf l₁ q) = μ * ∑ q, A ip q * xf l₁ q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    have e2 : ∑ q, A ip q * ((1 - μ) * xf l₂ q) = (1 - μ) * ∑ q, A ip q * xf l₂ q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [e1, e2]; ring
  -- used paths are tight
  have used_tight : ∀ l, 0 ≤ l → ∀ (i : N.I) (p : N.P i), 0 < xf l ⟨i, p⟩ →
      (⟨i, p⟩ : N.Path) ∈ S l := by
    intro l hl0 i p hp q
    exact (hx l hl0).2 i p q hp
  -- the common tight support hypothesis of the interpolation theorem
  have htight : ∀ (i : N.I) (p : N.P i), (0 < xf l₁ ⟨i, p⟩ ∨ 0 < xf l₂ ⟨i, p⟩) → ∀ q : N.P i,
      c l₁ (xf l₁) ⟨i, p⟩ ≤ c l₁ (xf l₁) ⟨i, q⟩ ∧ c l₂ (xf l₂) ⟨i, p⟩ ≤ c l₂ (xf l₂) ⟨i, q⟩ := by
    intro i p hp q
    have hmem : (⟨i, p⟩ : N.Path) ∈ S l₁ ∧ (⟨i, p⟩ : N.Path) ∈ S l₂ := by
      rcases hp with h | h
      · have := used_tight l₁ h₁ i p h
        exact ⟨this, hS ▸ this⟩
      · have := used_tight l₂ h₂ i p h
        exact ⟨hS.symm ▸ this, this⟩
    exact ⟨hmem.1 q, hmem.2 q⟩
  have hinterp := (section_7_affine_support_interpolation N A b g0 (xf l₁) (xf l₂) l₁ l₂
    (hx l₁ h₁).1 (hx l₂ h₂).1 htight μ hμ0 hμ1).1
  have hxeq : xf (μ * l₁ + (1 - μ) * l₂) = μ • xf l₁ + (1 - μ) • xf l₂ :=
    (huniq _ hl _ hinterp).symm
  refine ⟨hxeq, ?_⟩
  ext ⟨i, p⟩
  show (∀ q : N.P i, c (μ * l₁ + (1 - μ) * l₂) (xf (μ * l₁ + (1 - μ) * l₂)) ⟨i, p⟩ ≤
      c (μ * l₁ + (1 - μ) * l₂) (xf (μ * l₁ + (1 - μ) * l₂)) ⟨i, q⟩) ↔
    (∀ q : N.P i, c l₁ (xf l₁) ⟨i, p⟩ ≤ c l₁ (xf l₁) ⟨i, q⟩)
  rw [hxeq]
  simp only [hcomb]
  constructor
  · intro h q
    -- a cheapest path at λ₁, which is also cheapest at λ₂
    obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image Finset.univ
      (fun q : N.P i => c l₁ (xf l₁) ⟨i, q⟩) Finset.univ_nonempty
    have hq₀S : (⟨i, q₀⟩ : N.Path) ∈ S l₁ := fun q => hq₀ q (Finset.mem_univ q)
    have hq₀S2 : (⟨i, q₀⟩ : N.Path) ∈ S l₂ := hS ▸ hq₀S
    by_contra hnot
    push Not at hnot
    -- p is not cheapest at λ₁, hence not at λ₂ either
    have hp1 : c l₁ (xf l₁) ⟨i, q₀⟩ < c l₁ (xf l₁) ⟨i, p⟩ :=
      lt_of_le_of_lt (hq₀S q) hnot
    have hp2 : c l₂ (xf l₂) ⟨i, q₀⟩ < c l₂ (xf l₂) ⟨i, p⟩ := by
      by_contra hc2
      push Not at hc2
      have hpS2 : (⟨i, p⟩ : N.Path) ∈ S l₂ := fun r => le_trans hc2 (hq₀S2 r)
      have hpS1 : (⟨i, p⟩ : N.Path) ∈ S l₁ := hS.symm ▸ hpS2
      exact absurd (hpS1 q) (not_le.2 hnot)
    have := h q₀
    rcases hμ0.lt_or_eq with hpos | hzero
    · nlinarith [mul_lt_mul_of_pos_left hp1 hpos, mul_le_mul_of_nonneg_left hp2.le hμ']
    · rw [← hzero] at this
      nlinarith
  · intro h q
    have h2 : (⟨i, p⟩ : N.Path) ∈ S l₂ := hS ▸ (h : (⟨i, p⟩ : N.Path) ∈ S l₁)
    nlinarith [mul_le_mul_of_nonneg_left (h q) hμ0, mul_le_mul_of_nonneg_left (h2 q) hμ']
