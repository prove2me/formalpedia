-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_minimal_price_inverse_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:19:37.639943+00:00
-- url     : https://prove2.me/submissions/de6c84c2-af6b-46c9-a8a8-7748d546d661

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8c.hex_fe.Thm_CarbonPricingTraffic_section_7_affine_curve_lipschitz
import Theorems.hex_a3.hex_27.Thm_CarbonPricingTraffic_section_7_affine_emission_price_sensitivity

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧ ∀ B₁ B₂ l₁ l₂ : ℝ, B₁ ≤ B₂ → (∀ x₀ ∈ N.WE1 τ g0 0, B₂ ≤ N.G1 g0 x₀) →
      IsLeast {l | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B₁} l₁ →
      IsLeast {l | 0 ≤ l ∧ ∃ x ∈ N.WE1 τ g0 l, N.G1 g0 x ≤ B₂} l₂ →
      m * (B₂ - B₁) ≤ (l₁ - l₂) * ∑ ip, g0 ip ^ 2 := by
  intro τ
  obtain ⟨-, -, -, xf, hxc, hu⟩ := section_7_affine_curve_lipschitz N A b g0 hA
  obtain ⟨m, hm, hsens⟩ := section_7_affine_emission_price_sensitivity N A b g0 hA
  refine ⟨m, hm, ?_⟩
  intro B₁ B₂ l₁ l₂ hB h0 ⟨⟨hl₁0, y₁, hy₁, hy₁B⟩, _⟩ ⟨⟨hl₂0, y₂, hy₂, hy₂B⟩, hl₂min⟩
  have hmem : ∀ l, xf l ∈ N.WE1 τ g0 l := fun l => (hu l (xf l)).mpr rfl
  set Γ : ℝ → ℝ := fun l => N.G1 g0 (xf l) with hΓ
  have hy₁e : y₁ = xf l₁ := (hu l₁ y₁).mp hy₁
  have hy₂e : y₂ = xf l₂ := (hu l₂ y₂).mp hy₂
  subst hy₁e hy₂e
  have anti : ∀ a c, a ≤ c → Γ c ≤ Γ a := fun a c h =>
    (hsens a c h (xf a) (hmem a) (xf c) (hmem c)).1
  have hGc : Continuous Γ := by
    have : Continuous (fun x : N.Flow => N.G1 g0 x) := by
      unfold Inst.G1
      exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_apply p)
    exact this.comp hxc
  -- `l₂ ≤ l₁`
  have h21 : l₂ ≤ l₁ := hl₂min ⟨hl₁0, xf l₁, hmem l₁, hy₁B.trans hB⟩
  -- tightness at `l₂`
  have htight : Γ l₂ = B₂ := by
    apply le_antisymm hy₂B
    rcases eq_or_lt_of_le hl₂0 with h | hpos
    · rw [← h]; exact h0 _ (hmem 0)
    · have hbelow : ∀ l, 0 ≤ l → l < l₂ → B₂ < Γ l := by
        intro l h1 h2
        by_contra h
        push Not at h
        exact absurd (hl₂min ⟨h1, xf l, hmem l, h⟩) (not_le.mpr h2)
      have hcl : IsClosed (Γ ⁻¹' Set.Ici B₂) := isClosed_Ici.preimage hGc
      have hsub : Set.Ico 0 l₂ ⊆ Γ ⁻¹' Set.Ici B₂ := fun l hl => (hbelow l hl.1 hl.2).le
      have := closure_minimal hsub hcl
      rw [closure_Ico hpos.ne] at this
      exact this ⟨hl₂0, le_rfl⟩
  have hs := (hsens l₂ l₁ h21 (xf l₂) (hmem l₂) (xf l₁) (hmem l₁)).2
  have : m * (B₂ - B₁) ≤ m * (Γ l₂ - Γ l₁) := by
    apply mul_le_mul_of_nonneg_left _ hm.le
    have : Γ l₁ ≤ B₁ := hy₁B
    linarith
  exact this.trans hs
