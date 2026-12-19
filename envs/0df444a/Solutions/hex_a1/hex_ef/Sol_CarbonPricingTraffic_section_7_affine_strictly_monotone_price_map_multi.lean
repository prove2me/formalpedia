-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_strictly_monotone_price_map_multi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:40:08.353012+00:00
-- url     : https://prove2.me/submissions/14a8cb92-0835-40fc-af4f-97556bacf16e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ca.hex_cf.Thm_CarbonPricingTraffic_section_7_affine_support_convex_multi
import Theorems.hex_52.hex_aa.Thm_CarbonPricingTraffic_section_7_affine_multi_price_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : J → N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : (J → ℝ) → N.Flow, Continuous xf ∧
      (∀ (l : J → ℝ) (y : N.Flow), y ∈ N.WE τ (Inst.constExt g0) l ↔ y = xf l) ∧
      let c : (J → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
      let S : (J → ℝ) → Set N.Path := fun l =>
        {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
      ∃ F : Finset (Set N.Path), F.card ≤ 2 ^ Fintype.card N.Path ∧ (∀ l, S l ∈ F) ∧
        ∀ S₀ ∈ F, ∀ (l₁ l₂ : J → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ → S l₂ = S₀ →
          S (μ • l₁ + (1 - μ) • l₂) = S₀ ∧
          xf (μ • l₁ + (1 - μ) • l₂) = μ • xf l₁ + (1 - μ) • xf l₂ ∧
          ∀ j, Inst.totalExt (Inst.constExt g0) j (xf (μ • l₁ + (1 - μ) • l₂)) =
            μ * Inst.totalExt (Inst.constExt g0) j (xf l₁) +
              (1 - μ) * Inst.totalExt (Inst.constExt g0) j (xf l₂) := by
  intro τ
  obtain ⟨m, -, -, xf, hxc, hiff⟩ := section_7_affine_multi_price_lipschitz N A b g0 hA
  refine ⟨xf, hxc, hiff, ?_⟩
  intro c S
  classical
  refine ⟨Finset.univ, ?_, fun l => Finset.mem_univ _, ?_⟩
  · rw [Finset.card_univ, Fintype.card_set]
  · intro S₀ _ l₁ l₂ μ hμ0 hμ1 hS₁ hS₂
    have hx₁ : xf l₁ ∈ N.WE τ (Inst.constExt g0) l₁ := (hiff _ _).2 rfl
    have hx₂ : xf l₂ ∈ N.WE τ (Inst.constExt g0) l₂ := (hiff _ _).2 rfl
    have hT : ∀ ip : N.Path, (∀ q : N.P ip.1, c l₁ (xf l₁) ip ≤ c l₁ (xf l₁) ⟨ip.1, q⟩) ↔
        (∀ q : N.P ip.1, c l₂ (xf l₂) ip ≤ c l₂ (xf l₂) ⟨ip.1, q⟩) := by
      intro ip
      have := Set.ext_iff.mp (hS₁.trans hS₂.symm) ip
      exact this
    obtain ⟨hWE, hSμ⟩ := section_7_affine_support_convex_multi N A b g0 (xf l₁) (xf l₂) l₁ l₂
      hx₁ hx₂ hT μ hμ0 hμ1
    have hxeq : xf (μ • l₁ + (1 - μ) • l₂) = μ • xf l₁ + (1 - μ) • xf l₂ :=
      ((hiff _ _).1 hWE).symm
    refine ⟨?_, hxeq, fun j => ?_⟩
    · rw [← hS₁]
      ext ip
      show (∀ q : N.P ip.1, c (μ • l₁ + (1 - μ) • l₂) (xf (μ • l₁ + (1 - μ) • l₂)) ip ≤
          c (μ • l₁ + (1 - μ) • l₂) (xf (μ • l₁ + (1 - μ) • l₂)) ⟨ip.1, q⟩) ↔
        (∀ q : N.P ip.1, c l₁ (xf l₁) ip ≤ c l₁ (xf l₁) ⟨ip.1, q⟩)
      rw [hxeq]
      exact hSμ ip
    · rw [hxeq]
      simp only [Inst.totalExt, Inst.constExt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
