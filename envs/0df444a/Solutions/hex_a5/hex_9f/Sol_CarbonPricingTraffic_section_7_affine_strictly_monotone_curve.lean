-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_strictly_monotone_curve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:06:27.937747+00:00
-- url     : https://prove2.me/submissions/1511cb25-cc9f-4d71-ad86-33380129c296

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_ab.hex_ee.Thm_CarbonPricingTraffic_section_7_affine_piecewise_structure
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      let c : ℝ → N.Flow → N.Flow := fun l => Inst.pricedCost τ (N.single g0) (fun _ => l)
      let S : ℝ → Set N.Path := fun l =>
        {ip | ∀ q : N.P ip.1, c l (xf l) ip ≤ c l (xf l) ⟨ip.1, q⟩}
      let G : ℝ → ℝ := fun l => ∑ p, g0 p * xf l p
      ∃ F : Finset (Set N.Path), F.card ≤ 2 ^ Fintype.card N.Path ∧
        (∀ l, 0 ≤ l → S l ∈ F) ∧
        ∀ S₀ ∈ F, ∀ l₁ l₂ μ : ℝ, 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ μ → μ ≤ 1 → S l₁ = S₀ → S l₂ = S₀ →
          S (μ * l₁ + (1 - μ) * l₂) = S₀ ∧
          xf (μ * l₁ + (1 - μ) * l₂) = μ • xf l₁ + (1 - μ) • xf l₂ ∧
          G (μ * l₁ + (1 - μ) * l₂) = μ * G l₁ + (1 - μ) * G l₂ := by
  intro τ
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => l) x ip = ∑ q, A ip q * x q + b ip + l * g0 ip := by
    intro l x ip
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
    rfl
  have hex : ∀ l : ℝ, ∃ x, x ∈ N.WE1 τ g0 l := by
    intro l
    have hcont : Continuous (Inst.pricedCost τ (N.single g0) (fun _ => l)) := by
      have : Inst.pricedCost τ (N.single g0) (fun _ => l) =
          fun x ip => ∑ q, A ip q * x q + b ip + l * g0 ip := by
        funext x ip; exact hc l x ip
      rw [this]; fun_prop
    obtain ⟨x, -, -, hw⟩ := lemma_3_1_wardrop_existence N _ hcont.continuousOn
    exact ⟨x, hw⟩
  have huniq : ∀ l : ℝ, ∀ y ∈ N.WE1 τ g0 l, ∀ z ∈ N.WE1 τ g0 l, y = z := by
    intro l y hy z hz
    have hy' : N.IsWardrop (Inst.pricedCost τ (N.single g0) (fun _ => l)) y := hy
    have hz' : N.IsWardrop (Inst.pricedCost τ (N.single g0) (fun _ => l)) z := hz
    have vy := (lemma_3_1 N _ y hy'.1).1 hy' z hz'.1
    have vz := (lemma_3_1 N _ z hz'.1).1 hz' y hy'.1
    by_contra hne
    have hw0 : y - z ≠ 0 := fun h => hne (sub_eq_zero.1 h)
    have pos := hA (y - z) hw0
    have key : ∑ p, (y - z) p * ∑ q, A p q * (y - z) q =
        -(∑ ip, Inst.pricedCost τ (N.single g0) (fun _ => l) y ip * (z ip - y ip) +
          ∑ ip, Inst.pricedCost τ (N.single g0) (fun _ => l) z ip * (y ip - z ip)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hc, hc]
      have e : ∑ q, A p q * (y - z) q = ∑ q, A p q * y q - ∑ q, A p q * z q := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ => by simp only [Pi.sub_apply]; ring
      rw [e]
      simp only [Pi.sub_apply]
      ring
    linarith
  choose xf hxf using hex
  refine ⟨xf, fun l y => ⟨fun hy => huniq l y hy (xf l) (hxf l), fun h => h ▸ hxf l⟩, ?_⟩
  exact section_7_affine_piecewise_structure N A b g0 xf (fun l _ => hxf l)
    (fun l _ y hy => huniq l y hy (xf l) (hxf l))
