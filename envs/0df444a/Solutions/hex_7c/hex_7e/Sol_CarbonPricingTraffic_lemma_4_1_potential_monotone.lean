-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_potential_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:47:38.246171+00:00
-- url     : https://prove2.me/submissions/e4920ed2-a95c-4f70-9ff6-8dd266fa4aff

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le


/-- `Φ + t Ψ` is a convex potential of `τ + t g` for `t ≥ 0`. -/
theorem pot_add (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * Ψ x)
      (Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t)) := by
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  obtain ⟨⟨hdΨ, hgΨ⟩, hcΨ⟩ := hΨ
  refine ⟨⟨hdΦ.add (hdΨ.const_mul t), fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * Ψ x)
        (fderivWithin ℝ Φ (Ici 0) x + t • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
      (hdΦ x hx0).hasFDerivWithinAt.add ((hdΨ x hx0).hasFDerivWithinAt.const_mul t)
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hgΦ x hx a, hgΨ x hx a, smul_eq_mul]
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
  · exact hcΦ.add (hcΨ.smul ht)

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂)
    (x₁ x₂ : N.Flow) (hx₁ : x₁ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₁))
    (hx₂ : x₂ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t₂)) :
    Ψ x₂ ≤ Ψ x₁ ∧ Φ x₁ ≤ Φ x₂ := by
  have hWE : ∀ t, 0 ≤ t → ∀ z ∈ N.feasible,
      (z ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t) ↔
        ∀ y ∈ N.feasible, Φ z + t * Ψ z ≤ Φ y + t * Ψ y) := by
    intro t ht0 z hz
    exact (proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ t ht0)).1 z hz
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht.le
  have h1 := (hWE t₁ ht₁ x₁ hx₁.1).1 hx₁ x₂ hx₂.1
  have h2 := (hWE t₂ ht₂ x₂ hx₂.1).1 hx₂ x₁ hx₁.1
  have hΨle : Ψ x₂ ≤ Ψ x₁ := by
    by_contra h
    push_neg at h
    have : (t₂ - t₁) * (Ψ x₁ - Ψ x₂) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith
  refine ⟨hΨle, ?_⟩
  have := mul_nonneg ht₁ (sub_nonneg.2 hΨle)
  nlinarith
