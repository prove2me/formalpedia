-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_diminishing_returns
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:16:39.067152+00:00
-- url     : https://prove2.me/submissions/39ae7cba-ad0f-4772-a5ce-026d8a4edaa4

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
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 < t) (x : N.Flow)
    (hx : x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t)) (x₀ : N.Flow)
    (hx₀ : x₀ ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => 0)) :
    (∀ y ∈ N.feasible, Ψ x - Ψ y ≤ (Φ y - Φ x) / t) ∧
      (∀ y ∈ N.feasible, Ψ x - Ψ y ≤ (Φ y - Φ x₀) / t) ∧
      Φ x - Φ x₀ ≤ t * (Ψ x₀ - Ψ x) := by
  have hmin : ∀ s, 0 ≤ s → ∀ z ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => s),
      ∀ y ∈ N.feasible, Φ z + s * Ψ z ≤ Φ y + s * Ψ y := by
    intro s hs z hz
    exact ((proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ s hs)).1 z hz.1).1 hz
  have h1 : ∀ y ∈ N.feasible, Ψ x - Ψ y ≤ (Φ y - Φ x) / t := by
    intro y hy
    have := hmin t ht.le x hx y hy
    rw [le_div_iff₀ ht]
    linarith
  have h0 : Φ x₀ ≤ Φ x := by
    have := hmin 0 le_rfl x₀ hx₀ x hx.1
    linarith
  refine ⟨h1, fun y hy => (h1 y hy).trans ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) ht.le
  · have := hmin t ht.le x hx x₀ hx₀.1
    linarith
