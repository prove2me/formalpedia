-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:10:15.88968+00:00
-- url     : https://prove2.me/submissions/4459c5f3-c930-4022-be3c-377e80a5993e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (hpos : ∀ x ∈ N.feasible, ∀ ip, 0 < τ x ip) (ℓ : N.Path → ℝ) (hℓ : ∀ ip, 0 < ℓ ip)
    (e : J → ℝ → ℝ) (he : ∀ j, ContinuousOn (e j) (Set.Ioi 0)) (price : J → ℝ) :
    let g : J → N.Flow → N.Flow := fun j x ip => ℓ ip * e j (ℓ ip / τ x ip)
    ∃ x ∈ N.WE τ g price, ∀ y ∈ N.feasible,
      ∑ ip, Inst.pricedCost τ g price x ip * x ip ≤ ∑ ip, Inst.pricedCost τ g price x ip * y ip := by
  intro g
  have hτc : ∀ ip, ContinuousOn (fun x : N.Flow => τ x ip) N.feasible :=
    fun ip => (continuous_apply ip).comp_continuousOn hτ
  have hc : ContinuousOn (Inst.pricedCost τ g price) N.feasible := by
    refine continuousOn_pi.2 fun ip => ?_
    show ContinuousOn (fun x => τ x ip + ∑ j, price j * (ℓ ip * e j (ℓ ip / τ x ip))) N.feasible
    refine (hτc ip).add (continuousOn_finset_sum _ fun j _ => ?_)
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    refine (he j).comp (continuousOn_const.div (hτc ip) fun x hx => (hpos x hx ip).ne') ?_
    intro x hx
    exact div_pos (hℓ ip) (hpos x hx ip)
  obtain ⟨x, _, hvi, hw⟩ := lemma_3_1_wardrop_existence N _ hc
  exact ⟨x, hw, hvi⟩
