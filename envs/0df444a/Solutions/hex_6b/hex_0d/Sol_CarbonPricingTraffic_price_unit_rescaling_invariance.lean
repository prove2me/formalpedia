-- Prove2me | solution 1 for CarbonPricingTraffic.price_unit_rescaling_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:12:18.009226+00:00
-- url     : https://prove2.me/submissions/5ae5bd16-21a6-4029-bc6e-93c0b96d603b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g : J → N.Path → ℝ) (s : J → ℝ) (hs : ∀ j, s j ≠ 0) (l : J → ℝ) :
    N.WE τ (Inst.constExt (fun j ip => s j * g j ip)) (fun j => l j / s j) =
        N.WE τ (Inst.constExt g) l ∧
      ∀ j (x : N.Flow), Inst.totalExt (Inst.constExt (fun j ip => s j * g j ip)) j x =
        s j * Inst.totalExt (Inst.constExt g) j x := by
  refine ⟨?_, fun j x => ?_⟩
  · have hcost : Inst.pricedCost τ (Inst.constExt (fun j ip => s j * g j ip)) (fun j => l j / s j) =
        Inst.pricedCost τ (Inst.constExt g) l := by
      funext x ip
      simp only [Inst.pricedCost, Inst.constExt]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by field_simp [hs j]
    simp only [Inst.WE, hcost]
  · simp only [Inst.totalExt, Inst.constExt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
