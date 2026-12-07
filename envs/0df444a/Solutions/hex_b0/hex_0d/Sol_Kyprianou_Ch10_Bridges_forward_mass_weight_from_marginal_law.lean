-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.forward_mass_weight_from_marginal_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:18:54.680925+00:00
-- url     : https://prove2.me/submissions/ceeed119-38ce-46d7-8e21-bb53f5bb6bfe

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

set_option autoImplicit false

theorem solution
    {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY) (x t : Time) (ht : 0 < t)
    (C : Conditioning.CandidateLaw ΩY)
    (hC : IsPopulationConditioning Y 0 x C)
    (hQ : Conditioning.HasConditionedProbability C)
    (hm : AEMeasurable (fun w => lampertiForward X (fun _ => ⊤) w t) (X.law (x : ℝ)))
    (hLaw : (X.law (x : ℝ)).map (fun w => lampertiForward X (fun _ => ⊤) w t) =
      (Y.law x).map (Y.process t)) :
    (∫⁻ w, ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ))
      ∂X.law (x : ℝ)) = 1 := by
  let g : Mass → Mass := fun z => ENNReal.ofReal (z.toReal / (x : ℝ))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.div_const _)
  calc
    _ = ∫⁻ z, g z ∂(X.law (x : ℝ)).map (fun w => lampertiForward X (fun _ => ⊤) w t) :=
      (lintegral_map' hg.aemeasurable hm).symm
    _ = ∫⁻ z, g z ∂(Y.law x).map (Y.process t) := by rw [hLaw]
    _ = ∫⁻ w, populationDensity Y 0 x t w ∂Y.law x := by
      rw [lintegral_map hg (Y.measurable_coordinate t)]
      simp only [g, populationDensity, zero_mul, Real.exp_zero, one_mul]
    _ = 1 := by
      have h := hC.2.2 t univ ht MeasurableSet.univ
      rw [Measure.restrict_univ] at h
      exact h.symm.trans hQ
