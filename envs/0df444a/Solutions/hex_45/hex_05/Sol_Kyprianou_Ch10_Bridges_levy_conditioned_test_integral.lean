-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.levy_conditioned_test_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:47.5517+00:00
-- url     : https://prove2.me/submissions/3f8b3ed5-8617-4632-a43b-97095406fdc6

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x t : Time) (ht : 0 < t)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C)
    (f : ℝ → Mass) (hf : Measurable f) :
    (∫⁻ w, f (X.path t w) ∂C.tilted) =
      ∫⁻ w, (if (t : Mass) < Levy.firstStrictNegative X.path w
        then ENNReal.ofReal (X.path t w / (x : ℝ)) else 0) * f (X.path t w)
        ∂X.law (x : ℝ) := by
  let D := fun w : Ω => if (t : Mass) < Levy.firstStrictNegative X.path w
    then ENNReal.ofReal (X.path t w / (x : ℝ)) else 0
  let P := X.law (x : ℝ)
  have H := Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing (m := m) X
  have hm : levyNaturalPast X t ≤ m := H.2.1 t
  have hD : Measurable D := by
    apply Measurable.ite
    · exact measurableSet_lt measurable_const
        (Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable X hX)
    · exact ENNReal.measurable_ofReal.comp ((X.coordinate_measurable t).div_const _)
    · exact measurable_const
  have hF : Measurable[(levyNaturalPast X t)] (fun w => f (X.path t w)) := hf.comp (H.2.2 t t le_rfl)
  have hFm : Measurable (fun w => f (X.path t w)) := hf.comp (X.coordinate_measurable t)
  have hEq : C.tilted.trim hm = (P.withDensity D).trim hm := by
    refine @Measure.ext Ω (levyNaturalPast X t) _ _ ?_
    intro A hA
    rw [trim_measurableSet_eq hm hA,trim_measurableSet_eq hm hA,
      withDensity_apply _ (hm A hA)]
    have hAF : MeasurableSet[C.filtration t] A := by
      rw [hC.2.1 t]
      exact hA
    exact hC.2.2 t A ht hAF
  change _ = ∫⁻ w, D w * f (X.path t w) ∂P
  rw [← lintegral_trim hm hF,hEq,lintegral_trim hm hF,
    lintegral_withDensity_eq_lintegral_mul P hD hFm]
  rfl
