-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_killed_increment_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:56:45.062988+00:00
-- url     : https://prove2.me/submissions/6383980c-ac81-46ff-8b02-1f58246a6b66

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (hζ : Measurable ζ)
    (T : Mechanism.Parameters) (hExp : HasKilledLaplaceExponent X ζ T) (d : Time) :
    let μ := Measure.map (X.path d) ((X.law 0).restrict {w | (d : Mass) < ζ w})
    IsFiniteMeasure μ ∧ ∀ q : Time,
      Integrable (fun z : ℝ => Real.exp (-((q : ℝ) * z))) μ ∧
      (∫⁻ z, ENNReal.ofReal (Real.exp (-((q : ℝ) * z))) ∂μ) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * Mechanism.psi T q)) := by
  let S := {w | (d : Mass) < ζ w}
  let μ := Measure.map (X.path d) ((X.law 0).restrict S)
  letI := X.probability 0
  have hS : MeasurableSet S := measurableSet_lt measurable_const hζ
  change IsFiniteMeasure μ ∧ _
  refine ⟨inferInstance,?_⟩
  intro q
  let f (z : ℝ) := Real.exp (-((q : ℝ) * z))
  have hf : Measurable f :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_id).neg)
  have he : (∫⁻ z, ENNReal.ofReal (f z) ∂μ) =
      ENNReal.ofReal (Real.exp ((d : ℝ) * Mechanism.psi T q)) := by
    calc
      _ = ∫⁻ w in S, ENNReal.ofReal (f (X.path d w)) ∂X.law 0 := by
        simpa [μ,Function.comp_def] using
          (lintegral_map (μ := (X.law 0).restrict S)
            (ENNReal.measurable_ofReal.comp hf) (X.coordinate_measurable d))
      _ = _ := by
        rw [← lintegral_indicator hS]
        convert hExp 0 d q using 1
        apply lintegral_congr
        intro w
        by_cases hw : (d : Mass) < ζ w <;> simp [S,hw,f]
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)).mp (he ▸ ENNReal.ofReal_ne_top),he⟩
