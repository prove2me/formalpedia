-- Prove2me | solution 1 for Noba2021.Bridges.generatorCutoffSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:42:30.472524+00:00
-- url     : https://prove2.me/submissions/0d06525e-5e9b-440a-be52-caede20931df

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (w d : ℝ → ℝ)
    (x η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) (hI : Integrable (jumpIntegrand w d x) μ) :
    let S := {z : ℝ | |z| < η}
    let A := {z : ℝ | η ≤ |z|}
    let c (z : ℝ) := if |z| < 1 then z else 0
    (∫ z, jumpIntegrand w d x z ∂μ) =
      (∫ z in S, (w (x+z)-w x-d x*z) ∂μ) +
        (∫ z in A, (w (x+z)-w x) ∂μ) - d x*(∫ z in A, c z ∂μ) := by
  dsimp only
  let S := {z : ℝ | |z| < η}
  let A := {z : ℝ | η ≤ |z|}
  let c (z : ℝ) := if |z| < 1 then z else 0
  let J := jumpIntegrand w d x
  have hS : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_abs
  have he : Sᶜ = A := by ext z; simp [S,A,not_lt]
  letI : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hμ.measure_setOf_abs_ge_lt_top hη⟩
  have hm : Measurable c := Measurable.ite
    (measurableSet_lt measurable_abs measurable_const) measurable_id measurable_const
  have hc : Integrable c (μ.restrict A) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (fun z => ?_))
    unfold c
    split_ifs with h
    · simpa only [Real.norm_eq_abs] using h.le
    · norm_num
  have hjS : (∫ z in S, J z ∂μ) = ∫ z in S, w (x+z)-w x-d x*z ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hS] with z hz
    change |z|<η at hz
    simp [J,jumpIntegrand,if_pos (hz.trans_le hη₁)]
  have hjA : (∫ z in A, w (x+z)-w x ∂μ) =
      (∫ z in A, J z ∂μ) + d x*(∫ z in A, c z ∂μ) := by
    have H := integral_add (f := J) (g := fun z => d x*c z) (hI.restrict (s:=A)) (hc.const_mul _)
    change (∫ z in A, J z+d x*c z ∂μ)=_ at H
    rw [integral_const_mul] at H
    convert H using 1
    apply integral_congr_ae
    refine Eventually.of_forall (fun z => ?_)
    change w (x+z)-w x = J z+d x*c z
    unfold J c jumpIntegrand
    split_ifs <;> ring
  change (∫ z, J z ∂μ) = _
  rw [← integral_add_compl hS hI,he,hjS,hjA]
  ring
