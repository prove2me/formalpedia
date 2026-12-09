-- Prove2me | solution 1 for Noba2021.Bridges.compensatedExponentCutoffSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:50:20.577334+00:00
-- url     : https://prove2.me/submissions/413ee171-3554-4c99-8984-42593b797166

import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (ξ η : ℝ)
    (hη : 0 < η) :
    let S := {z : ℝ | |z| < η}
    let A := {z : ℝ | η ≤ |z|}
    let c (z : ℝ) : ℂ := if |z| < 1 then (z:ℂ) else 0
    (∫ z, levyCompensatedIntegrand ξ z ∂μ) =
      (∫ z in S, levyCompensatedIntegrand ξ z ∂μ) +
        (∫ z in A, Complex.exp ((z:ℂ)*(ξ:ℂ)*Complex.I)-1 ∂μ) -
          (ξ:ℂ)*Complex.I*(∫ z in A, c z ∂μ) := by
  dsimp only
  let S := {z : ℝ | |z| < η}
  let A := {z : ℝ | η ≤ |z|}
  let g (z : ℝ) : ℂ := if |z| < 1 then (z:ℂ) else 0
  let f := levyCompensatedIntegrand ξ
  let J (z : ℝ) := Complex.exp ((z:ℂ)*(ξ:ℂ)*Complex.I)-1
  let c : ℂ := (ξ:ℂ)*Complex.I
  letI : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hμ.measure_setOf_abs_ge_lt_top hη⟩
  have he : Sᶜ = A := by ext z; simp [S,A,not_lt]
  have hS : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hgm : Measurable g := Measurable.ite
    (measurableSet_lt continuous_abs.measurable measurable_const)
    Complex.continuous_ofReal.measurable measurable_const
  have hgi : Integrable g (μ.restrict A) := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      unfold g
      split_ifs with h
      · simpa only [Complex.norm_real,Real.norm_eq_abs] using h.le
      · simp))
  have hfi : Integrable f μ := ProbabilityTheory.integrable_levyCompensatedIntegrand hμ ξ
  have hj : J = fun z => f z+c*g z := by
    funext z
    unfold J f c g levyCompensatedIntegrand
    split_ifs <;> push_cast <;> ring
  change (∫ z, f z ∂μ) = _
  rw [← integral_add_compl hS hfi,he]
  change _ = (∫ z in S, f z ∂μ)+(∫ z in A, J z ∂μ)-c*(∫ z in A, g z ∂μ)
  rw [hj,integral_add hfi.restrict (hgi.const_mul c),integral_const_mul]
  ring
