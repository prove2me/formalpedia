-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_conditional_transform_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:51:56.443686+00:00
-- url     : https://prove2.me/submissions/edcd1407-8ce6-4111-a47d-6d67840765fe

import Definitions.hex_73.hex_10.Def_Kyprianou_Ch08_GOUCompletion_v4
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.FieldSimp
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
import Theorems.hex_ee.hex_1e.Thm_Kyprianou_Ch08_StageB_source_gou_ambient_complete
import Theorems.hex_87.hex_78.Thm_Kyprianou_Ch08_StageB_source_gou_actual_H_martingale
import Theorems.hex_27.hex_b9.Thm_Kyprianou_Ch08_StageB_gou_H_transform_continuous_below_barrier
import Theorems.hex_25.hex_0b.Thm_Kyprianou_Ch08_StageB_aemeasurable_strict_upper_clock_of_right_continuous
import Theorems.hex_97.hex_35.Thm_Kyprianou_Ch08_StageB_gou_transform_completion_from_positive_discounts
import Theorems.hex_8e.hex_72.Thm_Kyprianou_Ch08_StageB_source_gou_log_jumps_give_local_psi_quotient
import Theorems.hex_8a.hex_92.Thm_Kyprianou_Ch08_StageB_HRightContinuousOnReachableStatesV1
import Theorems.hex_89.hex_40.Thm_Kyprianou_Ch08_StageB_upperExitPositiveHRatioV1

import Theorems.hex_09.hex_df.Thm_Kyprianou_Ch08_StageB_actualGOUPositiveDomainAtReachableStatesV1
import Theorems.hex_40.hex_f8.Thm_Kyprianou_Ch08_StageB_actualGOUExitStoppingTimeV1
import Theorems.hex_4c.hex_fd.Thm_Kyprianou_Ch08_StageB_actualGOUFiniteStrictExitContactV1

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false


theorem solution : sourceGOUConditionalTransformObligation := by
  have domainAtReachableStates := Kyprianou.Ch08.StageB.actualGOUPositiveDomainAtReachableStatesV1
  have strictExitStopping := Kyprianou.Ch08.StageB.actualGOUExitStoppingTimeV1
  have strictExitContact := Kyprianou.Ch08.StageB.actualGOUFiniteStrictExitContactV1
  intro Ω mΩ P hP M a y ha hy hLog hRegime
  let D := M.driver
  let r := M.meanReversion
  let ψ := tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure
  let Y := GOUPath M y
  let τ := GOUExit M y a
  have hr : 0 < r := M.positiveMeanReversion
  letI : P.IsComplete := source_gou_ambient_complete P M
  have hψ : IsLaplaceExponent (D.toData P) ψ := by
    intro β t hβ ht
    obtain ⟨hi,he⟩ := source_result81_law_positive_mgf Ω P D t β hβ
    refine ⟨hi,?_⟩
    change ψ β = Real.log (∫ w, Real.exp (β*D.X t w) ∂P)/(t:ℝ)
    rw [he,Real.log_exp]
    change ψ β = ((t:ℝ)*ψ β)/(t:ℝ)
    field_simp [show (t:ℝ) ≠ 0 by exact_mod_cast ht.ne']
  have hStop := strictExitStopping Ω P M y a
  have hτ := hStop.1
  have hGeom := strictExitContact Ω P M y a hy
  have hInit : ∀ᵐ w ∂P, Y 0 w = y := hGeom.mono (fun _ h => h.1)
  have hPath : ∀ᵐ w ∂P,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ w → Y t w ≤ a) ∧
      (∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → Y t w = a) := hGeom.mono (fun _ h => h.2)
  have hYRight : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s => Y s w) (Ici t) t := hStop.2
  have hYMeas (t : ℝ≥0) : Measurable (Y t) :=
    measurable_const.mul (measurable_const.add ((M.integralAdapted t).mono (M.filtration.le t) le_rfl))
  have hTime : AEMeasurable (fun w => (τ w : ℝ≥0∞)) P :=
    aemeasurable_strict_upper_clock_of_right_continuous P Y a hYMeas hYRight
  have hLoc := source_gou_log_jumps_give_local_psi_quotient Ω P M.driver ψ hψ hLog
  apply gou_transform_completion_from_positive_discounts M ψ y a hr hLoc hTime
  intro q hq
  let ν := q/r
  let H := Htransform ψ r ν
  have hD := domainAtReachableStates Ω P M a y ha hy hLog hRegime q hq
  have hI : HIsIntegrable ψ r ν a := hD.1.2.2.2.1
  have hI0 : HIsIntegrable ψ r ν y := hD.1.2.2.1
  have hHa : H a ≠ 0 := hD.1.2.2.2.2
  have hMart0 := source_gou_actual_H_martingale M ψ y ν hψ hLog hI0
  have hFreq : r*ν = q := by dsimp [ν]; field_simp [hr.ne']
  have hMart : Martingale (fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ))*H (Y t w)) M.filtration P := by
    change Martingale (fun (t : ℝ≥0) w => Real.exp (-(r*ν)*(t:ℝ))*H (Y t w)) M.filtration P at hMart0
    rwa [hFreq] at hMart0
  have hRC := HRightContinuousOnReachableStatesV1 P Y ψ r ν q hYRight hD.2
  have hH (z : ℝ) (hz : z ≤ a) : 0 ≤ H z ∧ H z ≤ H a := by
    refine ⟨?_,(gou_H_transform_continuous_below_barrier ψ r ν a hI).2.1 (mem_Iic.mpr hz) (mem_Iic.mpr le_rfl) hz⟩
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt hu) _)
  exact ⟨hD.1,upperExitPositiveHRatioV1 P M.filtration Y τ H q a y hq hHa
    hH hτ hMart hRC hInit hPath⟩
