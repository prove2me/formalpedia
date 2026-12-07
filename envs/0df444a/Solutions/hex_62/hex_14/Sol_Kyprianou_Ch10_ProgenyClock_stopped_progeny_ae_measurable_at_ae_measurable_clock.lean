-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.stopped_progeny_ae_measurable_at_ae_measurable_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:50:28.939476+00:00
-- url     : https://prove2.me/submissions/178f8bfc-7ab4-4943-957e-2a322cf1e952

import Theorems.hex_40.hex_47.Thm_Kyprianou_Ch10_ProgenyClock_joint_measurable_population_right_continuous_version
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)
theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hY : HasCadlagPaths Y)
    (x : Time) (σ : Ω → Mass) (hσ : AEMeasurable σ (Y.law x)) :
    AEMeasurable (fun w => stoppedProgenyV3 Y w (σ w)) (Y.law x) := by
  obtain ⟨H,hH,hEq⟩ := Kyprianou.Ch10.ProgenyClock.joint_measurable_population_right_continuous_version Y hY x
  let S := hσ.mk σ
  have hS : Measurable S := hσ.measurable_mk
  let F : ℝ × Ω → Mass := fun p => if ENNReal.ofReal p.1 < S p.2 then H p else 0
  have hF : Measurable F := Measurable.ite
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst) (hS.comp measurable_snd))
    hH measurable_const
  let M := (volume : Measure ℝ).restrict (Ici (0:ℝ))
  have hInt : Measurable (fun w => ∫⁻ s, F (s,w) ∂M) := hF.lintegral_prod_left'
  refine ⟨_,hInt,?_⟩
  filter_upwards [hEq,hσ.ae_eq_mk] with w hw hsw
  change σ w = S w at hsw
  rw [hsw]
  by_cases h : S w = ⊤
  · rw [stoppedProgenyV3,if_pos h,Progeny.total]
    apply lintegral_congr
    intro z
    simp [F, h, ENNReal.ofReal_lt_top,hw]
  · rw [stoppedProgenyV3,if_neg h]
    let B : Set ℝ := Iio (S w).toReal
    have hSet : B ∩ Ici (0 : ℝ) = Ico (0 : ℝ) (S w).toReal := by
      ext z
      exact and_comm
    rw [← hSet,← setLIntegral_indicator (measurableSet_Iio : MeasurableSet B)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))] with z hz
    have hx : ENNReal.ofReal z < S w ↔ z < (S w).toReal := by
      rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top h,ENNReal.toReal_ofReal hz]
    by_cases hz' : z < (S w).toReal <;> simp [F,hw,hx,hz',B]

