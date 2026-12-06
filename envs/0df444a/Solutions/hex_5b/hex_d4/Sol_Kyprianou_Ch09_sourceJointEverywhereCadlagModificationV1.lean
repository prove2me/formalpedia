-- Prove2me | solution 1 for Kyprianou.Ch09.sourceJointEverywhereCadlagModificationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:23:14.040526+00:00
-- url     : https://prove2.me/submissions/ffccef0b-8f40-483b-b5a1-8e1d6a51aa03

import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Topology
set_option autoImplicit false

/-- A common-event modification with joint measurability, all-path càdlàg
regularity and exact starting value, on the original probability space. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : LevyFoundations.IsLevyProcess X P) :
    ∃ U : ℝ≥0 → Ω → ℝ, LevyFoundations.IsLevyProcess U P ∧
      (∀ᵐ w ∂P, ∀ t, U t w = X t w) ∧
      (∀ w, ProbabilityTheory.IsCadlag (fun t => U t w)) ∧
      Measurable (fun z : ℝ≥0 × Ω => U z.1 z.2) := by
  classical
  have hL := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge P X hX
  obtain ⟨Y,hMeas,hEq,hCad⟩ := Kyprianou.Ch04.ito43_levy_joint_version P X hL
  let U : ℝ≥0 → Ω → ℝ := fun t w => if Y 0 w = 0 then Y t w else 0
  have h0 : U 0 = fun _ => 0 := by
    funext w
    by_cases h : Y 0 w = 0 <;> simp [U,h]
  have hY0 : Measurable (Y 0) :=
    hMeas.comp (measurable_const.prodMk measurable_id)
  have hUmeas : Measurable (fun z : ℝ≥0 × Ω => U z.1 z.2) :=
    Measurable.ite (measurableSet_eq_fun (hY0.comp measurable_snd) measurable_const)
      hMeas measurable_const
  have hUEq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, U t w = X t w := by
    filter_upwards [hEq] with w hw
    intro t
    have h : Y 0 w = 0 := (hw 0).trans (congrFun hX.start_zero w)
    simp [U,h,hw t]
  have hUcad (w : Ω) : ProbabilityTheory.IsCadlag (fun t => U t w) := by
    by_cases h : Y 0 w = 0
    · simpa only [U,if_pos h] using hCad w
    · simp only [U,if_neg h]
      intro t
      exact ⟨continuousWithinAt_const,0,tendsto_const_nhds⟩
  have hinc (s t : ℝ≥0) :
      LevyFoundations.increment X s t =ᵐ[P] LevyFoundations.increment U s t := by
    filter_upwards [hUEq] with w hw
    simp [LevyFoundations.increment,hw s,hw t]
  refine ⟨U,⟨h0,?_,?_,Filter.Eventually.of_forall hUcad⟩,hUEq,hUcad,hUmeas⟩
  · intro n t ht
    exact (hX.indep_increments n t ht).congr (fun i => hinc (t i.castSucc) (t i.succ))
  · intro s h
    have hs := hX.stationary_increments s h
    exact ((IdentDistrib.of_ae_eq hs.aemeasurable_fst (hinc s (s+h))).symm.trans hs).trans
      (IdentDistrib.of_ae_eq hs.aemeasurable_snd (hinc 0 h))
