-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_part_exercise_9_1_iii_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:52:58.490387+00:00
-- url     : https://prove2.me/submissions/fa6cbbfe-c541-4518-be7c-663a1d33bff7

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_47.hex_77.Thm_Kyprianou_Ch09_McKean_sourceProcessNegation
import Theorems.hex_ae.hex_6b.Thm_Kyprianou_Ch09_McKean_smoothFitReflection
import Theorems.hex_63.hex_27.Thm_Kyprianou_Ch09_stageC_result_9_4_v2

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (q : ℝ) (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hDomain : Exercise91Domain P ν X q e) :
    let m := ∫ pair : Ω × E, Real.exp (-pathSupAt X (e pair.2) pair.1) ∂(P.prod ν)
    let z := -Real.log m
    let v := fun x : ℝ => optionValue P F X exercise91Gain q x (fun _ => 0)
    0 < m ∧ ContinuousAt v z ∧ (SmoothFitAt v z ↔ RegularAbove P X) := by
  intro m z v
  let Y := fun t w => -X t w
  obtain ⟨hY,hDY,hI,_,hVal,hReg⟩ := Kyprianou.Ch09.McKean.sourceProcessNegation P ν F X e q hX hDomain
  let mY := killedInfimumMoment P ν Y e
  let u := fun x : ℝ => optionValue P F Y (putGain 1) q x (fun _ => 0)
  have hM : mY = m := by
    unfold mY killedInfimumMoment m
    apply integral_congr_ae
    filter_upwards [] with p
    congr 1
    exact hI (e p.2) p.1
  have hZ : Real.log (1*mY) = -z := by simp [z,hM]
  have hV : v = fun x => u (-x) := funext hVal
  have h94 := Kyprianou.Ch09.stageC_result_9_4_v2 P ν F Y e q 1 hY hClock zero_lt_one hDY
  change 0 < mY ∧ _ ∧ ContinuousAt u (Real.log (1*mY)) ∧ _ ∧ _ ∧
    (SmoothFitAt u (Real.log (1*mY)) ↔ RegularBelow P Y) at h94
  rw [hZ] at h94
  rw [hV]
  exact ⟨hM ▸ h94.1, h94.2.2.1.comp continuousAt_neg,
    (Kyprianou.Ch09.McKean.smoothFitReflection u z).trans (h94.2.2.2.2.2.trans hReg.symm)⟩
