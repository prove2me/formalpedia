-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_2_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T23:23:05.034702+00:00
-- url     : https://prove2.me/submissions/0095f944-8770-43e0-a4bb-163172f0f383

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_4b.hex_90.Thm_Kyprianou_Ch09_McKean_mckeanStoppedHinge
import Theorems.hex_0e.hex_29.Thm_Kyprianou_Ch09_McKean_mckeanFiniteThresholdContact
import Theorems.hex_15.hex_9b.Thm_Kyprianou_Ch09_McKean_mckeanCandidateInfimumEnvelope
import Theorems.hex_66.hex_75.Thm_Kyprianou_Ch09_McKean_sourceStrictBelowAdmissible
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_ef.hex_74.Thm_Kyprianou_Ch09_McKean_stoppedBoundedPayoffIntegrable
import Theorems.hex_b7.hex_eb.Thm_Kyprianou_Ch09_McKean_stoppingEnvelopeAssembly
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- Assemble the logarithmic McKean solution from the actual killed
infimum, excessiveness and equality before the candidate threshold,
and its true stopped-position contact. -/
theorem solution {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q K : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e):
    let m := killedInfimumMoment P ν X e
    0 < m ∧ m ≤ 1 ∧
    ∀ x : ℝ,
      let z := Real.log (K*m)
      let τ := firstStrictBelow (fun t ξ => x + X t ξ) z
      AdmissibleStop F τ ∧
      optionValue P F X (putGain K) q x (fun _ => 0) = mckeanPutFormula P ν X e K x ∧
      optionValue P F X (putGain K) q x (fun _ => 0) =
        ∫ ω, stoppedGain X (putGain K) q x (fun _ => 0) τ ω ∂P := by
  obtain ⟨hI,hI0⟩ := Kyprianou.Ch09.McKean.mckeanActualKilledInfimum
    P ν F X e q K hX hClock hK hDomain
  have hAll := Kyprianou.Ch09.McKean.mckeanStoppedHinge P ν F X e q K hX hClock hK hDomain
  have hContact := Kyprianou.Ch09.McKean.mckeanFiniteThresholdContact
    P ν F X e q K hX hClock hK hDomain
  intro m
  let V := mckeanPutFormula P ν X e K
  have h := Kyprianou.Ch09.McKean.mckeanCandidateInfimumEnvelope
    (P.prod ν) (fun p : Ω × E => pathInfAt X (e p.2) p.1) hI hI0 K hK
  change 0 < m ∧ m ≤ 1 ∧ Continuous V ∧
    (∀ x : ℝ, putGain K x ≤ V x ∧ V x ≤ K) ∧
    (∀ x : ℝ, x ≤ Real.log (K*m) → V x = putGain K x) ∧ _ at h
  obtain ⟨hm,hM,hV,hMajor,hTouch,_⟩ := h
  have hq : 0 ≤ q := hDomain.2.elim (fun h => h.le) (fun h => h.1.symm ▸ le_rfl)
  have hG : Measurable (putGain K) :=
    ((measurable_const.sub Real.measurable_exp).max measurable_const)
  have hGB (x : ℝ) : 0 ≤ putGain K x ∧ putGain K x ≤ K :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (Real.exp_nonneg _)) hK.le⟩
  have hVB (x : ℝ) : 0 ≤ V x ∧ V x ≤ K :=
    ⟨(hGB x).1.trans (hMajor x).1, (hMajor x).2⟩
  refine ⟨hm,hM,fun x => ?_⟩
  intro z τ
  have hStop : AdmissibleStop F τ :=
    Kyprianou.Ch09.McKean.sourceStrictBelowAdmissible P F X hX x z
  have hInt (W : ℝ → ℝ) (hW : Measurable W) (hWB : ∀ y, 0 ≤ W y ∧ W y ≤ K)
      (σ : Ω → WithTop ℝ≥0) (hσ : AdmissibleStop F σ) :
      Integrable (stoppedGain X W q x (fun _ => 0) σ) P := by
    obtain ⟨hσm, hU, _, _⟩ :=
      Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw P F X hX σ hσ
    have hEval := measurable_snd.comp hU
    exact Kyprianou.Ch09.McKean.stoppedBoundedPayoffIntegrable P X W q x K hq hW hWB
      σ hσm hEval
  have hEq : stoppedGain X (putGain K) q x (fun _ => 0) τ =ᵐ[P]
      stoppedGain X V q x (fun _ => 0) τ := by
    filter_upwards [hContact x] with w hw
    unfold stoppedGain
    induction ht : τ w using WithTop.recTopCoe with
    | top => rfl
    | coe t =>
      change Real.exp (-q * (t : ℝ)) * putGain K (x + X t w) =
        Real.exp (-q * (t : ℝ)) * V (x + X t w)
      rw [hTouch (x + X t w) (hw t ht)]
  exact ⟨hStop, Kyprianou.Ch09.McKean.stoppingEnvelopeAssembly P F X (putGain K) V q x
    (fun y => (hMajor y).1) (hInt (putGain K) hG hGB)
    (hInt V hV.measurable hVB) (hAll x).1 τ hStop hEq
      ((hAll x).2 τ hStop (ae_of_all P fun _ => le_rfl))⟩
