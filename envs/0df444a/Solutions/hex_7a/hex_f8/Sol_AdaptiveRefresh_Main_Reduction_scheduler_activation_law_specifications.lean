-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_activation_law_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T00:38:53.045721+00:00
-- url     : https://prove2.me/submissions/869ca779-0b3b-4028-97c0-61e5120ba860

import Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace AdaptiveRefresh.Main.Reduction

private theorem separateActivationTape_preserves {k : ℕ} (j : Fin (k + 1)) :
    MeasurePreserving (separateActivationTape j) (activationTapeLaw (k + 1))
      (continuousTapeLaw.prod (activationTapeLaw k)) := by
  exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => continuousTapeLaw) j

/-- Freeze the other streams and apply the single-instance failure bound
to the induced strategy. Integrating those section bounds recovers the
failure bound for this slot in the whole execution. -/
private theorem activationFailure_of_sections {k : ℕ} (j : Fin (k + 1))
    (failure : Set (Fin (k + 1) → BucketTape)) (hMeas : MeasurableSet failure)
    (budget : ℝ≥0∞)
    (hSections : ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure} ≤
        budget) :
    activationTapeLaw (k + 1) failure ≤ budget := by
  let e := separateActivationTape j
  have hp := (separateActivationTape_preserves j).symm e
  rw [← hp.map_eq, Measure.map_apply hp.measurable hMeas,
    Measure.prod_apply_symm (hp.measurable hMeas)]
  have hbound : ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw ((fun tape => (tape, rest)) ⁻¹' (e.symm ⁻¹' failure)) ≤ budget := hSections
  exact (lintegral_mono_ae hbound).trans (by simp)

/-- The joint failure bound does not assume independence of the failure
events. Independence of the streams only enters through the section proof. -/
private theorem activationJointFailure_of_sections {k : ℕ}
    (failure : Fin (k + 1) → Set (Fin (k + 1) → BucketTape))
    (hMeas : ∀ j, MeasurableSet (failure j)) (budget : Fin (k + 1) → ℝ≥0∞)
    (hSections : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure j} ≤
        budget j) :
    activationTapeLaw (k + 1) (⋃ j, failure j) ≤ ∑ j, budget j := by
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  exact activationFailure_of_sections j (failure j) (hMeas j) (budget j) (hSections j)

private theorem bucketTapeLaw_eq : continuousTapeLaw =
    Measure.infinitePi (fun _ : ℕ => bucketUniform) := rfl

private theorem splitHeadBucketTape_preserves :
    MeasurePreserving (fun stream : BucketTape => (stream 0, shiftBucketTape stream))
      continuousTapeLaw (bucketUniform.prod continuousTapeLaw) := by
  classical
  have hEval (i : ℕ) : Measurable (fun stream : BucketTape => stream i) := measurable_pi_apply i
  have hShift : Measurable shiftBucketTape := measurable_pi_iff.mpr fun i => hEval (i + 1)
  have hI : ProbabilityTheory.iIndepFun (fun i (stream : BucketTape) => stream i) continuousTapeLaw := by
    rw [bucketTapeLaw_eq]
    exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℝ) => x)
      (fun _ => measurable_id)
  let succEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => by omega⟩
  have hIndep : ProbabilityTheory.IndepFun (fun stream : BucketTape => stream 0)
      shiftBucketTape continuousTapeLaw := by
    apply ProbabilityTheory.IndepFun.indepFun_process (hEval 0) (fun i => hEval (i + 1))
    intro I
    let J := I.map succEmbedding
    have hDisj : Disjoint ({0} : Finset ℕ) J := by
      refine Finset.disjoint_left.mpr ?_
      intro k hk hJ
      have : k = 0 := Finset.mem_singleton.mp hk
      subst k
      obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hJ
      change u + 1 = 0 at hu
      omega
    have hBoth := hI.indepFun_finset {0} J hDisj hEval
    let pick (f : ↥({0} : Finset ℕ) → ℝ) := f ⟨0, by simp⟩
    let tail (f : ↥J → ℝ) (i : ↥I) := f ⟨succEmbedding i, Finset.mem_map.mpr ⟨i, i.property, rfl⟩⟩
    have hPick : Measurable pick := measurable_pi_apply _
    have hTail : Measurable tail := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    exact hBoth.comp hPick hTail
  refine ⟨(hEval 0).prodMk hShift, ?_⟩
  rw [hIndep.map_prod_eq_prod_map_map (hEval 0).aemeasurable hShift.aemeasurable]
  have hm₀ : continuousTapeLaw.map (fun stream : BucketTape => stream 0) = bucketUniform := by
    rw [bucketTapeLaw_eq, Measure.infinitePi_map_eval]
  have hm₁ : continuousTapeLaw.map shiftBucketTape = continuousTapeLaw := by
    rw [bucketTapeLaw_eq]
    exact Measure.map_infinitePi_infinitePi_of_inj (fun i j (h : i + 1 = j + 1) => by omega)
  rw [hm₀, hm₁]

private theorem popActivationTape_preserves {k : ℕ} (j : Fin (k + 1)) :
    MeasurePreserving (popActivationTape j) (activationTapeLaw (k + 1))
      (bucketUniform.prod (activationTapeLaw (k + 1))) := by
  let e := separateActivationTape j
  have step₁ := separateActivationTape_preserves j
  have step₂ := splitHeadBucketTape_preserves.prod (MeasurePreserving.id (activationTapeLaw k))
  have step₃ := measurePreserving_prodAssoc bucketUniform continuousTapeLaw (activationTapeLaw k)
  have step₄ := (MeasurePreserving.id bucketUniform).prod (step₁.symm e)
  exact step₄.comp (step₃.comp (step₂.comp step₁))

/-- The next draw has the same product law for every past-dependent
selection. The remaining tapes are independent of both the past and the
new draw. The selector has access to the past state and no unread tape. -/
private theorem adaptiveActivationDraw_preserves {k : ℕ} {State : Type*} [MeasurableSpace State]
    (historyLaw : Measure State) [SFinite historyLaw]
    (select : State → Fin (k + 1)) (hSelect : Measurable select) :
    MeasurePreserving
      (fun p : State × (Fin (k + 1) → BucketTape) =>
        (p.1, popActivationTape (select p.1) p.2))
      (historyLaw.prod (activationTapeLaw (k + 1)))
      (historyLaw.prod (bucketUniform.prod (activationTapeLaw (k + 1)))) := by
  let f (p : Fin (k + 1) × (Fin (k + 1) → BucketTape)) :=
    popActivationTape p.1 p.2
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro j
    exact (popActivationTape_preserves j).measurable
  have hMeas : Measurable (Function.uncurry fun s => popActivationTape (select s)) :=
    hf.comp ((hSelect.comp measurable_fst).prodMk measurable_snd)
  exact (MeasurePreserving.id historyLaw).skew_product hMeas
    (ae_of_all _ fun s => (popActivationTape_preserves (select s)).map_eq)

private theorem stateAdvance_preserves {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) :
    MeasurePreserving (Function.uncurry advance) (μ.prod bucketUniform)
      (nextStateLaw advance μ) :=
  ⟨hAdvance, rfl⟩

private theorem mapStep_withResidual {State Tape : Type*} [MeasurableSpace State]
    [MeasurableSpace Tape] (μ : Measure State) [IsProbabilityMeasure μ]
    (ν : Measure Tape) [IsProbabilityMeasure ν]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (split : State × Tape → State × ℝ × Tape)
    (hSplit : MeasurePreserving split (μ.prod ν) (μ.prod (bucketUniform.prod ν))) :
    MeasurePreserving (fun p : State × Tape =>
        let q := split p
        (advance q.1 q.2.1, q.2.2))
      (μ.prod ν) ((nextStateLaw advance μ).prod ν) := by
  have hAssoc := (measurePreserving_prodAssoc μ bucketUniform ν).symm
    (MeasurableEquiv.prodAssoc : (State × ℝ) × Tape ≃ᵐ State × ℝ × Tape)
  have hAdvanceStep := (stateAdvance_preserves advance hAdvance μ).prod (MeasurePreserving.id ν)
  exact hAdvanceStep.comp (hAssoc.comp hSplit)

private theorem bucketScheduleStep_preserves {k : ℕ} {State : Type*} [MeasurableSpace State]
    (select : State → Fin (k + 1)) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] :
    MeasurePreserving (bucketScheduleStep select advance) (μ.prod (activationTapeLaw (k + 1)))
      ((nextStateLaw advance μ).prod (activationTapeLaw (k + 1))) := by
  exact mapStep_withResidual μ (activationTapeLaw (k + 1)) advance hAdvance _
    (adaptiveActivationDraw_preserves μ select hSelect)

private theorem sequentialScheduleStep_preserves {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] :
    MeasurePreserving (sequentialScheduleStep advance) (μ.prod continuousTapeLaw)
      ((nextStateLaw advance μ).prod continuousTapeLaw) := by
  exact mapStep_withResidual μ continuousTapeLaw advance hAdvance _
    ((MeasurePreserving.id μ).prod splitHeadBucketTape_preserves)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {k : ℕ} (j : Fin (k + 1)),
    MeasurePreserving (separateActivationTape j) (activationTapeLaw (k + 1))
      (continuousTapeLaw.prod (activationTapeLaw k))) ∧
  (∀ {k : ℕ} (j : Fin (k + 1))
    (failure : Set (Fin (k + 1) → BucketTape)) (hMeas : MeasurableSet failure)
    (budget : ℝ≥0∞)
    (hSections : ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure} ≤
        budget),
    activationTapeLaw (k + 1) failure ≤ budget) ∧
  (∀ {k : ℕ}
    (failure : Fin (k + 1) → Set (Fin (k + 1) → BucketTape))
    (hMeas : ∀ j, MeasurableSet (failure j)) (budget : Fin (k + 1) → ℝ≥0∞)
    (hSections : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure j} ≤
        budget j),
    activationTapeLaw (k + 1) (⋃ j, failure j) ≤ ∑ j, budget j) ∧
  (MeasurePreserving (fun stream : BucketTape => (stream 0, shiftBucketTape stream))
      continuousTapeLaw (bucketUniform.prod continuousTapeLaw)) ∧
  (∀ {k : ℕ} (j : Fin (k + 1)),
    MeasurePreserving (popActivationTape j) (activationTapeLaw (k + 1))
      (bucketUniform.prod (activationTapeLaw (k + 1)))) ∧
  (∀ {k : ℕ} {State : Type*} [MeasurableSpace State]
    (historyLaw : Measure State) [SFinite historyLaw]
    (select : State → Fin (k + 1)) (hSelect : Measurable select),
    MeasurePreserving
      (fun p : State × (Fin (k + 1) → BucketTape) =>
        (p.1, popActivationTape (select p.1) p.2))
      (historyLaw.prod (activationTapeLaw (k + 1)))
      (historyLaw.prod (bucketUniform.prod (activationTapeLaw (k + 1))))) ∧
  (∀ {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State),
    MeasurePreserving (Function.uncurry advance) (μ.prod bucketUniform)
      (nextStateLaw advance μ)) ∧
  (∀ {k : ℕ} {State : Type*} [MeasurableSpace State]
    (select : State → Fin (k + 1)) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ],
    MeasurePreserving (bucketScheduleStep select advance) (μ.prod (activationTapeLaw (k + 1)))
      ((nextStateLaw advance μ).prod (activationTapeLaw (k + 1)))) ∧
  (∀ {State : Type*} [MeasurableSpace State]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ],
    MeasurePreserving (sequentialScheduleStep advance) (μ.prod continuousTapeLaw)
      ((nextStateLaw advance μ).prod continuousTapeLaw)) :=
  ⟨@separateActivationTape_preserves,
    @activationFailure_of_sections,
    @activationJointFailure_of_sections,
    @splitHeadBucketTape_preserves,
    @popActivationTape_preserves,
    @adaptiveActivationDraw_preserves,
    @stateAdvance_preserves,
    @bucketScheduleStep_preserves,
    @sequentialScheduleStep_preserves⟩

#print axioms solution
