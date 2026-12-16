-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_draw_law_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T01:05:52.83087+00:00
-- url     : https://prove2.me/submissions/04320d6a-61cf-4ad9-93eb-4b52188f2ff9

import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw
import Theorems.hex_7a.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_activation_law_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal BigOperators

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1 bundle_u2 bundle_u3 bundle_u4

private theorem activationJointFailure_of_sections : (∀ {k : ℕ}
    (failure : Fin (k + 1) → Set (Fin (k + 1) → BucketTape))
    (hMeas : ∀ j, MeasurableSet (failure j)) (budget : Fin (k + 1) → ℝ≥0∞)
    (hSections : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure j} ≤
        budget j),
    activationTapeLaw (k + 1) (⋃ j, failure j) ≤ ∑ j, budget j) :=
  scheduler_activation_law_specifications.{0, 0, 0, 0}.2.2.1

private theorem splitHeadBucketTape_preserves : (MeasurePreserving (fun stream : BucketTape => (stream 0, shiftBucketTape stream))
      continuousTapeLaw (bucketUniform.prod continuousTapeLaw)) :=
  scheduler_activation_law_specifications.{0, 0, 0, 0}.2.2.2.1

private theorem popActivationTape_preserves : (∀ {k : ℕ} (j : Fin (k + 1)),
    MeasurePreserving (popActivationTape j) (activationTapeLaw (k + 1))
      (bucketUniform.prod (activationTapeLaw (k + 1)))) :=
  scheduler_activation_law_specifications.{0, 0, 0, 0}.2.2.2.2.1

private theorem adaptiveActivationDraw_preserves : (∀ {k : ℕ} {State : Type bundle_u1} [MeasurableSpace State]
    (historyLaw : Measure State) [SFinite historyLaw]
    (select : State → Fin (k + 1)) (hSelect : Measurable select),
    MeasurePreserving
      (fun p : State × (Fin (k + 1) → BucketTape) =>
        (p.1, popActivationTape (select p.1) p.2))
      (historyLaw.prod (activationTapeLaw (k + 1)))
      (historyLaw.prod (bucketUniform.prod (activationTapeLaw (k + 1))))) :=
  scheduler_activation_law_specifications.{bundle_u1, 0, 0, 0}.2.2.2.2.2.1

private theorem stateAdvance_preserves : (∀ {State : Type bundle_u2} [MeasurableSpace State]
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State),
    MeasurePreserving (Function.uncurry advance) (μ.prod bucketUniform)
      (nextStateLaw advance μ)) :=
  scheduler_activation_law_specifications.{0, bundle_u2, 0, 0}.2.2.2.2.2.2.1

private theorem drawLawImported_onlineStep_draws : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length]) :=
  tape_replay_specifications.2.2.2.1

private theorem drawLawImported_onlineStep_visibleTape : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω ν : ℕ → ℝ) (s : InteractionState),
    let f := onlineStep P n m b T ε G dec S
    s.history.2.2.length ≤ (f ω s).history.2.2.length ∧
      ((∀ i < (f ω s).history.2.2.length, ω i = ν i) → f ω s = f ν s)) :=
  tape_replay_specifications.2.2.1

private theorem continuousTapeLaw_ae_unit :
    ∀ᵐ ω ∂continuousTapeLaw, ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have marginal := measurePreserving_eval_infinitePi (fun _ : ℕ => bucketUniform) i
  exact marginal.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ico)

private theorem activationTapeLaw_ae_unit (k : ℕ) :
    ∀ᵐ tapes ∂activationTapeLaw k, ∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro slot
  have marginal : MeasurePreserving (fun tapes : Fin k → BucketTape => tapes slot)
      (activationTapeLaw k) continuousTapeLaw :=
    measurePreserving_eval (fun _ : Fin k => continuousTapeLaw) slot
  exact marginal.quasiMeasurePreserving.ae continuousTapeLaw_ae_unit

private theorem popActivationTape_update {k : ℕ} (j : Fin (k+1)) (tapes : Fin (k+1) → BucketTape) :
    popActivationTape j tapes = (tapes j 0,Function.update tapes j (shiftBucketTape (tapes j))) := by
  unfold popActivationTape
  change (tapes j 0,_) = (tapes j 0,_)
  congr 1
  apply (separateActivationTape j).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change shiftBucketTape (tapes j) = Function.update tapes j (shiftBucketTape (tapes j)) j
    simp
  · funext i
    change tapes (j.succAbove i) = Function.update tapes j (shiftBucketTape (tapes j)) (j.succAbove i)
    rw [Function.update_of_ne (j.succAbove_ne i)]

/-- During one activation all draws come from its own stream. The
routed machine agrees with the single-stream execution throughout it. -/
private theorem optionalScheduler_single_slot {State : Type*} {k : ℕ}
    (draw : Set State) (advance : State → ℝ → State) (select : State → Fin (k+1))
    (state : State) (tapes : Fin (k+1) → BucketTape) (j : Fin (k+1)) (ticks : ℕ) :
    let single := optionalSchedulerDraw draw advance
      (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    (∀ i < ticks, let s := ((single^[i]) (state,tapes j)).1
      s ∈ draw → select s = j) →
    (routed^[ticks]) (state,tapes) =
      (((single^[ticks]) (state,tapes j)).1,Function.update tapes j ((single^[ticks]) (state,tapes j)).2) := by
  classical
  let single := optionalSchedulerDraw draw advance
    (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  dsimp only
  induction ticks with
  | zero =>
    intro _
    change (state,tapes) = (state,Function.update tapes j (tapes j))
    simp
  | succ t ih =>
    intro inside
    let p := (single^[t]) (state,tapes j)
    have agree := ih (fun i hi => inside i (by omega))
    change (routed^[t]) (state,tapes) = (p.1,Function.update tapes j p.2) at agree
    change (routed^[t+1]) (state,tapes) = _
    change _ = (((single^[t+1]) (state,tapes j)).1,Function.update tapes j ((single^[t+1]) (state,tapes j)).2)
    rw [Function.iterate_succ_apply' routed,Function.iterate_succ_apply' single,agree]
    change routed (p.1,Function.update tapes j p.2) =
      ((single p).1,Function.update tapes j (single p).2)
    by_cases draws : p.1 ∈ draw
    · have here : select p.1 = j := inside t (by omega) draws
      simp [routed,single,optionalSchedulerDraw,draws,here,popActivationTape_update,Function.update_idem]
    · simp [routed,single,optionalSchedulerDraw,draws]


private theorem optionalSchedulerDraw_preserves {State Tape : Type*}
    [MeasurableSpace State] [MeasurableSpace Tape]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (ν : Measure Tape) [IsProbabilityMeasure ν]
    (pop : State → Tape → ℝ × Tape) (hPop : Measurable (Function.uncurry pop))
    (hSplit : ∀ ρ : Measure State, IsFiniteMeasure ρ →
      MeasurePreserving (fun p : State × Tape => (p.1,pop p.1 p.2))
        (ρ.prod ν) (ρ.prod (bucketUniform.prod ν))) :
    MeasurePreserving (optionalSchedulerDraw draw advance pop) (μ.prod ν)
      ((nextStateLaw advance (μ.restrict draw) +
        (μ.restrict drawᶜ).map (fun s => advance s 0)).prod ν) := by
  classical
  let yes := μ.restrict draw
  let no := μ.restrict drawᶜ
  let deterministic : State × Tape → State × Tape := fun p => (advance p.1 0,p.2)
  let sampled : State × Tape → State × Tape := fun p => (advance p.1 (pop p.1 p.2).1,(pop p.1 p.2).2)
  have fixed : Measurable (fun s => advance s 0) := hAdvance.comp (measurable_id.prodMk measurable_const)
  have det : Measurable deterministic := (fixed.comp measurable_fst).prodMk measurable_snd
  have rand : Measurable sampled :=
    (hAdvance.comp (measurable_fst.prodMk (measurable_fst.comp hPop))).prodMk (measurable_snd.comp hPop)
  have meas : Measurable (optionalSchedulerDraw draw advance pop) :=
    rand.ite (measurable_fst hDraw) det
  refine ⟨meas,?_⟩
  have split : μ.prod ν = yes.prod ν + no.prod ν := by
    rw [← Measure.add_prod,Measure.restrict_add_restrict_compl hDraw]
  have onYes : optionalSchedulerDraw draw advance pop =ᵐ[yes.prod ν] sampled := by
    have support : ∀ᵐ p : State × Tape ∂(yes.prod ν), p.1 ∈ draw :=
      (measurePreserving_fst (μ := yes) (ν := ν)).quasiMeasurePreserving.ae (ae_restrict_mem hDraw)
    filter_upwards [support] with p hp using if_pos hp
  have onNo : optionalSchedulerDraw draw advance pop =ᵐ[no.prod ν] deterministic := by
    have support : ∀ᵐ p : State × Tape ∂(no.prod ν), p.1 ∈ drawᶜ :=
      (measurePreserving_fst (μ := no) (ν := ν)).quasiMeasurePreserving.ae (ae_restrict_mem hDraw.compl)
    filter_upwards [support] with p hp using if_neg hp
  have splitYes := hSplit yes inferInstance
  have rel := (measurePreserving_prodAssoc yes bucketUniform ν).symm
    (MeasurableEquiv.prodAssoc : (State × ℝ) × Tape ≃ᵐ State × ℝ × Tape)
  have moved := (stateAdvance_preserves advance hAdvance yes).prod (MeasurePreserving.id ν)
  have calculation : (yes.prod ν).map sampled = (nextStateLaw advance yes).prod ν :=
    (moved.comp (rel.comp splitYes)).map_eq
  have deterministicLaw : (no.prod ν).map deterministic =
      (no.map (fun s => advance s 0)).prod ν := by
    change (no.prod ν).map (Prod.map (fun s => advance s 0) id) = _
    simpa using (Measure.map_prod_map no ν fixed measurable_id).symm
  letI : IsFiniteMeasure (nextStateLaw advance (μ.restrict draw)) := by
    unfold nextStateLaw
    infer_instance
  rw [split,Measure.map_add _ _ meas,Measure.map_congr onYes,Measure.map_congr onNo,calculation,
    Measure.add_prod,deterministicLaw]

private theorem optionalSchedulerDraw_iterate {State Tape : Type*}
    [MeasurableSpace State] [MeasurableSpace Tape]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (ν : Measure Tape) [IsProbabilityMeasure ν]
    (pop : State → Tape → ℝ × Tape) (hPop : Measurable (Function.uncurry pop))
    (hSplit : ∀ ρ : Measure State, IsFiniteMeasure ρ →
      MeasurePreserving (fun p : State × Tape => (p.1,pop p.1 p.2))
        (ρ.prod ν) (ρ.prod (bucketUniform.prod ν))) (ticks : ℕ) :
    let law (ρ : Measure State) := nextStateLaw advance (ρ.restrict draw) +
      (ρ.restrict drawᶜ).map (fun s => advance s 0)
    MeasurePreserving ((optionalSchedulerDraw draw advance pop)^[ticks])
      (μ.prod ν) ((law^[ticks] μ).prod ν) := by
  let law (ρ : Measure State) := nextStateLaw advance (ρ.restrict draw) +
    (ρ.restrict drawᶜ).map (fun s => advance s 0)
  change MeasurePreserving _ _ ((law^[ticks] μ).prod ν)
  induction ticks with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    have prodProb : IsProbabilityMeasure ((law^[k] μ).prod ν) := by
      rw [← ih.map_eq]
      exact Measure.isProbabilityMeasure_map ih.measurable.aemeasurable
    haveI stateProb : IsProbabilityMeasure (law^[k] μ) := by
      have eq := (measurePreserving_fst (μ := law^[k] μ) (ν := ν)).map_eq
      rw [← eq]
      exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    rw [Function.iterate_succ',Function.iterate_succ_apply']
    exact (optionalSchedulerDraw_preserves draw hDraw advance hAdvance
      (law^[k] μ) ν pop hPop hSplit).comp ih


/-- The single-tape schedule reads exactly the tape cells consumed by
the actual RAM, including across deterministic coordinator instructions. -/
private theorem schedulerSequential_from (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (start : InteractionState) (ticks : ℕ) :
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := (onlineStep P n m b T ε G dec S ω)^[ticks] start
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      (start,fun i => ω (start.history.2.2.length+i)) = (s,fun i => ω (s.history.2.2.length+i)) := by
  classical
  dsimp only
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let s := (onlineStep P n m b T ε G dec S ω)^[k] start
    let t := onlineStep P n m b T ε G dec S ω s
    rw [Function.iterate_succ_apply',ih]
    rw [show (onlineStep P n m b T ε G dec S ω)^[k+1] start = t by
      simp only [t,s,Function.iterate_succ_apply']]
    change optionalSchedulerDraw (schedulerDrawStates P)
      (fun u x => onlineStep P n m b T ε G dec S (fun _ => x) u)
      (fun _ (tape : BucketTape) => (tape 0,fun i => tape (i+1)))
      (s,fun i => ω (s.history.2.2.length+i)) = (t,fun i => ω (t.history.2.2.length+i))
    by_cases hd : s.done = true
    · simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hd]
    by_cases hl : s.machine.halted = true
    · simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hl]
    have d : s.done = false := Bool.eq_false_iff.mpr hd
    have live : s.machine.halted = false := Bool.eq_false_iff.mpr hl
    cases fetch : P[s.machine.pc]? with
    | none => simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hd,hl,fetch]
    | some op =>
      cases op <;> simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,
        hd,hl,d,live,fetch,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;>
        split <;> (try split) <;> simp

private theorem schedulerSequential_at (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (ticks : ℕ) :
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := interaction P n m b T ε G dec S ω ticks
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      ({G := G},ω) = (s,fun i => ω (s.history.2.2.length+i)) := by
  simpa [interaction] using schedulerSequential_from P n m b T ε G dec S ω {G := G} ticks


set_option synthInstance.maxHeartbeats 100000 in
private theorem optionalScheduler_same_event_law {k : ℕ} {State : Type*} [MeasurableSpace State]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Fin (k+1)) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (event : Set State) (hEvent : MeasurableSet event)
    (absorb : ∀ s ∈ event, ∀ x, advance s x ∈ event) :
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let single := optionalSchedulerDraw draw advance (fun _ tape => (tape 0,shiftBucketTape tape))
    (μ.prod (activationTapeLaw (k+1))) (⋃ t : ℕ, {p | (routed^[t] p).1 ∈ event}) =
      (μ.prod continuousTapeLaw) (⋃ t : ℕ, {p | (single^[t] p).1 ∈ event}) := by
  classical
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  let single := optionalSchedulerDraw draw advance (fun (_ : State) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  let law (ρ : Measure State) := nextStateLaw advance (ρ.restrict draw) +
    (ρ.restrict drawᶜ).map (fun s => advance s 0)
  have rSplit (ρ : Measure State) (hρ : IsFiniteMeasure ρ) :
      MeasurePreserving (fun p : State × (Fin (k+1) → BucketTape) => (p.1,popActivationTape (select p.1) p.2))
        (ρ.prod (activationTapeLaw (k+1))) (ρ.prod (bucketUniform.prod (activationTapeLaw (k+1)))) := by
    letI := hρ
    exact adaptiveActivationDraw_preserves ρ select hSelect
  have sSplit (ρ : Measure State) (_ : IsFiniteMeasure ρ) :=
    (MeasurePreserving.id ρ).prod splitHeadBucketTape_preserves
  have popR : Measurable (Function.uncurry (fun s => popActivationTape (select s))) := by
    have := (rSplit μ inferInstance).measurable
    exact measurable_snd.comp this
  have popS : Measurable (Function.uncurry (fun (_ : State) (tape : BucketTape) =>
      (tape 0,shiftBucketTape tape))) := measurable_snd.comp (sSplit μ inferInstance).measurable
  have mono {Tape : Type} (pop : State → Tape → ℝ × Tape) :
      Monotone (fun t : ℕ => {p | (((optionalSchedulerDraw draw advance pop)^[t]) p).1 ∈ event}) :=
    monotone_nat_of_le_succ fun t p h => by
      rw [Set.mem_setOf_eq,Function.iterate_succ_apply']
      unfold optionalSchedulerDraw
      split <;> exact absorb _ h _
  change (μ.prod (activationTapeLaw (k+1))) (⋃ t : ℕ, {p | (routed^[t] p).1 ∈ event}) =
    (μ.prod continuousTapeLaw) (⋃ t : ℕ, {p | (single^[t] p).1 ∈ event})
  have monoR : Monotone (fun t : ℕ => {p | (routed^[t] p).1 ∈ event}) :=
    mono (fun s => popActivationTape (select s))
  have monoS : Monotone (fun t : ℕ => {p | (single^[t] p).1 ∈ event}) :=
    mono (fun (_ : State) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  rw [monoR.measure_iUnion,monoS.measure_iUnion]
  congr with ticks
  have r := optionalSchedulerDraw_iterate draw hDraw advance hAdvance μ
    (activationTapeLaw (k+1)) _ popR rSplit ticks
  have s := optionalSchedulerDraw_iterate draw hDraw advance hAdvance μ
    continuousTapeLaw _ popS sSplit ticks
  let ρ := law^[ticks] μ
  change MeasurePreserving (routed^[ticks]) _ (ρ.prod _) at r
  change MeasurePreserving (single^[ticks]) _ (ρ.prod _) at s
  letI : IsProbabilityMeasure (activationTapeLaw (k+1)) := inferInstance
  have mr := (measurePreserving_fst (μ := ρ) (ν := activationTapeLaw (k+1))).comp r
  have ms := (measurePreserving_fst (μ := ρ) (ν := continuousTapeLaw)).comp s
  have hr := congrArg (fun ν : Measure State => ν event) mr.map_eq
  have hs := congrArg (fun ν : Measure State => ν event) ms.map_eq
  rw [Measure.map_apply mr.measurable hEvent] at hr
  rw [Measure.map_apply ms.measurable hEvent] at hs
  exact hr.trans hs.symm


/-- A polynomial number of activation slots can share one failure budget.
The individual bound is measured at the global capacity, even for a
piece with few edges. -/
private theorem scheduler_failure_of_global_sections {k m d : ℕ} {c : ℝ}
    (hSlots : k + 1 ≤ (max 2 m) ^ d)
    (failure : Fin (k + 1) → Set (Fin (k + 1) → BucketTape))
    (hMeas : ∀ j, MeasurableSet (failure j))
    (hSections : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape, rest) ∈ failure j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-(c + (d : ℝ))))) :
    activationTapeLaw (k + 1) (⋃ j, failure j) ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ) ^ (-c)) := by
  let M : ℝ := (max 2 m : ℕ)
  let p : ℝ := M ^ (-(c + (d : ℝ)))
  have hM : 0 < M := by dsimp [M]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hSlotsReal : ((k + 1 : ℕ) : ℝ) ≤ M ^ d := by
    dsimp [M]
    exact_mod_cast hSlots
  have hProduct : ((k + 1 : ℕ) : ℝ) * p ≤ M ^ (-c) := by
    calc
      _ ≤ M ^ d * p := mul_le_mul_of_nonneg_right hSlotsReal hp
      _ = M ^ (-c) := by
        dsimp [p]
        rw [← Real.rpow_natCast, ← Real.rpow_add hM]
        congr 1
        ring
  have h := activationJointFailure_of_sections failure hMeas (fun _ => ENNReal.ofReal p) hSections
  refine h.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ))]
  exact ENNReal.ofReal_le_ofReal hProduct

private theorem scheduler_success_of_separate_budgets {k m d : ℕ} (c : ℝ)
    (slots : k+1 ≤ (max 2 m)^d)
    (badDecomp good : Set (Fin (k+1) → BucketTape)) (badChild : Fin (k+1) → Set (Fin (k+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decomposer : activationTapeLaw (k+1) badDecomp ≤ ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (children : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (covers : goodᶜ ⊆ badDecomp ∪ ⋃ j, badChild j) :
    ENNReal.ofReal (1-((max 2 m : ℕ) : ℝ)^(-c)) ≤ activationTapeLaw (k+1) good := by
  let M : ℝ := (max 2 m : ℕ)
  have two : 2 ≤ M := by dsimp [M]; exact_mod_cast (le_max_left 2 m)
  have pos : 0 < M := by linarith
  have half : 2*M^(-(c+1)) ≤ M^(-c) := by
    calc
      _ ≤ M*M^(-(c+1)) := mul_le_mul_of_nonneg_right two (Real.rpow_nonneg pos.le _)
      _ = M^(-c) := by
        nth_rw 1 [← Real.rpow_one M]
        rw [← Real.rpow_add pos]; ring_nf
  have child := scheduler_failure_of_global_sections (c := c+1) slots badChild meas children
  have nonneg := Real.rpow_nonneg pos.le (-(c+1))
  have compl : activationTapeLaw (k+1) goodᶜ ≤ ENNReal.ofReal (M^(-c)) := by
    apply (measure_mono covers).trans
    apply (measure_union_le ..).trans
    apply (add_le_add decomposer child).trans
    change ENNReal.ofReal (M^(-(c+1))) + ENNReal.ofReal (M^(-(c+1))) ≤ _
    rw [← ENNReal.ofReal_add nonneg nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [half])
  change ENNReal.ofReal (1-M^(-c)) ≤ _
  rw [ENNReal.ofReal_sub _ (Real.rpow_nonneg pos.le _),ENNReal.ofReal_one]
  apply tsub_le_iff_right.mpr
  have union := measure_union_le (μ := activationTapeLaw (k+1)) good goodᶜ
  rw [Set.union_compl_self,measure_univ] at union
  exact union.trans (add_le_add le_rfl compl)

private theorem schedulerDrawCount_mono (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  rcases drawLawImported_onlineStep_draws P n m b T ε G dec S ω
    ((onlineStep P n m b T ε G dec S ω)^[k] s) with stays|grows
  · rw [stays]
  · rw [grows,List.length_append]
    omega

private theorem schedulerDrawCount_le_ticks (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ) :
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length ≤ s.history.2.2.length+ticks := by
  let step := onlineStep P n m b T ε G dec S ω
  change (step^[ticks] s).history.2.2.length ≤ _
  induction ticks with
  | zero => simp
  | succ ticks bound =>
    rw [Function.iterate_succ_apply']
    rcases drawLawImported_onlineStep_draws P n m b T ε G dec S ω (step^[ticks] s) with same | draw
    · rw [same]
      omega
    · rw [draw,List.length_append,List.length_singleton]
      omega

/-- A block whose endpoints record the same number of draws contains
only deterministic transitions. In particular its scratch work does
not select any tape at intermediate instruction addresses. -/
private theorem noDraw_of_equal_count (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length = s.history.2.2.length) :
    ∀ i < ticks, (onlineStep P n m b T ε G dec S ω)^[i] s ∉ schedulerDrawStates P := by
  let f := onlineStep P n m b T ε G dec S ω
  have mono := schedulerDrawCount_mono P n m b T ε G dec S ω s
  change (f^[ticks] s).history.2.2.length = s.history.2.2.length at same
  intro i hi draw
  let u := f^[i] s
  obtain ⟨running,live,r,fetch⟩ := draw
  change u.done = false at running
  change u.machine.halted = false at live
  change P[u.machine.pc]? = some (.uniform r) at fetch
  have increases : (f^[i+1] s).history.2.2.length = u.history.2.2.length+1 := by
    rw [Function.iterate_succ_apply']
    change (f u).history.2.2.length = _
    simp [f,onlineStep,running,live,fetch]
  have before : s.history.2.2.length ≤ u.history.2.2.length := mono (Nat.zero_le i)
  have after : (f^[i+1] s).history.2.2.length ≤ (f^[ticks] s).history.2.2.length := mono hi
  omega

private theorem schedulerSegmentTape_tail (outer child : ℕ → ℝ) (start index i : ℕ) :
    schedulerSegmentTape outer child start index (start+i) = child (index+i) := by
  simp [schedulerSegmentTape]

private theorem schedulerSegment_replay (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (outer child : ℕ → ℝ) (s : InteractionState) (index ticks : ℕ) :
    let start := s.history.2.2.length
    let tape := schedulerSegmentTape outer child start index
    let run := onlineStep P n m b T ε G dec S
    let finish := ((run tape)^[ticks] s).history.2.2.length
    (∀ i, start+i < finish → outer (start+i) = child (index+i)) →
      (run outer)^[ticks] s = (run tape)^[ticks] s := by
  let start := s.history.2.2.length
  let tape := schedulerSegmentTape outer child start index
  let run := onlineStep P n m b T ε G dec S
  change (∀ i, start+i < ((run tape)^[ticks] s).history.2.2.length → _) → _
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
    let v := (run tape)^[k] s
    have step := drawLawImported_onlineStep_visibleTape P n m b T ε G dec S tape outer v
    intro agree
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have cells (i : ℕ) (hi : start+i < (run tape v).history.2.2.length) :
        outer (start+i) = child (index+i) := agree i (by simpa [v,Function.iterate_succ_apply'] using hi)
    rw [ih (fun i hi => cells i (hi.trans_le step.1))]
    apply (step.2 ?_).symm
    intro j hj
    by_cases early : j < start
    · simp [tape,schedulerSegmentTape,early]
    · have splitAt : start+(j-start) = j := by omega
      simpa [tape,schedulerSegmentTape,early,splitAt] using
        (cells (j-start) (by rw [splitAt]; exact hj)).symm

private theorem schedulerRouted_from_single (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m b T ε G dec S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1) :
    let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := (onlineStep P n m b T ε G dec S ω)^[ticks] s
    (routed^[ticks]) (s,tapes) =
      (t,Function.update tapes (schedulerActiveSlot slots s) (fun i => ω (t.history.2.2.length+i))) := by
  let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
  let j := schedulerActiveSlot slots s
  let single := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun (_ : InteractionState) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  have perStep (i : ℕ) :
      (single^[i]) (s,tapes j) =
        ((onlineStep P n m b T ε G dec S ω)^[i] s,
          fun r => ω (((onlineStep P n m b T ε G dec S ω)^[i] s).history.2.2.length+r)) := by
    rw [stream]
    exact schedulerSequential_from P n m b T ε G dec S ω s i
  have fixed (i : ℕ) (hi : i < ticks) :
      let p := ((single^[i]) (s,tapes j)).1
      p ∈ schedulerDrawStates P → schedulerActiveSlot slots p = j := by
    rw [perStep i]
    dsimp only
    intro draws
    change _ = schedulerActiveSlot slots s
    simp [schedulerActiveSlot,only i hi draws]
  have main := optionalScheduler_single_slot (schedulerDrawStates P) advance (schedulerActiveSlot slots)
    s tapes j ticks fixed
  change _ = (((single^[ticks]) (s,tapes j)).1,Function.update tapes j ((single^[ticks]) (s,tapes j)).2) at main
  rw [perStep ticks] at main
  exact main


private theorem schedulerRun_tape_irrelevant (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (s : InteractionState) (ω τ : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2.length = s.history.2.2.length) :
    (onlineStep P n m 0 T ε G false S τ)^[ticks] s = (onlineStep P n m 0 T ε G false S ω)^[ticks] s := by
  let f := onlineStep P n m 0 T ε G false S ω
  let g := onlineStep P n m 0 T ε G false S τ
  have quiet := noDraw_of_equal_count P n m 0 T ε G false S ω s ticks same
  have step (u : InteractionState) (noDraw : u ∉ schedulerDrawStates P) : g u = f u := by
    by_cases stopped : u.done = true ∨ u.machine.halted = true
    · simp [f,g,onlineStep,stopped]
    · have d : u.done = false := by cases h : u.done <;> simp_all
      have l : u.machine.halted = false := by cases h : u.machine.halted <;> simp_all
      cases h : P[u.machine.pc]? with
      | none => simp [f,g,onlineStep,stopped,h]
      | some op =>
        cases op <;> try rfl
        all_goals try simp only [f,g,onlineStep,stopped,if_false,h]
        exact (noDraw ⟨d,l,_,h⟩).elim
  have replay : ∀ j ≤ ticks, g^[j] s = f^[j] s := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply' g,Function.iterate_succ_apply' f,ih (by omega)]
      exact step _ (quiet j hj)
  exact replay ticks le_rfl

/-- If a deterministic segment preserves the draw transcript, the routed
run follows the same machine path and preserves every unread tape. -/
private theorem schedulerRouted_preserve_tapes (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ticks : ℕ) (t : InteractionState)
    (run : ∀ ω, (onlineStep P n m 0 T ε G false S ω)^[ticks] s = t)
    (transcript : t.history.2.2 = s.history.2.2) :
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = (t,tapes) := by
  let j := schedulerActiveSlot slots s
  let ω := schedulerSegmentTape (fun _ => 0) (tapes j) s.history.2.2.length 0
  have stream : tapes j = fun i => ω (s.history.2.2.length+i) := by
    funext i
    simpa only [Nat.zero_add] using
      (schedulerSegmentTape_tail (fun _ => 0) (tapes j) s.history.2.2.length 0 i).symm
  have count : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2.length = s.history.2.2.length := by
    rw [run,transcript]
  have noDraw := noDraw_of_equal_count P n m 0 T ε G false S ω s ticks count
  have routed := schedulerRouted_from_single slots P n m 0 T ε G false S s tapes ω ticks stream
    (fun i before hit => (noDraw i before hit).elim)
  dsimp only at routed ⊢
  rw [run,transcript] at routed
  change _ = (t,Function.update tapes j (fun i => ω (s.history.2.2.length+i))) at routed
  rw [← stream,Function.update_eq_self] at routed
  exact routed

private theorem schedulerRouted_of_no_draw (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2) :
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes) :=
  schedulerRouted_preserve_tapes slots P n m T ε G S s tapes ticks _
    (fun τ => schedulerRun_tape_irrelevant P n m T ε G S s ω τ ticks (congrArg List.length same)) same

private theorem bernsteinRouted_preserves_other_slot
    {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (slot : Fin (slots+1))
    (unused : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,tapes)).1
      q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot) :
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)).2 slot = tapes slot := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  have unchanged : ∀ i ≤ ticks, (step^[i] (s,tapes)).2 slot = tapes slot := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      let q := step^[i] (s,tapes)
      have earlier : i < ticks := by omega
      have atSlot : (step q).2 slot = q.2 slot := by
        change (bernsteinRoutedStep slots P n m T ε G S q).2 slot = q.2 slot
        by_cases draws : q.1 ∈ schedulerDrawStates P
        · have other : schedulerActiveSlot slots q.1 ≠ slot := unused i earlier draws
          simp [bernsteinRoutedStep,optionalSchedulerDraw,popActivationTape_update,draws,Ne.symm other]
        · simp [bernsteinRoutedStep,optionalSchedulerDraw,draws]
      rw [Function.iterate_succ_apply']
      exact atSlot.trans (ih earlier.le)
  exact unchanged ticks le_rfl

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (k : ℕ),
    ∀ᵐ tapes ∂activationTapeLaw k, ∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) ∧
  (∀ {State : Type*} {k : ℕ}
    (draw : Set State) (advance : State → ℝ → State) (select : State → Fin (k+1))
    (state : State) (tapes : Fin (k+1) → BucketTape) (j : Fin (k+1)) (ticks : ℕ),
    let single := optionalSchedulerDraw draw advance
      (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    (∀ i < ticks, let s := ((single^[i]) (state,tapes j)).1
      s ∈ draw → select s = j) →
    (routed^[ticks]) (state,tapes) =
      (((single^[ticks]) (state,tapes j)).1,Function.update tapes j ((single^[ticks]) (state,tapes j)).2)) ∧
  (∀ {State Tape : Type*}
    [MeasurableSpace State] [MeasurableSpace Tape]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (ν : Measure Tape) [IsProbabilityMeasure ν]
    (pop : State → Tape → ℝ × Tape) (hPop : Measurable (Function.uncurry pop))
    (hSplit : ∀ ρ : Measure State, IsFiniteMeasure ρ →
      MeasurePreserving (fun p : State × Tape => (p.1,pop p.1 p.2))
        (ρ.prod ν) (ρ.prod (bucketUniform.prod ν))),
    MeasurePreserving (optionalSchedulerDraw draw advance pop) (μ.prod ν)
      ((nextStateLaw advance (μ.restrict draw) +
        (μ.restrict drawᶜ).map (fun s => advance s 0)).prod ν)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (start : InteractionState) (ticks : ℕ),
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := (onlineStep P n m b T ε G dec S ω)^[ticks] start
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      (start,fun i => ω (start.history.2.2.length+i)) = (s,fun i => ω (s.history.2.2.length+i))) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (ticks : ℕ),
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := interaction P n m b T ε G dec S ω ticks
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      ({G := G},ω) = (s,fun i => ω (s.history.2.2.length+i))) ∧
  (∀ {k : ℕ} {State : Type*} [MeasurableSpace State]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Fin (k+1)) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (μ : Measure State) [IsProbabilityMeasure μ] (event : Set State) (hEvent : MeasurableSet event)
    (absorb : ∀ s ∈ event, ∀ x, advance s x ∈ event),
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let single := optionalSchedulerDraw draw advance (fun _ tape => (tape 0,shiftBucketTape tape))
    (μ.prod (activationTapeLaw (k+1))) (⋃ t : ℕ, {p | (routed^[t] p).1 ∈ event}) =
      (μ.prod continuousTapeLaw) (⋃ t : ℕ, {p | (single^[t] p).1 ∈ event})) ∧
  (∀ {k m d : ℕ} (c : ℝ)
    (slots : k+1 ≤ (max 2 m)^d)
    (badDecomp good : Set (Fin (k+1) → BucketTape)) (badChild : Fin (k+1) → Set (Fin (k+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decomposer : activationTapeLaw (k+1) badDecomp ≤ ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (children : ∀ j, ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (covers : goodᶜ ⊆ badDecomp ∪ ⋃ j, badChild j),
    ENNReal.ofReal (1-((max 2 m : ℕ) : ℝ)^(-c)) ≤ activationTapeLaw (k+1) good) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length ≤ s.history.2.2.length+ticks) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length = s.history.2.2.length),
    ∀ i < ticks, (onlineStep P n m b T ε G dec S ω)^[i] s ∉ schedulerDrawStates P) ∧
  (∀ (outer child : ℕ → ℝ) (start index i : ℕ),
    schedulerSegmentTape outer child start index (start+i) = child (index+i)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (outer child : ℕ → ℝ) (s : InteractionState) (index ticks : ℕ),
    let start := s.history.2.2.length
    let tape := schedulerSegmentTape outer child start index
    let run := onlineStep P n m b T ε G dec S
    let finish := ((run tape)^[ticks] s).history.2.2.length
    (∀ i, start+i < finish → outer (start+i) = child (index+i)) →
      (run outer)^[ticks] s = (run tape)^[ticks] s) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m b T ε G dec S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1),
    let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := (onlineStep P n m b T ε G dec S ω)^[ticks] s
    (routed^[ticks]) (s,tapes) =
      (t,Function.update tapes (schedulerActiveSlot slots s) (fun i => ω (t.history.2.2.length+i)))) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (s : InteractionState) (ω τ : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2.length = s.history.2.2.length),
    (onlineStep P n m 0 T ε G false S τ)^[ticks] s = (onlineStep P n m 0 T ε G false S ω)^[ticks] s) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ticks : ℕ) (t : InteractionState)
    (run : ∀ ω, (onlineStep P n m 0 T ε G false S ω)^[ticks] s = t)
    (transcript : t.history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = (t,tapes)) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (slot : Fin (slots+1))
    (unused : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,tapes)).1
      q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot),
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)).2 slot = tapes slot) :=
  ⟨@activationTapeLaw_ae_unit,
    @optionalScheduler_single_slot,
    @optionalSchedulerDraw_preserves,
    @schedulerSequential_from,
    @schedulerSequential_at,
    @optionalScheduler_same_event_law,
    @scheduler_success_of_separate_budgets,
    @schedulerDrawCount_mono,
    @schedulerDrawCount_le_ticks,
    @noDraw_of_equal_count,
    @schedulerSegmentTape_tail,
    @schedulerSegment_replay,
    @schedulerRouted_from_single,
    @schedulerRun_tape_irrelevant,
    @schedulerRouted_preserve_tapes,
    @schedulerRouted_of_no_draw,
    @bernsteinRouted_preserves_other_slot⟩

#print axioms solution
