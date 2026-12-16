-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_dense_timeline_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T07:48:39.270741+00:00
-- url     : https://prove2.me/submissions/a5f55cf7-eb24-4ced-96ee-5baf99b5790f

import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline
import Theorems.hex_6e.hex_64.Thm_AdaptiveRefresh_Main_Reduction_expander_checkpoint_accuracy_specifications
import Theorems.hex_de.hex_5d.Thm_AdaptiveRefresh_Main_Reduction_scheduler_terminal_event_specifications
import Theorems.hex_a5.hex_ce.Thm_AdaptiveRefresh_Main_Reduction_scheduler_parameter_specifications
import Theorems.hex_c7.hex_19.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_reduction_specifications
import Theorems.hex_b5.hex_ff.Thm_AdaptiveRefresh_Main_Reduction_expander_contraction_specifications

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

private theorem sparsifier_of_additive_decomposition_checkpoint : (∀ {C φ ε A : ℝ} {n m : ℕ} {G : Graph}
    (batches : List PieceBatch) (childOutput : PieceBatch → Graph)
    (hG : ValidGraph n G) (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hDecomp : ValidDecomposition C φ n m G (batches.map PieceBatch.checkpoint))
    (hChild : ∀ b ∈ batches,
      ReweightedSubgraph b.checkpoint.parent.length b.checkpoint.live (childOutput b) ∧
      opNorm (laplacian b.checkpoint.parent.length (childOutput b) -
        laplacian b.checkpoint.parent.length b.checkpoint.live) ≤
        (ε * φ ^ 5 / (2 * C ^ 2)) * initialMaxDegree b.checkpoint.parent.length b.checkpoint.birth ∧
      ((childOutput b).length : ℝ) ≤ A * b.checkpoint.parent.length),
    let H := batches.flatMap fun b => contractPiece b.checkpoint (childOutput b)
    ReweightedSubgraph n G H ∧ SpectralApprox n ε G H ∧
      (H.length : ℝ) ≤ A * (C * n * logCapacity m ^ 3)) :=
  expander_checkpoint_accuracy_specifications.2.2.2.2

private theorem scheduler_success_of_local_failures : (∀ {slots d : ℕ} (P : OnlineProgram) (B : ResourceBounds)
    (n m T : ℕ) (ε c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (bounded : slots+1 ≤ (max 2 m)^d)
    (badDecomp : Set (Fin (slots+1) → BucketTape))
    (badChild : Fin (slots+1) → Set (Fin (slots+1) → BucketTape))
    (meas : ∀ j, MeasurableSet (badChild j))
    (decompBound : activationTapeLaw (slots+1) badDecomp ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (childBound : ∀ j, ∀ᵐ rest ∂activationTapeLaw slots,
      continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(d : ℝ)))))
    (correct :
      let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun s => popActivationTape (schedulerActiveSlot slots s))
      ∀ tapes, tapes ∉ badDecomp → (∀ j, tapes ∉ badChild j) →
        ∃ k, ((routed^[k]) ({G := G},tapes)).1 ∈ schedulerTerminalEvent B n m ε),
    successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulOnInputs P B n m 0 T ε G false S UnweightedInput ω}) :=
  scheduler_terminal_event_specifications.{0}.2.2.2.2.2.2.2.2.2.2.2

private theorem scheduler_choose_decomposer : (∀ (h58 : bernsteinTheorem58) (h : ℕ) (c : ℝ) (hc : 0 < c),
    ∃ (decomposer : OnlineProgram) (C K : ℕ), 1 ≤ C ∧ 1 ≤ K ∧
      ∀ (n m T : ℕ) (G : Graph) (S : Strategy),
        ValidGraph n G → G.length ≤ m → UnweightedInput G →
        T ≤ (n+m+2)^h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulDecomposition decomposer C (schedulerConductance K m) n m T G S ω}) :=
  scheduler_parameter_specifications.2.2.2.2.2.2.2.2.2.1

private theorem fullyDynamicUnweighted_of_dense : (DenseUnweightedScheduler → FullyDynamicUnweighted) :=
  scheduler_dense_reduction_specifications.1

private theorem sparsifierSpec_of_perm : (∀ {n : ℕ} {ε : ℝ} {G packed ideal : Graph}
    (hG : ValidGraph n G) (hPerm : packed.Perm ideal)
    (hSub : ReweightedSubgraph n G ideal) (hSpec : SpectralApprox n ε G ideal),
    ReweightedSubgraph n G packed ∧ SpectralApprox n ε G packed ∧ packed.length = ideal.length) :=
  expander_contraction_specifications.1

private theorem DenseFrameAssembly.correct {C φ ε A : ℝ} {n m : ℕ} {frame : Snapshot}
    (assembly : DenseFrameAssembly C φ ε A n m frame)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A) :
    ReweightedSubgraph n frame.G frame.H ∧ SpectralApprox n ε frame.G frame.H ∧
      (frame.H.length : ℝ) ≤ A * (C * n * logCapacity m ^ 3) := by
  obtain ⟨hSub, hRel, hSize⟩ := sparsifier_of_additive_decomposition_checkpoint
    assembly.batches assembly.childOutput assembly.validGraph hC hφ hε hA
    assembly.decomposition assembly.childGuarantees
  obtain ⟨hPackedSub, hPackedRel, hLength⟩ :=
    sparsifierSpec_of_perm assembly.validGraph assembly.packed hSub hRel
  exact ⟨hPackedSub, hPackedRel, by simpa only [hLength] using hSize⟩

private theorem denseTimeline_of_checkpointSteps {State : Type*} (step : State → State) (observe : State → InteractionState)
    (entry : State) (B : ResourceBounds) (C φ ε A : ℝ) (n m T : ℕ)
    (finished : InteractionState → Prop) (invariant : Snapshot → State → Prop)
    (initial : ∃ ticks first, let s := step^[ticks] entry
      (observe s).outputs = [first] ∧ invariant first s ∧ Nonempty (DenseFrameAssembly C φ ε A n m first) ∧
      (first.work : ℝ) ≤ initBudget B n m ε ∧
      (0 : ℝ) ≤ updateBudget B m 0 ε)
    (advance : ∀ first s, invariant first s → ¬finished (observe s) →
      (∃ ticks, let t := step^[ticks] s
        finished (observe t) ∧ (observe t).outputs = (observe s).outputs) ∨
      ((observe s).outputs.length < T+1 ∧
        ∃ ticks frame,
          let t := step^[ticks] s
          (observe t).outputs = (observe s).outputs ++ [frame] ∧ invariant first t ∧
          Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
          (frame.work : ℝ) - first.work ≤ updateBudget B m (observe s).outputs.length ε)) :
    ∃ k, let s := observe (step^[k] entry)
      finished s ∧ ∃ first rest, s.outputs = first::rest ∧ (first.work : ℝ) ≤ initBudget B n m ε ∧
      ∀ j frame, s.outputs[j]? = some frame → Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
        (frame.work : ℝ) - first.work ≤ updateBudget B m j ε := by
  classical
  obtain ⟨ticks,first,atFirst,ready,cert,cost,zero⟩ := initial
  let Good (s : State) := ∀ j o, (observe s).outputs[j]? = some o →
    Nonempty (DenseFrameAssembly C φ ε A n m o) ∧ (o.work : ℝ) - first.work ≤ updateBudget B m j ε
  have finish (fuel : ℕ) (s : State) (hFuel : T+1 ≤ (observe s).outputs.length+fuel)
      (hReady : invariant first s) (hGood : Good s) :
      ∃ k, let t := step^[k] s
        finished (observe t) ∧ (observe s).outputs <+: (observe t).outputs ∧ Good t := by
    have quiet (x : State) (good : Good x) (ticks : ℕ) (done : finished (observe (step^[ticks] x)))
        (same : (observe (step^[ticks] x)).outputs = (observe x).outputs) :
        ∃ k, let t := step^[k] x
          finished (observe t) ∧ (observe x).outputs <+: (observe t).outputs ∧ Good t := by
      refine ⟨ticks,done,?_,?_⟩
      · rw [same]
      · intro j o hit
        rw [same] at hit
        exact good j o hit
    induction fuel generalizing s with
    | zero =>
      by_cases terminal : finished (observe s)
      · exact ⟨0,terminal,List.prefix_rfl,hGood⟩
      · rcases advance first s hReady terminal with ⟨ticks,done,same⟩ | ⟨count,_⟩
        · exact quiet s hGood ticks done same
        · omega
    | succ fuel ih =>
      by_cases terminal : finished (observe s)
      · exact ⟨0,terminal,List.prefix_rfl,hGood⟩
      rcases advance first s hReady terminal with ⟨ticks,done,same⟩ | ⟨_,dt,frame,out,kept,assembled,work⟩
      · exact quiet s hGood ticks done same
      let t := step^[dt] s
      change (observe t).outputs = (observe s).outputs ++ [frame] at out
      have count : T+1 ≤ (observe t).outputs.length+fuel := by
        rw [out]; simp only [List.length_append,List.length_singleton]; omega
      have newGood : Good t := by
        intro j o atRow
        rw [out] at atRow
        by_cases old : j < (observe s).outputs.length
        · rw [List.getElem?_append_left old] at atRow
          exact hGood j o atRow
        · rw [List.getElem?_append_right (by omega)] at atRow
          have index : j-(observe s).outputs.length = 0 := by
            have bound := (List.getElem?_eq_some_iff.mp atRow).1
            simp only [List.length_singleton] at bound
            omega
          have jpos : j = (observe s).outputs.length := by omega
          have eq : frame = o := by simpa [index] using atRow
          exact ⟨eq ▸ assembled, by simpa [jpos,← eq] using work⟩
      obtain ⟨k,done,previous,all⟩ := ih t count kept newGood
      refine ⟨k+dt,?_⟩
      rw [Function.iterate_add_apply]
      have adds : (observe s).outputs <+: (observe t).outputs := ⟨[frame],out.symm⟩
      exact ⟨done,adds.trans previous,all⟩
  let start := step^[ticks] entry
  change (observe start).outputs = [first] at atFirst
  have base : Good start := by
    intro j o get
    rw [atFirst] at get
    have j0 : j = 0 := by have b := (List.getElem?_eq_some_iff.mp get).1; simpa using b
    subst j
    have eq : first = o := by simpa using get
    subst o
    exact ⟨cert,by simpa using zero⟩
  obtain ⟨k,terminal,pre,all⟩ := finish T start (by simp [atFirst]) ready base
  rcases pre with ⟨rest,out⟩
  refine ⟨k+ticks,?_⟩
  have run : step^[k+ticks] entry = step^[k] start := Function.iterate_add_apply step k ticks entry
  dsimp only
  rw [run]
  exact ⟨terminal,first,rest,by simpa [atFirst] using out.symm,cost,all⟩

private theorem schedulerTerminalEvent_of_assemblies (B : ResourceBounds) (n m : ℕ) (ε C φ A : ℝ)
    (s : InteractionState) (first : Snapshot) (rest : List Snapshot)
    (terminal : s.done = true ∨ s.machine.halted = true ∧ ¬UnweightedInput s.G)
    (outputs : s.outputs = first :: rest) (startup : (first.work : ℝ) ≤ initBudget B n m ε)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hSize : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (frames : ∀ i o, s.outputs[i]? = some o →
      Nonempty (DenseFrameAssembly C φ ε A n m o) ∧
        (o.work : ℝ)-first.work ≤ updateBudget B m i ε) :
    s ∈ schedulerTerminalEvent B n m ε := by
  have measured : observedFrame s 0 = (first.G,first.H,first.work) := by simp [observedFrame,outputs]
  refine ⟨terminal,by simp [outputs],by simpa only [measured] using startup,?_⟩
  intro i hi
  let snapshot := s.outputs[i]
  have found : s.outputs[i]? = some snapshot := List.getElem?_eq_getElem hi
  have observed : observedFrame s i = (snapshot.G,snapshot.H,snapshot.work) := by
    simp [observedFrame,found]
  obtain ⟨⟨certificate⟩,charged⟩ := frames i snapshot found
  obtain ⟨supported,accuracy,small⟩ := certificate.correct hC hφ hε hA
  rw [observed,measured]
  exact ⟨certificate.validGraph,accuracy,supported,small.trans hSize,charged⟩

private theorem BernsteinFramePath.reaches_terminal {slots : ℕ} {P : OnlineProgram} {B : ResourceBounds}
    {C φ ε A : ℝ} {n m T : ℕ} {G : Graph} {S : Strategy} {tapes : Fin (slots+1) → BucketTape}
    (path : BernsteinFramePath slots P B C φ ε A n m T G S tapes)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε) :
    ∃ ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)).1 ∈
      schedulerTerminalEvent B n m ε := by
  obtain ⟨ticks,done,first,rest,outputs,startup,frames⟩ := denseTimeline_of_checkpointSteps
    (bernsteinRoutedStep slots P n m T ε G S) Prod.fst (({G := G} : InteractionState),tapes) B C φ ε A n m T
    bernsteinFinished path.ready path.initial path.advance
  exact ⟨ticks,schedulerTerminalEvent_of_assemblies B n m ε C φ A _ first rest done outputs startup hC hφ hε hA size frames⟩

private theorem bernsteinLemma59_of_scheduled_driver_for
    (scheduled : ℕ → ℕ → ℕ → ℕ → OnlineProgram → OnlineProgram)
    (compile : ∀ C K samplingK d P, ∃ dense, unweightedSchedulerProgram dense = scheduled C K samplingK d P)
    (driver : BernsteinScheduledDriver scheduled) : bernsteinLemma59 := by
  intro h58 _
  apply fullyDynamicUnweighted_of_dense
  intro h c hc
  obtain ⟨P,C,K,hC,hK,decomp⟩ := scheduler_choose_decomposer h58 h (c+1) (by linarith)
  obtain ⟨samplingK,d,B,bounds,runs⟩ := driver h c hc P C K hC hK decomp
  obtain ⟨dense,entry⟩ := compile C K samplingK d P
  refine ⟨dense,B,bounds,?_⟩
  intro n m T ε G S hn denseInput epos esmall valid capacity weight unit horizon measurable
  obtain ⟨run⟩ := runs n m T ε G S hn denseInput epos esmall valid capacity weight unit horizon measurable
  rw [entry]
  exact scheduler_success_of_local_failures _ _ _ _ _ _ _ _ _ measurable
    run.activationBound run.badDecomposition run.badChild run.measurableChild
    run.decompositionBound run.childSections run.checkpointPath

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {C φ ε A : ℝ} {n m : ℕ} {frame : Snapshot}
    (assembly : DenseFrameAssembly C φ ε A n m frame)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A),
    ReweightedSubgraph n frame.G frame.H ∧ SpectralApprox n ε frame.G frame.H ∧
      (frame.H.length : ℝ) ≤ A * (C * n * logCapacity m ^ 3)) ∧
  (∀ {State : Type*} (step : State → State) (observe : State → InteractionState)
    (entry : State) (B : ResourceBounds) (C φ ε A : ℝ) (n m T : ℕ)
    (finished : InteractionState → Prop) (invariant : Snapshot → State → Prop)
    (initial : ∃ ticks first, let s := step^[ticks] entry
      (observe s).outputs = [first] ∧ invariant first s ∧ Nonempty (DenseFrameAssembly C φ ε A n m first) ∧
      (first.work : ℝ) ≤ initBudget B n m ε ∧
      (0 : ℝ) ≤ updateBudget B m 0 ε)
    (advance : ∀ first s, invariant first s → ¬finished (observe s) →
      (∃ ticks, let t := step^[ticks] s
        finished (observe t) ∧ (observe t).outputs = (observe s).outputs) ∨
      ((observe s).outputs.length < T+1 ∧
        ∃ ticks frame,
          let t := step^[ticks] s
          (observe t).outputs = (observe s).outputs ++ [frame] ∧ invariant first t ∧
          Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
          (frame.work : ℝ) - first.work ≤ updateBudget B m (observe s).outputs.length ε)),
    ∃ k, let s := observe (step^[k] entry)
      finished s ∧ ∃ first rest, s.outputs = first::rest ∧ (first.work : ℝ) ≤ initBudget B n m ε ∧
      ∀ j frame, s.outputs[j]? = some frame → Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
        (frame.work : ℝ) - first.work ≤ updateBudget B m j ε) ∧
  (∀ (B : ResourceBounds) (n m : ℕ) (ε C φ A : ℝ)
    (s : InteractionState) (first : Snapshot) (rest : List Snapshot)
    (terminal : s.done = true ∨ s.machine.halted = true ∧ ¬UnweightedInput s.G)
    (outputs : s.outputs = first :: rest) (startup : (first.work : ℝ) ≤ initBudget B n m ε)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hSize : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (frames : ∀ i o, s.outputs[i]? = some o →
      Nonempty (DenseFrameAssembly C φ ε A n m o) ∧
        (o.work : ℝ)-first.work ≤ updateBudget B m i ε),
    s ∈ schedulerTerminalEvent B n m ε) ∧
  (∀ {slots : ℕ} {P : OnlineProgram} {B : ResourceBounds}
    {C φ ε A : ℝ} {n m T : ℕ} {G : Graph} {S : Strategy} {tapes : Fin (slots+1) → BucketTape}
    (path : BernsteinFramePath slots P B C φ ε A n m T G S tapes)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε),
    ∃ ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)).1 ∈
      schedulerTerminalEvent B n m ε) ∧
  (∀ (scheduled : ℕ → ℕ → ℕ → ℕ → OnlineProgram → OnlineProgram)
    (compile : ∀ C K samplingK d P, ∃ dense, unweightedSchedulerProgram dense = scheduled C K samplingK d P)
    (driver : BernsteinScheduledDriver scheduled),
    bernsteinLemma59) :=
  ⟨@DenseFrameAssembly.correct,
    @denseTimeline_of_checkpointSteps,
    @schedulerTerminalEvent_of_assemblies,
    @BernsteinFramePath.reaches_terminal,
    @bernsteinLemma59_of_scheduled_driver_for⟩

#print axioms solution
