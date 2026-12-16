-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_state_observation_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T01:10:53.213633+00:00
-- url     : https://prove2.me/submissions/f1ab6ee4-5f00-478e-a21f-5451e13f7fa7

import Definitions.hex_11.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerStateObservation
import Theorems.hex_af.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_measurable_machine_specifications

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

attribute [local instance] schedulerInteractionSpace

universe bundle_u1 bundle_u2 bundle_u3 bundle_u4 bundle_u5 bundle_u6 bundle_u7 bundle_u8

private theorem schedulerStateImported_measurable_rangeMap : (∀ {α : Type bundle_u3} {β : Type bundle_u4} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [MeasurableSpace (List β)] [BorelSpace (List β)]
    (len : α → ℕ) (v : α → ℕ → β) (hl : Measurable len)
    (hv : ∀ i, Measurable (fun x => v x i)),
    Measurable fun x => (List.range (len x)).map (v x)) :=
  measurable_machine_specifications.{0, 0, bundle_u3, bundle_u4, 0, 0, 0, 0}.2.1

private theorem schedulerStateImported_measurable_edgeMake : (Measurable (fun x : ℕ × ℕ × ℕ × ℝ => (⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ : Edge))) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.1

private theorem schedulerStateImported_measurable_onlineStep_family : (∀ {α : Type bundle_u7} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i))
    (s : α → InteractionState) (hs : MeasurableOnlineState s),
    MeasurableOnlineState (fun x => onlineStep P n m b T ε G dec (S x) (ω x) (s x))) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, bundle_u7, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

open private observeState from Definitions.hex_11.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerStateObservation

private theorem measurable_outputGraph {α : Type*} [MeasurableSpace α] (q : α → ArithmeticState) (hq : MeasurableRAM q) :
    Measurable (fun x => readOutput (q x)) :=
  schedulerStateImported_measurable_rangeMap (fun x => (q x).nm 0) _ (hq.nm 0) (fun j =>
    schedulerStateImported_measurable_edgeMake.comp ((hq.nm (3*j+1)).prodMk ((hq.nm (3*j+2)).prodMk
      ((hq.nm (3*j+3)).prodMk (hq.rm j)))))

private theorem step_frames (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let t := onlineStep P n m b T ε G dec S ω s
    t.outputs = if s.outputs.length < t.outputs.length then
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] else s.outputs := by
  dsimp only
  by_cases dead : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,dead]
  cases ins : P[s.machine.pc]? with
  | none => simp [onlineStep,dead,ins]
  | some op =>
    cases op <;> simp [onlineStep,dead,ins]
    split <;> (try split) <;> simp_all

private theorem observeState_measurable : Measurable observeState := comap_measurable _

private theorem measurableSchedulerState_iff {α : Type*} [MeasurableSpace α] (s : α → InteractionState) :
    Measurable s ↔ MeasurableOnlineState s ∧ ∀ i, Measurable (fun x => observedFrame (s x) i) := by
  constructor
  · intro h
    have o := observeState_measurable.comp h
    have q := measurable_fst.comp o
    have tail := measurable_snd.comp o
    have q1 := measurable_snd.comp q
    have q2 := measurable_snd.comp q1
    have q3 := measurable_snd.comp q2
    have q4 := measurable_snd.comp q3
    have q5 := measurable_snd.comp q4
    have t1 := measurable_snd.comp tail
    have t2 := measurable_snd.comp t1
    have t3 := measurable_snd.comp t2
    have t4 := measurable_snd.comp t3
    have t5 := measurable_snd.comp t4
    have t6 := measurable_snd.comp t5
    exact ⟨⟨⟨measurable_fst.comp q,measurable_fst.comp q1,
      measurable_pi_iff.mp (measurable_fst.comp q2),measurable_pi_iff.mp (measurable_fst.comp q3),
      measurable_pi_iff.mp (measurable_fst.comp q4),measurable_pi_iff.mp q5⟩,
      measurable_fst.comp tail,measurable_fst.comp t1,measurable_fst.comp t2,measurable_fst.comp t3,
      measurable_fst.comp t4,measurable_fst.comp t5⟩,measurable_pi_iff.mp t6⟩
  · rintro ⟨h,frames⟩
    have machine : Measurable (fun x => (observeState (s x)).1) :=
      h.machine.pc.prodMk (h.machine.halted.prodMk ((measurable_pi_iff.mpr h.machine.nr).prodMk
        ((measurable_pi_iff.mpr h.machine.rr).prodMk ((measurable_pi_iff.mpr h.machine.nm).prodMk
          (measurable_pi_iff.mpr h.machine.rm)))))
    have joined : Measurable (observeState ∘ s) :=
      machine.prodMk (h.graph.prodMk (h.message.prodMk (h.history.prodMk
        (h.yields.prodMk (h.work.prodMk (h.done.prodMk (measurable_pi_iff.mpr frames)))))))
    exact measurable_comap_iff.mpr joined

private theorem schedulerState_measurableFields : MeasurableOnlineState (id : InteractionState → InteractionState) :=
  ((measurableSchedulerState_iff id).mp measurable_id).1

private theorem measurableSchedulerStep_family {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (s : α → InteractionState) (hs : Measurable s) :
    Measurable (fun p => onlineStep P n m b T ε G dec (S p) (ω p) (s p)) := by
  classical
  let t (p : α) := onlineStep P n m b T ε G dec (S p) (ω p) (s p)
  obtain ⟨state,old⟩ := (measurableSchedulerState_iff s).mp hs
  have after : MeasurableOnlineState t :=
    schedulerStateImported_measurable_onlineStep_family P n m b T ε G dec S hS ω hω s state
  apply (measurableSchedulerState_iff t).mpr ⟨after,?_⟩
  intro i
  let appendAt (p : α) :=
    (s p).outputs.length < (t p).outputs.length ∧ (s p).outputs.length = i
  have test : MeasurableSet {p | appendAt p} :=
    (measurableSet_lt state.yields after.yields).inter (measurableSet_eq_fun state.yields measurable_const)
  let new (p : α) : FrameObservation :=
    ((s p).G,readOutput (s p).machine,(s p).work+1)
  have obs : Measurable new :=
    state.graph.prodMk ((measurable_outputGraph _ state.machine).prodMk (state.work.add_const 1))
  have shape (p : α) :
      observedFrame (t p) i = if appendAt p then new p else observedFrame (s p) i := by
    let checkpoint : Snapshot := ⟨(s p).G,readOutput (s p).machine,(s p).work+1⟩
    have out : (t p).outputs = if (s p).outputs.length < (t p).outputs.length then
        (s p).outputs ++ [checkpoint] else (s p).outputs :=
      step_frames P n m b T ε G dec (S p) (ω p) (s p)
    unfold observedFrame
    by_cases longer : (s p).outputs.length < (t p).outputs.length
    · rw [if_pos longer] at out
      conv_lhs => rw [out]
      by_cases oldSlot : i < (s p).outputs.length
      · simp [appendAt,longer,List.getElem?_append_left oldSlot,ne_of_gt oldSlot]
      by_cases same : (s p).outputs.length = i
      · have le : (s p).outputs.length ≤ i := same.le
        rw [List.getElem?_append_right le]
        have hit : i < (t p).outputs.length := same ▸ longer
        simp [appendAt,hit,same,new,checkpoint]
      · have afterEnd : (s p).outputs.length + 1 ≤ i := by omega
        have endAll : ((s p).outputs ++ [checkpoint]).length ≤ i := by simpa using afterEnd
        simp [appendAt,longer,same,List.getElem?_eq_none (by omega : (s p).outputs.length ≤ i),
          List.getElem?_eq_none endAll]
    · rw [if_neg longer] at out
      conv_lhs => rw [out]
      simp [appendAt,longer]
  convert obs.ite test (old i) using 1
  exact funext shape

private theorem measurableSchedulerStep (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S) :
    Measurable (fun p : InteractionState × ℝ => onlineStep P n m b T ε G dec S (fun _ => p.2) p.1) :=
  measurableSchedulerStep_family P n m b T ε G dec (fun _ : InteractionState × ℝ => S)
    (hS.comp measurable_snd) _ (fun _ => measurable_snd) Prod.fst measurable_fst

private theorem measurableSchedulerInteraction_family {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i)) (k : ℕ) :
    Measurable (fun p => interaction P n m b T ε G dec (S p) (ω p) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simpa only [interaction,Function.iterate_succ_apply'] using
      measurableSchedulerStep_family P n m b T ε G dec S hS ω hω _ ih

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
attribute [local instance] schedulerInteractionSpace

theorem solution :
  (∀ {α : Type*} [MeasurableSpace α] (q : α → ArithmeticState) (hq : MeasurableRAM q),
    Measurable (fun x => readOutput (q x))) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let t := onlineStep P n m b T ε G dec S ω s
    t.outputs = if s.outputs.length < t.outputs.length then
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] else s.outputs) ∧
  (∀ {α : Type*} [MeasurableSpace α] (s : α → InteractionState),
    Measurable s ↔ MeasurableOnlineState s ∧ ∀ i, Measurable (fun x => observedFrame (s x) i)) ∧
  (MeasurableOnlineState (id : InteractionState → InteractionState)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (s : α → InteractionState) (hs : Measurable s),
    Measurable (fun p => onlineStep P n m b T ε G dec (S p) (ω p) (s p))) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S),
    Measurable (fun p : InteractionState × ℝ => onlineStep P n m b T ε G dec S (fun _ => p.2) p.1)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i)) (k : ℕ),
    Measurable (fun p => interaction P n m b T ε G dec (S p) (ω p) k)) :=
  ⟨@measurable_outputGraph,
    @step_frames,
    @measurableSchedulerState_iff,
    @schedulerState_measurableFields,
    @measurableSchedulerStep_family,
    @measurableSchedulerStep,
    @measurableSchedulerInteraction_family⟩

#print axioms solution
