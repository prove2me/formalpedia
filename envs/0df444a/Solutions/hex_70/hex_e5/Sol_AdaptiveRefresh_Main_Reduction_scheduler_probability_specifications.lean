-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_probability_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T16:18:32.553607+00:00
-- url     : https://prove2.me/submissions/ded61d1b-6ccd-412e-9610-86cee2154955

import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds
import Theorems.hex_c6.hex_4f.Thm_AdaptiveRefresh_Main_tape_outer_measure_preimage
import Theorems.hex_7e.hex_d1.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_execution
import Theorems.hex_9b.hex_27.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_sampled_execution_coupling
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_be.hex_a0.Thm_AdaptiveRefresh_Main_Reduction_scheduler_state_observation_specifications
import Theorems.hex_af.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_measurable_machine_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Definitions.hex_11.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerStateObservation
import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
import Theorems.hex_7a.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_activation_law_specifications
import Theorems.hex_de.hex_5d.Thm_AdaptiveRefresh_Main_Reduction_scheduler_terminal_event_specifications
import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline
import Theorems.hex_8c.hex_b6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_timeline_specifications

set_option linter.unusedVariables false

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem schedulerRouted_of_no_draw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem quietControl_onlineStep_draws : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length]) :=
  tape_replay_specifications.2.2.2.1

private theorem bernsteinGuardedBlock_transfer : (∀ (pre code post : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : (ℕ → ℝ)) (s : InteractionState) (ticks : ℕ),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let installed := onlineStep (pre++code++post) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    endpoint.done = false → endpoint.machine.halted = false →
      (∀ i ≤ ticks, installed^[i] s = guarded^[i] s) ∧
      ∀ i < ticks, let q := installed^[i] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.1

private theorem bernstein_no_draw_prefix : (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {ticks : ℕ}
    (closed : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem BernsteinQuiet.append
    {P : OnlineProgram} {slots n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {a b : ℕ} {forbidden : List ℕ}
    (first : BernsteinQuiet P slots n m T ε G S start a forbidden)
    (second : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[a] start) b forbidden) :
    BernsteinQuiet P slots n m T ε G S start (a+b) forbidden := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  have splitRun (i : ℕ) (after : a ≤ i) :
      step^[i] start = step^[i-a] (step^[a] start) := by
    conv_lhs => rw [show i = i-a+a by omega, Function.iterate_add_apply]
  constructor
  · intro i bound
    change (step^[i] start).2 = start.2 ∧ (step^[i] start).1.history.2.2 = start.1.history.2.2
    by_cases early : i ≤ a
    · exact first.noread i early
    rw [splitRun i (by omega)]
    have mid := first.noread a le_rfl
    have last := second.noread (i-a) (by omega)
    exact ⟨last.1.trans mid.1,last.2.trans mid.2⟩
  · intro i bound
    change (step^[i] start).1.machine.pc ∉ forbidden
    by_cases early : i < a
    · exact first.avoid i early
    rw [splitRun i (by omega)]
    exact second.avoid (i-a) (by omega)

private theorem bernsteinGuardedBlock_quiet
    (pre code post : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (ticks : ℕ) (forbidden : List ℕ)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨ pre.length+code.length ≤ pc) :
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    let P := pre++code++post
    endpoint.done = false → endpoint.machine.halted = false → endpoint.history.2.2 = s.history.2.2 →
      BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread) := by
  dsimp only
  intro running live same
  obtain ⟨positions, inside⟩ := bernsteinGuardedBlock_transfer pre code post n m T ε G S ω s ticks running live
  let P := pre++code++post
  let run := onlineStep P n m 0 T ε G false S ω
  let step := bernsteinRoutedStep slots P n m T ε G S
  have installed : (run^[ticks] s).history.2.2 = s.history.2.2 := by
    rw [show run^[ticks] s = _ from positions ticks le_rfl]
    exact same
  have routed (i : ℕ) (bound : i ≤ ticks) : step^[i] (s,unread) = (run^[i] s,unread) :=
    schedulerRouted_of_no_draw slots P n m T ε G S s unread ω i
      (bernstein_no_draw_prefix P n m T ε G S ω s installed i bound)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i bound
    change (step^[i] (s,unread)).2 = unread ∧ _ 
    rw [routed i bound]
    exact ⟨rfl, bernstein_no_draw_prefix P n m T ε G S ω s installed i bound⟩
  · intro i bound
    dsimp only
    intro bad
    obtain ⟨lower,upper⟩ := inside i bound
    change (step^[i] (s,unread)).1.machine.pc ∈ forbidden at bad
    rw [routed i bound.le] at bad
    rcases excluded _ bad with lo | hi
    · exact (not_lt_of_ge lower) lo
    · exact (not_lt_of_ge hi) upper
  · exact (routed ticks le_rfl).trans (congrArg (fun v => (v,unread)) (positions ticks le_rfl))

private theorem bernsteinRouted_closed_prefix
    (P : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (closed : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.history.2.2 = s.history.2.2) :
    ∀ i ≤ ticks,
      (bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread) =
      ((onlineStep P n m 0 T ε G false S ω)^[i] s,unread) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let readCount (q : BernsteinRoutedState slots) := q.1.history.2.2.length
  have monotoneStep (q : BernsteinRoutedState slots) : readCount q ≤ readCount (step q) := by
    change q.1.history.2.2.length ≤ (step q).1.history.2.2.length
    unfold step bernsteinRoutedStep optionalSchedulerDraw
    split <;> rename_i decision
    · let next := popActivationTape (schedulerActiveSlot slots q.1) q.2
      change q.1.history.2.2.length ≤ (onlineStep P n m 0 T ε G false S (fun _ => next.1) q.1).history.2.2.length
      rcases quietControl_onlineStep_draws P n m 0 T ε G false S (fun _ => next.1) q.1 with same | drew
      · rw [same]
      · rw [drew,List.length_append]; omega
    · rcases quietControl_onlineStep_draws P n m 0 T ε G false S (fun _ => 0) q.1 with same | drew
      · exact (congrArg List.length same).ge
      · simp only [drew,List.length_append]; omega
  have monotoneRun : Monotone (fun i : ℕ => readCount (step^[i] (s,unread))) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact monotoneStep _
  have atCount (i : ℕ) (hi : i ≤ ticks) : readCount (step^[i] (s,unread)) = s.history.2.2.length := by
    apply Nat.le_antisymm
    · exact (monotoneRun hi).trans (congrArg List.length closed).le
    · exact monotoneRun (Nat.zero_le i)
  have noDraw (i : ℕ) (hi : i < ticks) : (step^[i] (s,unread)).1 ∉ schedulerDrawStates P := by
    let q := step^[i] (s,unread)
    intro draw
    have fixed : readCount (step q) = readCount q := by
      change readCount (step (step^[i] (s,unread))) = readCount (step^[i] (s,unread))
      have after := atCount (i+1) (by omega)
      rw [Function.iterate_succ_apply' step] at after
      exact after.trans (atCount i hi.le).symm
    change q.1 ∈ schedulerDrawStates P at draw
    obtain ⟨running,live,reg,fetch⟩ := draw
    change q.1.done = false at running
    change q.1.machine.halted = false at live
    change P[q.1.machine.pc]? = some (.uniform reg) at fetch
    have used : q.1 ∈ schedulerDrawStates P := ⟨running,live,reg,fetch⟩
    have read : readCount (step q) = readCount q+1 := by
      simp [readCount,step,bernsteinRoutedStep,optionalSchedulerDraw,used,onlineStep,running,live,fetch]
    omega
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have same := ih (by omega)
    have idle := noDraw i (by omega)
    change (step^[i+1] (s,unread)) = _
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change (step^[i] (s,unread)) = _ at same
    rw [same] at idle ⊢
    let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
    change q ∉ schedulerDrawStates P at idle
    change step (q,unread) = (onlineStep P n m 0 T ε G false S ω q,unread)
    by_cases halted : q.done = true ∨ q.machine.halted = true
    · simp [step,bernsteinRoutedStep,optionalSchedulerDraw,idle,onlineStep,halted]
    · have running := Bool.eq_false_of_not_eq_true (not_or.mp halted).1
      have live := Bool.eq_false_of_not_eq_true (not_or.mp halted).2
      cases fetch : P[q.machine.pc]? with
      | none => simp [step,bernsteinRoutedStep,optionalSchedulerDraw,idle,onlineStep,running,live,fetch]
      | some op =>
        cases op <;> try simp [step,bernsteinRoutedStep,optionalSchedulerDraw,idle,onlineStep,running,live,fetch]
        exact (idle ⟨running,live,_,fetch⟩).elim

private theorem BernsteinQuiet.no_draw
    {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) :
    ∀ i < ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 ∉ schedulerDrawStates P := by
  intro i before draw
  let step := bernsteinRoutedStep slots P n m T ε G S
  let q := step^[i] start
  change q.1 ∈ schedulerDrawStates P at draw
  obtain ⟨openRun,live,reg,fetch⟩ := draw
  have reads : (step q).1.history.2.2.length = q.1.history.2.2.length+1 := by
    have selected : q.1 ∈ schedulerDrawStates P := ⟨openRun,live,reg,fetch⟩
    simp [step, bernsteinRoutedStep, optionalSchedulerDraw, selected, onlineStep, openRun, live, fetch]
  have hq := (quiet.noread i before.le).2
  have ht := (quiet.noread (i+1) (by omega)).2
  change (step^[i+1] start).1.history.2.2 = start.1.history.2.2 at ht
  rw [Function.iterate_succ_apply'] at ht
  change (step q).1.history.2.2 = _ at ht
  change q.1.history.2.2 = _ at hq
  rw [hq, ht] at reads
  omega

private theorem bernstein59_onlineStep_no_draw_tape
    {P : OnlineProgram} {n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {s : InteractionState} (none : s ∉ schedulerDrawStates P) (a b : BucketTape) :
    onlineStep P n m 0 T ε G false S a s = onlineStep P n m 0 T ε G false S b s := by
  classical
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, stopped]
  have running : s.done = false := Bool.eq_false_of_not_eq_true (not_or.mp stopped).1
  have live : s.machine.halted = false := Bool.eq_false_of_not_eq_true (not_or.mp stopped).2
  cases fetch : P[s.machine.pc]? with
  | none => simp [onlineStep, stopped, fetch]
  | some op =>
    cases op <;> try simp [onlineStep, stopped, fetch]
    exact (none ⟨running,live,_,fetch⟩).elim

private theorem BernsteinQuiet.raw_matches
    {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape) :
    ∀ i ≤ ticks, (bernsteinRoutedStep slots P n m T ε G S)^[i] start =
      ((onlineStep P n m 0 T ε G false S ω)^[i] start.1,start.2) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let raw := onlineStep P n m 0 T ε G false S ω
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro before
    have none := quiet.no_draw i (by omega)
    change (step^[i] start).1 ∉ schedulerDrawStates P at none
    have same := ih (by omega)
    change step^[i] start = (raw^[i] start.1,start.2) at same
    rw [same] at none
    change step^[i+1] start = (raw^[i+1] start.1,start.2)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', same]
    simp only [step,bernsteinRoutedStep,optionalSchedulerDraw,none,if_false]
    exact congrArg (fun q : InteractionState => (q,start.2))
      (bernstein59_onlineStep_no_draw_tape none _ _)

private theorem BernsteinQuiet.raw_history
    {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape) :
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] start.1).history.2.2 = start.1.history.2.2 := by
  have same := (quiet.noread ticks le_rfl).2
  rw [quiet.raw_matches ω ticks le_rfl] at same
  exact same

private theorem BernsteinCheckpointTime.extend
    {P : OnlineProgram} {slots n m T atTime ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s next : BernsteinRoutedState slots}
    (prior : BernsteinCheckpointTime P slots n m T ε G S full atTime s)
    (steps : (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s = next) :
    BernsteinCheckpointTime P slots n m T ε G S full (ticks+atTime) next := by
  refine ⟨?_⟩
  rw [Function.iterate_add_apply, prior.reached, steps]

private theorem BernsteinCheckpointTime.publish
    {P : OnlineProgram} {slots n m T atTime : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s : BernsteinRoutedState slots}
    (exit : BernsteinCheckpointTime P slots n m T ε G S full atTime s) (leave : ℕ) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let before := step^[leave] s
    BernsteinCheckpointTime P slots n m T ε G S full (leave+atTime+1) (step before) := by
  dsimp only
  let step := bernsteinRoutedStep slots P n m T ε G S
  constructor
  change step^[leave+atTime+1] (({G := G} : InteractionState),full) = step (step^[leave] s)
  rw [Function.iterate_succ_apply', Function.iterate_add_apply, exit.reached]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_quiet_control_specifications :
  (∀ {P : OnlineProgram} {slots n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {a b : ℕ} {forbidden : List ℕ}
    (first : BernsteinQuiet P slots n m T ε G S start a forbidden)
    (second : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[a] start) b forbidden),
    BernsteinQuiet P slots n m T ε G S start (a+b) forbidden) ∧
  (∀ (pre code post : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (ticks : ℕ) (forbidden : List ℕ)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨ pre.length+code.length ≤ pc),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    let P := pre++code++post
    endpoint.done = false → endpoint.machine.halted = false → endpoint.history.2.2 = s.history.2.2 →
      BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread)) ∧
  (∀ (P : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (closed : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.history.2.2 = s.history.2.2),
    ∀ i ≤ ticks,
      (bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread) =
      ((onlineStep P n m 0 T ε G false S ω)^[i] s,unread)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden),
    ∀ i < ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 ∉ schedulerDrawStates P) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ∀ i ≤ ticks, (bernsteinRoutedStep slots P n m T ε G S)^[i] start =
      ((onlineStep P n m 0 T ε G false S ω)^[i] start.1,start.2)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] start.1).history.2.2 = start.1.history.2.2) ∧
  (∀ {P : OnlineProgram} {slots n m T atTime ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s next : BernsteinRoutedState slots}
    (prior : BernsteinCheckpointTime P slots n m T ε G S full atTime s)
    (steps : (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s = next),
    BernsteinCheckpointTime P slots n m T ε G S full (ticks+atTime) next) ∧
  (∀ {P : OnlineProgram} {slots n m T atTime : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s : BernsteinRoutedState slots}
    (exit : BernsteinCheckpointTime P slots n m T ε G S full atTime s) (leave : ℕ),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let before := step^[leave] s
    BernsteinCheckpointTime P slots n m T ε G S full (leave+atTime+1) (step before)) :=
  ⟨@BernsteinQuiet.append,
    @bernsteinGuardedBlock_quiet,
    @bernsteinRouted_closed_prefix,
    @BernsteinQuiet.no_draw,
    @BernsteinQuiet.raw_matches,
    @BernsteinQuiet.raw_history,
    @BernsteinCheckpointTime.extend,
    @BernsteinCheckpointTime.publish⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
open scoped ENNReal

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sampled_failure_of_matches (K n m T : ℕ) (η c : ℝ) (G : Graph) (S S' : Strategy)
    (B : ResourceBounds) (F : (ℕ → ℝ) → (ℕ → ℝ)) (bad : Set (ℕ → ℝ))
    (hdense : n < G.length) (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hF : MeasurePreserving F continuousTapeLaw continuousTapeLaw)
    (hbad : continuousTapeLaw bad ≤ ENNReal.ofReal (budgetFailureHalf m c))
    (hrun : ∀ ω, F ω ∉ bad →
      ω ∈ budgetReferenceGood K n m T η G S' (fun _ _ => True) →
      SampledExecutionMatches K n m T η G S S' B (F ω) ω)
    (Q : Graph → Graph → Prop)
    (hQ : ∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') :
    continuousTapeLaw (Successful (RAMImplementation.sampledRefreshProgram K) B n m 0 T η G true S Q)ᶜ ≤
      continuousTapeLaw (budgetReferenceGood K n m T η G S' Q)ᶜ +
        ENNReal.ofReal (budgetFailureHalf m c) := by
  let failure := (Successful (RAMImplementation.sampledRefreshProgram K) B n m 0 T η G true S Q)ᶜ
  let good := budgetReferenceGood K n m T η G S' Q
  have hsub : F ⁻¹' failure ⊆ goodᶜ ∪ F ⁻¹' bad := by
    intro ω hf
    by_contra h
    have hg : ω ∈ good := by by_contra hn; exact h (Or.inl hn)
    have hw : F ω ∉ bad := fun hn => h (Or.inr hn)
    rcases hg with he | he | ⟨hstop,hall⟩
    · cases G <;> simp_all
    · exact hnp he
    obtain ⟨k,first,rest,hd,ho,hi,hs⟩ := hrun ω hw
      (Or.inr (Or.inr ⟨hstop,fun i => ⟨(hall i).1,fun _ => trivial⟩⟩))
    apply hf
    refine ⟨k,hd,first,rest,ho,hi,?_⟩
    intro j o hj
    obtain ⟨hr,hsize,hwork,i,hcomplete,hl,hH⟩ := hs j o hj
    exact ⟨hr,hQ _ _ _ _ hl hH ((hall i).2 hcomplete),hsize,hwork⟩
  calc
    continuousTapeLaw failure = continuousTapeLaw (F ⁻¹' failure) := (tape_outer_measure_preimage hF _).symm
    _ ≤ continuousTapeLaw (goodᶜ ∪ F ⁻¹' bad) := measure_mono hsub
    _ ≤ continuousTapeLaw goodᶜ + continuousTapeLaw (F ⁻¹' bad) := measure_union_le _ _
    _ ≤ _ := by rw [tape_outer_measure_preimage hF]; exact add_le_add le_rfl hbad

end AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

private theorem birthGuarantee_capacity_lt_two_pow_bits : (∀ (capacity : ℕ),
    capacity < 2 ^ capacityBits capacity) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.1

private theorem birthGuarantee_capacityBits_le_real_log : (∀ (m : ℕ),
    (capacityBits (max 2 m) : ℝ) ≤ 1 + Real.log (max 2 m : ℕ) / Real.log 2) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem sampled_birth_ram_transfer (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1 / 2) (hg : ValidGraph n G)
    (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1) (hS : Measurable S) :
    ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
      (∀ live H, H.Perm live → Q live H) →
      (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
      continuousTapeLaw
        (Successful (RAMImplementation.sampledRefreshProgram K)
          (RAMImplementation.sampledTransferBounds K c) n m 0 T η G true S Q)ᶜ ≤
        continuousTapeLaw (budgetReferenceGood K n m T η G S' Q)ᶜ +
          ENNReal.ofReal (budgetFailureHalf m c) := by
  let B := RAMImplementation.sampledTransferBounds K c
  by_cases hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1
  · refine ⟨fun _ => ([], []),measurable_const,?_⟩
    intro Q hQ _
    let success : Set (ℕ → ℝ) := Successful (RAMImplementation.sampledRefreshProgram K) B n m 0 T η G true S Q
    change continuousTapeLaw successᶜ ≤ _
    have he : successᶜ = (∅ : Set (ℕ → ℝ)) :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω => hω
        (RAMImplementation.ram_exact_execution K n m T η c G S ω hK hg hm hw hη hu hex Q hQ)
    rw [he,measure_empty]; exact bot_le
  · push Not at hex
    obtain ⟨S',F,bad,hs',hF,hbad,hrun⟩ := RAMImplementation.ram_sampled_execution_coupling
      K n m T η c G S hK hη hu hg hm hw hS hex.1 hex.2
    refine ⟨S',hs',?_⟩
    intro Q _ hQ
    exact RAMImplementation.sampled_failure_of_matches K n m T η c G S S' B F bad
      hex.1 hex.2 hF hbad hrun Q hQ

private theorem birth_capacity_confidence_scale (globalM birthM : ℕ) :
    max 2 globalM ≤ (max 2 birthM)^capacityBits (max 2 globalM) :=
  (birthGuarantee_capacity_lt_two_pow_bits _).le.trans (Nat.pow_le_pow_left (le_max_left 2 birthM) _)

private theorem two_le_outerBits (m : ℕ) : 2 ≤ capacityBits (max 2 m) := by
  have nonzero : max 2 m ≠ 0 := by omega
  have log : 1 ≤ (max 2 m).log2 := (Nat.le_log2 nonzero).mpr (by omega)
  unfold capacityBits
  rw [if_neg nonzero]
  omega

private theorem rescaled_birth_sampling (K globalM birthM : ℕ) (η Δ : ℝ) :
    let b := capacityBits (max 2 globalM)
    let l := capacityBits (max 2 birthM)
    let reference := 2^(b*l-1)
    max (max 2 globalM) (max 2 birthM) ≤ reference ∧
      budgetSamplingRate (K*b^2) birthM η Δ = budgetSamplingRate K reference η Δ := by
  let b := capacityBits (max 2 globalM)
  let l := capacityBits (max 2 birthM)
  let reference : ℕ := 2^(b*l-1)
  have hb : 2 ≤ b := two_le_outerBits globalM
  have hl : 2 ≤ l := two_le_outerBits birthM
  have lef := Nat.mul_le_mul_left b hl
  have rig := Nat.mul_le_mul_right l hb
  have globalCap : max 2 globalM ≤ reference :=
    (birthGuarantee_capacity_lt_two_pow_bits _).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
      change b ≤ b*l-1
      omega))
  have birth : max 2 birthM ≤ reference :=
    (birthGuarantee_capacity_lt_two_pow_bits _).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
      change l ≤ b*l-1
      omega))
  refine ⟨max_le globalCap birth,?_⟩
  have inflated : 1+(max 2 reference).log2 = b*l := by
    rw [max_eq_right ((le_max_left 2 globalM).trans globalCap)]
    simp only [reference,Nat.log2_two_pow]
    omega
  have localScale : 1+(max 2 birthM).log2 = l := by
    simp [l,capacityBits,show max 2 birthM ≠ 0 by omega,Nat.add_comm]
  have inflatedReal : 1+((max 2 reference).log2 : ℝ) = (b : ℝ)*l := by exact_mod_cast inflated
  have localReal : 1+((max 2 birthM).log2 : ℝ) = (l : ℝ) := by exact_mod_cast localScale
  change budgetSamplingRate (K*b^2) birthM η Δ = budgetSamplingRate K reference η Δ
  unfold budgetSamplingRate
  rw [inflatedReal,localReal,Nat.cast_mul,Nat.cast_pow]
  congr 1
  ring

private theorem budgetReferenceGood_same_rate (K₁ K₂ n m₁ m₂ T : ℕ)
    (η : ℝ) (G : Graph) (S : Strategy) (Q : Graph → Graph → Prop)
    (same : budgetSamplingRate K₁ m₁ η (initialMaxDegree n G) =
      budgetSamplingRate K₂ m₂ η (initialMaxDegree n G)) :
    budgetReferenceGood K₁ n m₁ T η G S Q = budgetReferenceGood K₂ n m₂ T η G S Q := by
  have path (ω : ℕ → ℝ) (i : ℕ) :
      budgetRefreshRun K₁ m₁ n G η T false S ω i =
        budgetRefreshRun K₂ m₂ n G η T false S ω i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [budgetRefreshRun,ih,budgetRefreshStep,same]
  ext ω
  simp only [budgetReferenceGood,Set.mem_setOf_eq,same,path]

private theorem referenceAccuracy_at_birth_capacity (K h : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (referenceAccuracy : ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c))
    (n globalM birthM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (pos : 0 < η) (small : η < 1/2) (valid : ValidGraph n G) (cap : G.length ≤ birthM)
    (unit : UnweightedInput G) (horizon : T ≤ (n+birthM+2)^h) (hS : Measurable S) :
    let b := capacityBits (max 2 globalM)
    continuousTapeLaw (budgetReferenceGood (K*b^2) n birthM T η G S (fun live H =>
      opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf globalM c) := by
  let b := capacityBits (max 2 globalM)
  let reference := 2^(b*capacityBits (max 2 birthM)-1)
  let Q live H := opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G
  have ⟨range,rate⟩ := rescaled_birth_sampling K globalM birthM η (initialMaxDegree n G)
  change _ ≤ reference at range
  have localCap : birthM ≤ reference := le_trans (le_max_right 2 birthM) (le_trans (le_max_right _ _) range)
  have globalCap : max 2 globalM ≤ max 2 reference := (le_trans (le_max_left _ _) range).trans (le_max_right _ _)
  have same := budgetReferenceGood_same_rate (K*b^2) K n birthM reference T η G S Q rate
  have count : T ≤ (n+reference+2)^h := horizon.trans (Nat.pow_le_pow_left (by omega) _)
  change continuousTapeLaw (budgetReferenceGood (K*b^2) n birthM T η G S Q)ᶜ ≤ _
  rw [same]
  apply (referenceAccuracy n reference T η G S pos small valid (cap.trans localCap) unit count hS).trans
  apply ENNReal.ofReal_le_ofReal
  unfold budgetFailureHalf
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast (show 0 < max 2 globalM by omega))
    (by exact_mod_cast globalCap) (neg_nonpos.mpr hc)

private theorem birth_transfer_failure_le (globalM birthM : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    budgetFailureHalf birthM ((capacityBits (max 2 globalM) : ℝ)*c) ≤ budgetFailureHalf globalM c := by
  let b := capacityBits (max 2 globalM)
  have bound : ((max 2 globalM : ℕ) : ℝ) ≤ ((max 2 birthM : ℕ) : ℝ)^b := by
    exact_mod_cast birth_capacity_confidence_scale globalM birthM
  unfold budgetFailureHalf
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change ((max 2 birthM : ℕ) : ℝ)^(-((b : ℝ)*c)) ≤ ((max 2 globalM : ℕ) : ℝ)^(-c)
  rw [show -((b : ℝ)*c) = (b : ℝ)*(-c) by ring, Real.rpow_mul (Nat.cast_nonneg _) _ _,Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_nonpos
    (by exact_mod_cast (show 0 < max 2 globalM by omega)) bound (neg_nonpos.mpr hc)

private theorem laplacian_eq_of_perm (n : ℕ) {G H : Graph} (h : G.Perm H) :
    laplacian n G = laplacian n H := by
  unfold laplacian
  congr 1
  funext u v
  exact (h.map _).sum_eq

private theorem maxDegree_nonneg (n : ℕ) (G : Graph) : 0 ≤ initialMaxDegree n G := by
  have increasing (d : ℝ) (xs : List ℝ) : d ≤ xs.foldl max d := by
    induction xs generalizing d with
    | nil => exact le_rfl
    | cons x xs ih => exact (le_max_left d x).trans (ih _)
  exact increasing 0 _

private theorem globallyConfident_birth_additive (K h : ℕ) (hK : 1 ≤ K) (c : ℝ) (hc : 0 ≤ c)
    (referenceAccuracy : ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c))
    (n globalM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (pos : 0 < η) (small : η < 1/2) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (horizon : T ≤ (n+G.length+2)^h) (hS : Measurable S) :
    let b := capacityBits (max 2 globalM)
    let strength := K*b^2
    let B := RAMImplementation.sampledTransferBounds strength ((b : ℝ)*c)
    successLowerBound globalM c ≤ continuousTapeLaw
      {ω | AdditiveChildSuccess (RAMImplementation.sampledRefreshProgram strength) B n G.length T η G S ω} := by
  let b := capacityBits (max 2 globalM)
  let strength := K*b^2
  let B := RAMImplementation.sampledTransferBounds strength ((b : ℝ)*c)
  let Q live H := opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G
  have positive : 1 ≤ strength := by
    change 1 ≤ K*b^2
    have bits : 0 < b := by
      unfold b capacityBits
      simp [show max 2 globalM ≠ 0 by omega]
    exact Nat.mul_pos (by omega) (pow_pos bits _)
  obtain ⟨S',hS',compare⟩ := sampled_birth_ram_transfer strength n G.length T η ((b : ℝ)*c) G S
    positive pos small valid le_rfl unit hS
  have normExact (live H : Graph) (eq : H.Perm live) : Q live H := by
    unfold Q
    rw [laplacian_eq_of_perm n eq,sub_self,opNorm]
    simpa using mul_nonneg pos.le (maxDegree_nonneg n G)
  have normPerm (live live' H H' : Graph) (left : live.Perm live') (right : H.Perm H') :
      Q live H → Q live' H' := by
    unfold Q
    rw [laplacian_eq_of_perm n left,laplacian_eq_of_perm n right]
    exact id
  let good := {ω | Successful (RAMImplementation.sampledRefreshProgram strength) B n G.length 0 T η G true S Q ω}
  have both : continuousTapeLaw goodᶜ ≤
      ENNReal.ofReal (budgetFailureHalf globalM c) + ENNReal.ofReal (budgetFailureHalf globalM c) :=
    (compare Q normExact normPerm).trans (add_le_add
      (referenceAccuracy_at_birth_capacity K h c hc referenceAccuracy n globalM G.length T η G S'
        pos small valid le_rfl unit horizon hS')
      (ENNReal.ofReal_le_ofReal (birth_transfer_failure_le globalM G.length c hc)))
  have nonneg : 0 ≤ ((max 2 globalM : ℕ) : ℝ)^(-c) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change ENNReal.ofReal (1-((max 2 globalM : ℕ) : ℝ)^(-c)) ≤ continuousTapeLaw good
  rw [ENNReal.ofReal_sub _ nonneg,ENNReal.ofReal_one]
  apply tsub_le_iff_right.mpr
  have union := measure_union_le (μ := continuousTapeLaw) good goodᶜ
  rw [Set.union_compl_self,measure_univ] at union
  apply union.trans (add_le_add le_rfl (both.trans_eq ?_))
  rw [← ENNReal.ofReal_add]
  · congr 1
    change ((max 2 globalM : ℕ) : ℝ)^(-c)/2 + ((max 2 globalM : ℕ) : ℝ)^(-c)/2 =
      ((max 2 globalM : ℕ) : ℝ)^(-c)
    ring
  all_goals exact div_nonneg nonneg (by norm_num)

private theorem birthSampler_uniform_budgets (K d : ℕ) (c : ℝ) :
    ∃ Csize Cwork : ℝ, 0 < Csize ∧ 0 < Cwork ∧
      ∀ n globalM birthM j : ℕ, max 2 birthM ≤ (max 2 globalM)^d →
        ∀ η : ℝ, 0 < η →
        let b := capacityBits (max 2 globalM)
        let B := RAMImplementation.sampledTransferBounds (K*b^2) ((b : ℝ)*c)
        sizeBudget B n birthM η ≤ Csize*n*logCapacity globalM^4*η⁻¹^2 ∧
        initBudget B n birthM η ≤ Cwork*(n+birthM+1)*logCapacity globalM^8*η⁻¹^4 ∧
        updateBudget B birthM j η ≤ Cwork*(j+1)*logCapacity globalM^8*η⁻¹^4 := by
  let r : ℝ := 1+(Real.log 2)⁻¹
  let u : ℝ := d+1
  let Csize := (10^4 : ℝ)*4*(K+1)*r^2*u^2
  let Cwork := (10^12 : ℝ)*(K*r^2+(⌈c⌉₊ : ℝ)*r+10)*u^6
  have hr : 0 < r := by dsimp [r]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨Csize,Cwork,by dsimp [Csize]; positivity,by dsimp [Cwork]; positivity,?_⟩
  intro n globalM birthM j cap η hη
  let M : ℝ := (max 2 globalM : ℕ)
  let l := logCapacity globalM
  let b := capacityBits (max 2 globalM)
  have hM : 1 ≤ M := by
    change 1 ≤ ((max 2 globalM : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ max 2 globalM by omega)
  have nonnegLog : 0 ≤ Real.log M := Real.log_nonneg hM
  have hl : 1 ≤ l := by unfold l logCapacity; linarith
  have hlocal : 0 ≤ logCapacity birthM := by
    unfold logCapacity
    have h : 1 ≤ ((max 2 birthM : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 birthM by omega)
    linarith [Real.log_nonneg h]
  have hcap : ((max 2 birthM : ℕ) : ℝ) ≤ M^d := by
    change ((max 2 birthM : ℕ) : ℝ) ≤ ((max 2 globalM : ℕ) : ℝ)^d
    exact_mod_cast cap
  have localLog : logCapacity birthM ≤ u*l := by
    have h := Real.log_le_log (by positivity : 0 < ((max 2 birthM : ℕ) : ℝ)) hcap
    rw [Real.log_pow] at h
    dsimp [u,l,logCapacity,M] at h nonnegLog ⊢
    nlinarith
  have bitEstimate : (b : ℝ) ≤ r*l := by
    have h := birthGuarantee_capacityBits_le_real_log globalM
    have nonneg : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
    dsimp [b,r,l,logCapacity]
    rw [div_eq_mul_inv] at h
    nlinarith
  have hceil : (⌈(b : ℝ)*c⌉₊ : ℝ) ≤ (b : ℝ)*(⌈c⌉₊ : ℝ) := by
    exact_mod_cast (Nat.ceil_le.mpr (by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)))
  have coefficient : (K : ℝ)*b^2 + (⌈(b : ℝ)*c⌉₊ : ℝ)+10 ≤
      (K*r^2+(⌈c⌉₊ : ℝ)*r+10)*l^2 := by
    have b2 : (b : ℝ)^2 ≤ (r*l)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) bitEstimate _
    have sq : l ≤ l^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ l)]
    have one : 1 ≤ l^2 := hl.trans sq
    calc
      _ ≤ K*(r*l)^2 + (⌈c⌉₊ : ℝ)*(r*l) + 10 := by
        have := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg (α := ℝ) K)
        have := hceil.trans (mul_le_mul_of_nonneg_right bitEstimate (Nat.cast_nonneg (α := ℝ) ⌈c⌉₊))
        linarith
      _ ≤ K*(r*l)^2 + (⌈c⌉₊ : ℝ)*r*l^2 + 10*l^2 := by
        have middle : (⌈c⌉₊ : ℝ)*(r*l) ≤ (⌈c⌉₊ : ℝ)*r*l^2 := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left sq
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌈c⌉₊) hr.le)
        exact add_le_add (add_le_add le_rfl middle) (by simpa using mul_le_mul_of_nonneg_left one (by norm_num : (0 : ℝ) ≤ 10))
      _ = _ := by ring
  dsimp only
  change _ ≤ Csize*n*l^4*η⁻¹^2 ∧
    _ ≤ Cwork*(n+birthM+1)*l^8*η⁻¹^4 ∧ _ ≤ Cwork*(j+1)*l^8*η⁻¹^4
  unfold initBudget updateBudget sizeBudget RAMImplementation.sampledTransferBounds
  push_cast
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ (10^4 : ℝ)*(4*((K+1)*(r*l)^2))*n*(u*l)^2*η⁻¹^2 := by
        gcongr <;> linarith
      _ = _ := by dsimp [Csize]; ring
  · calc
      _ ≤ (10^12 : ℝ)*((K*r^2+(⌈c⌉₊ : ℝ)*r+10)*l^2)*(n+birthM+1)*(u*l)^6*η⁻¹^4 := by gcongr
      _ = _ := by dsimp [Cwork]; ring
  · calc
      _ ≤ (10^12 : ℝ)*((K*r^2+(⌈c⌉₊ : ℝ)*r+10)*l^2)*(j+1)*(u*l)^6*η⁻¹^4 := by gcongr
      _ = _ := by dsimp [Cwork]; ring

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_birth_guarantee_specifications :
  (∀ (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1 / 2) (hg : ValidGraph n G)
    (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1) (hS : Measurable S),
    ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
      (∀ live H, H.Perm live → Q live H) →
      (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
      continuousTapeLaw
        (Successful (RAMImplementation.sampledRefreshProgram K)
          (RAMImplementation.sampledTransferBounds K c) n m 0 T η G true S Q)ᶜ ≤
        continuousTapeLaw (budgetReferenceGood K n m T η G S' Q)ᶜ +
          ENNReal.ofReal (budgetFailureHalf m c)) ∧
  (∀ (K h : ℕ) (hK : 1 ≤ K) (c : ℝ) (hc : 0 ≤ c)
    (referenceAccuracy : ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c))
    (n globalM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (pos : 0 < η) (small : η < 1/2) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (horizon : T ≤ (n+G.length+2)^h) (hS : Measurable S),
    let b := capacityBits (max 2 globalM)
    let strength := K*b^2
    let B := RAMImplementation.sampledTransferBounds strength ((b : ℝ)*c)
    successLowerBound globalM c ≤ continuousTapeLaw
      {ω | AdditiveChildSuccess (RAMImplementation.sampledRefreshProgram strength) B n G.length T η G S ω}) ∧
  (∀ (K d : ℕ) (c : ℝ),
    ∃ Csize Cwork : ℝ, 0 < Csize ∧ 0 < Cwork ∧
      ∀ n globalM birthM j : ℕ, max 2 birthM ≤ (max 2 globalM)^d →
        ∀ η : ℝ, 0 < η →
        let b := capacityBits (max 2 globalM)
        let B := RAMImplementation.sampledTransferBounds (K*b^2) ((b : ℝ)*c)
        sizeBudget B n birthM η ≤ Csize*n*logCapacity globalM^4*η⁻¹^2 ∧
        initBudget B n birthM η ≤ Cwork*(n+birthM+1)*logCapacity globalM^8*η⁻¹^4 ∧
        updateBudget B birthM j η ≤ Cwork*(j+1)*logCapacity globalM^8*η⁻¹^4) :=
  ⟨@sampled_birth_ram_transfer,
    @globallyConfident_birth_additive,
    @birthSampler_uniform_budgets⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open MeasureTheory Classical

namespace AdaptiveRefresh.Main.Reduction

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

private theorem routedReadRun_tape_view {State : Type*} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ) :
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2) := by
  classical
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  let fromCounters (p : State × (Fin (k+1) → ℕ)) := (p.1,unreadActivationTapes tapes p.2)
  let counter := routedReadStep draw select advance tapes
  have step (p : State × (Fin (k+1) → ℕ)) : routed (fromCounters p) = fromCounters (counter p) := by
    by_cases active : p.1 ∈ draw
    · simp [routed,fromCounters,counter,routedReadStep,optionalSchedulerDraw,active,popActivationTape_update,
        routedTapeStep,unreadActivationTapes,shiftBucketTape]
      funext j i
      by_cases same : j = select p.1 <;>
        simp [unreadActivationTapes,shiftBucketTape,Function.update_apply,same,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    · simp [routed,fromCounters,counter,routedReadStep,optionalSchedulerDraw,active]
  change (routed^[ticks]) (fromCounters (state,seen)) = fromCounters ((counter^[ticks]) (state,seen))
  induction ticks with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply' routed,Function.iterate_succ_apply' counter,ih,step]

private theorem schedulerMonitor_physical (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let u := monitor^[ticks] ((s,yields),seen)
    (u.1.1,u.2) = actual^[ticks] (s,seen) := by
  classical
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
    (monitorScheduler slots decomposition piece advance) tapes
  let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
  let view (x : SchedulerMonitor slots × (Fin (slots+1) → ℕ)) := (x.1.1,x.2)
  have follows (p : SchedulerMonitor slots × (Fin (slots+1) → ℕ)) :
      view (monitor p) = actual (view p) := by
    by_cases reading : p.1.1 ∈ schedulerDrawStates P <;>
      simp [monitor,actual,routedReadStep,view,routedTapeStep,monitorScheduler,Set.mem_preimage,reading]
  change view (monitor^[ticks] ((s,yields),seen)) = _
  induction ticks with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply' monitor,Function.iterate_succ_apply' actual,follows,ih]

private theorem schedulerMonitor_routed_state (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    let q := monitor^[ticks] ((s,yields),seen)
    routed^[ticks] (s,unreadActivationTapes tapes seen) = (q.1.1,unreadActivationTapes tapes q.2) := by
  dsimp only
  have run := routedReadRun_tape_view (schedulerDrawStates P)
    (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
    (schedulerActiveSlot slots) tapes s seen ticks
  have physical := schedulerMonitor_physical slots decomposition piece P n m T ε G S tapes s yields seen ticks
  dsimp only at run physical
  rw [← physical] at run
  exact run

private theorem schedulerMonitor_yield_counter (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) (ticks : ℕ) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let u i := monitor^[i] ((s,yields),seen)
    let visits := (List.range ticks).countP fun i => @decide
      ((u i).1.1 ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots (u i).1.1 = slot)
      (Classical.propDecidable _)
    (u ticks).1.2 slot = yields slot+visits := by
  classical
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
    (monitorScheduler slots decomposition piece advance) tapes
  let u i := monitor^[i] ((s,yields),seen)
  let hit i := @decide
    ((u i).1.1 ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots (u i).1.1 = slot)
    (Classical.propDecidable _)
  change (u ticks).1.2 slot = yields slot+(List.range ticks).countP hit
  have nextCount (i : ℕ) : (u (i+1)).1.2 slot = (u i).1.2 slot+(if hit i then 1 else 0) := by
    rw [show u (i+1) = monitor (u i) by simp [u,Function.iterate_succ_apply']]
    by_cases pause : (u i).1.1 ∈ schedulerPauseEvent decomposition piece <;>
      by_cases chosen : schedulerActiveSlot slots (u i).1.1 = slot <;>
      simp [monitor,routedReadStep,routedTapeStep,monitorScheduler,hit,pause,chosen,Function.update_apply,eq_comm] <;>
      split <;> simp [routedTapeStep,monitorScheduler,pause,chosen,Function.update_apply,eq_comm] <;>
      simp [Ne.symm chosen]
  induction ticks with
  | zero => simp [u]
  | succ i ih => rw [nextCount,ih,List.range_succ,List.countP_append]; simp [Nat.add_assoc]

private theorem countP_range_visit (entryAt : Option ℕ) (ticks : ℕ) :
    ((List.range ticks).countP fun i => decide (entryAt = some i)) =
      (if ∃ i < ticks, entryAt = some i then 1 else 0) := by
  induction ticks with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases now : entryAt = some k
    · have before : ¬ ∃ i < k, entryAt = some i := by
        rintro ⟨i,hi,eq⟩
        have same := Option.some.inj (now.symm.trans eq)
        omega
      have hit : ∃ i < k+1, entryAt = some i := ⟨k,by omega,now⟩
      simp [now,before,hit]
    · have earlier : (∃ i < k+1, entryAt = some i) ↔ (∃ i < k, entryAt = some i) := by
        constructor
        · rintro ⟨i,hi,eq⟩
          have different : i ≠ k := fun same => now (same ▸ eq)
          exact ⟨i,by omega,eq⟩
        · rintro ⟨i,hi,eq⟩
          exact ⟨i,by omega,eq⟩
      by_cases existsEarlier : ∃ i < k, entryAt = some i
      · rw [if_pos existsEarlier,if_pos (earlier.mpr existsEarlier)]
        simp [now]
      · rw [if_neg existsEarlier,if_neg (fun h => existsEarlier (earlier.mp h))]
        simp [now]

private theorem schedulerMonitor_yield_visit (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) (ticks : ℕ)
    (visit : Option ℕ) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    (∀ i < ticks, let q := (actual^[i] (s,seen)).1
      (q ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots q = slot) ↔ visit = some i) →
    ((monitor^[ticks] ((s,yields),seen)).1.2 slot) =
      yields slot+(if ∃ i < ticks, visit = some i then 1 else 0) := by
  classical
  dsimp only
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
    (monitorScheduler slots decomposition piece advance) tapes
  let state i := (monitor^[i] ((s,yields),seen)).1.1
  intro visits
  have same (i : ℕ) : state i = (actual^[i] (s,seen)).1 := by
    have view := schedulerMonitor_physical slots decomposition piece P n m T ε G S tapes s yields seen i
    have first := congrArg (fun q : InteractionState × (Fin (slots+1) → ℕ) => q.1) view
    exact first
  have count : (List.range ticks).countP (fun i => @decide (state i ∈ schedulerPauseEvent decomposition piece ∧
      schedulerActiveSlot slots (state i) = slot) (Classical.propDecidable _)) =
      (List.range ticks).countP (fun i => decide (visit = some i)) := by
    apply List.countP_congr
    intro i belongs
    have event : (state i ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots (state i) = slot) ↔
        visit = some i := by
      rw [same i]
      exact visits i (List.mem_range.mp belongs)
    simp only [decide_eq_true_eq,event]
  simpa only [state,monitor,advance,countP_range_visit] using
    (schedulerMonitor_yield_counter slots decomposition piece P n m T ε G S tapes s yields seen slot ticks).trans
      (congrArg (yields slot+·) count)

private theorem schedulerMonitor_quiet_phase (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) full
    (∀ i < ticks, let q := (routed^[i] (s,unreadActivationTapes full seen)).1
      q.machine.pc ≠ decomposition ∧ q.machine.pc ≠ piece) →
    (monitor^[ticks] ((s,yields),seen)).1.2 = yields := by
  dsimp only
  intro quiet
  funext slot
  have measured := schedulerMonitor_yield_visit slots decomposition piece P n m T ε G S full s yields seen slot ticks none
  have noVisits : (∀ i < ticks, let q := (routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots)
      (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q) full)^[i] (s,seen)
      (q.1 ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots q.1 = slot) ↔ none = some i) := by
    intro i hi
    have read := routedReadRun_tape_view (schedulerDrawStates P)
      (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q) (schedulerActiveSlot slots) full s seen i
    dsimp only at read ⊢
    have absent := quiet i hi
    rw [congrArg Prod.fst read] at absent
    simp [schedulerPauseEvent,absent.1,absent.2]
  simpa using measured noVisits

private theorem schedulerMonitor_prefix_ordinal_mono (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (initial : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    Monotone (fun time => ((monitor^[time]) ((initial,yields),seen)).1.2 slot) := by
  dsimp only
  intro i j order
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
    (monitorScheduler slots decomposition piece advance) tapes
  let q := (monitor^[i]) ((initial,yields),seen)
  have time : j = (j-i)+i := (Nat.sub_add_cancel order).symm
  have counts := schedulerMonitor_yield_counter slots decomposition piece P n m T ε G S tapes
    q.1.1 q.1.2 q.2 slot (j-i)
  change (monitor^[i] ((initial,yields),seen)).1.2 slot ≤
    (monitor^[j] ((initial,yields),seen)).1.2 slot
  rw [time,Function.iterate_add_apply]
  change q.1.2 slot ≤ ((monitor^[j-i]) q).1.2 slot
  rw [counts]
  exact Nat.le_add_right _ _

private theorem schedulerMonitor_new_ordinal_has_no_old_reply (slots decomposition piece resume : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (callback delivery boundary : ℕ) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let state time := monitor^[time] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
    (state callback).1.2 slot < (state boundary).1.2 slot →
    (∀ i, callback < i → i < delivery → (state i).1.1 ∉ schedulerLiveEntry slots resume slot) →
    ∀ i < delivery, (state i).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state i).1.2 slot ≠ (state boundary).1.2 slot := by
  dsimp only
  intro increased earlier i before live
  by_cases old : i ≤ callback
  · have ordinal := schedulerMonitor_prefix_ordinal_mono slots decomposition piece P n m T ε G S tapes
      ({G := G} : InteractionState) (fun _ => 0) (fun _ => 0) slot old
    exact ne_of_lt (ordinal.trans_lt increased)
  · exact (earlier i (by omega) before live).elim

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_delivery_monitor_specifications :
  (∀ {State : Type*} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ),
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let u := monitor^[ticks] ((s,yields),seen)
    (u.1.1,u.2) = actual^[ticks] (s,seen)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    let q := monitor^[ticks] ((s,yields),seen)
    routed^[ticks] (s,unreadActivationTapes tapes seen) = (q.1.1,unreadActivationTapes tapes q.2)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let u i := monitor^[i] ((s,yields),seen)
    let visits := (List.range ticks).countP fun i => @decide
      ((u i).1.1 ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots (u i).1.1 = slot)
      (Classical.propDecidable _)
    (u ticks).1.2 slot = yields slot+visits) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) (ticks : ℕ)
    (visit : Option ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    (∀ i < ticks, let q := (actual^[i] (s,seen)).1
      (q ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots q = slot) ↔ visit = some i) →
    ((monitor^[ticks] ((s,yields),seen)).1.2 slot) =
      yields slot+(if ∃ i < ticks, visit = some i then 1 else 0)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) full
    (∀ i < ticks, let q := (routed^[i] (s,unreadActivationTapes full seen)).1
      q.machine.pc ≠ decomposition ∧ q.machine.pc ≠ piece) →
    (monitor^[ticks] ((s,yields),seen)).1.2 = yields) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (initial : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    Monotone (fun time => ((monitor^[time]) ((initial,yields),seen)).1.2 slot)) ∧
  (∀ (slots decomposition piece resume : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (callback delivery boundary : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let state time := monitor^[time] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
    (state callback).1.2 slot < (state boundary).1.2 slot →
    (∀ i, callback < i → i < delivery → (state i).1.1 ∉ schedulerLiveEntry slots resume slot) →
    ∀ i < delivery, (state i).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state i).1.2 slot ≠ (state boundary).1.2 slot) :=
  ⟨@routedReadRun_tape_view,
    @schedulerMonitor_physical,
    @schedulerMonitor_routed_state,
    @schedulerMonitor_yield_counter,
    @schedulerMonitor_yield_visit,
    @schedulerMonitor_quiet_phase,
    @schedulerMonitor_prefix_ordinal_mono,
    @schedulerMonitor_new_ordinal_has_no_old_reply⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open MeasureTheory Filter Classical
open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

open private replayHit replayHit_exists from Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay

private theorem childReplay_replayIndex_spec : (∀ (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j),
    isMatch h (replayIndex isMatch h)) :=
  tape_replay_specifications.2.2.2.2.2.1

private theorem childReplay_measurable_childYieldCount : (Measurable childYieldCount) :=
  tape_replay_specifications.2.2.2.2.2.2.1

private theorem childReplay_measurable_replayTape : (Measurable replayTape) :=
  tape_replay_specifications.1

variable {Slot State : Type*} [DecidableEq Slot]

private theorem routedReadRun_visible {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (old new : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) (k : ℕ) :
    (∀ j i, i < ((routedReadStep draw select advance old)^[k] s).2 j → old j i = new j i) →
    (routedReadStep draw select advance new)^[k] s = (routedReadStep draw select advance old)^[k] s := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let u := (routedReadStep draw select advance old)^[k] s
    simp only [Function.iterate_succ_apply']
    change (∀ j i, i < (routedReadStep draw select advance old u).2 j → _) → _
    intro recorded
    by_cases hit : u.1 ∈ draw
    · have count (j : Slot) : u.2 j ≤ (routedReadStep draw select advance old u).2 j := by
        by_cases same : j = select u.1 <;>
          simp [routedReadStep,hit,routedTapeStep,Function.update_apply,same]
      have forward := ih (fun j i hi => recorded j i (hi.trans_le (count j)))
      rw [forward]
      change routedReadStep draw select advance new u = routedReadStep draw select advance old u
      have drawAgrees : new (select u.1) (u.2 (select u.1)) =
          old (select u.1) (u.2 (select u.1)) := by
        apply Eq.symm
        apply recorded
        simp [routedReadStep,hit,routedTapeStep]
      simp [routedReadStep,hit,routedTapeStep,drawAgrees]
    · have forward := ih (fun j i hi => recorded j i (by simpa [routedReadStep,hit] using hi))
      rw [forward]
      change routedReadStep draw select advance new u = routedReadStep draw select advance old u
      simp [routedReadStep,hit]

private theorem routedReadRun_before_first_draw (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (ticks : ℕ) (slot : Slot) (fresh : ((routedReadStep draw select advance tapes)^[ticks] start).2 slot = 0)
    (replacement : ℕ → ℝ) :
    (routedReadStep draw select advance (Function.update tapes slot replacement))^[ticks] start =
      (routedReadStep draw select advance tapes)^[ticks] start := by
  apply routedReadRun_visible
  intro j i seen
  by_cases same : j = slot
  · subst j
    rw [fresh] at seen
    omega
  · rw [Function.update_of_ne same]

private theorem measurable_routedTapeRun {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot] [Countable Slot]
    [MeasurableSingletonClass Slot]
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (t : ℕ) :
    Measurable (fun x => (routedTapeStep select advance (tapes x))^[t] (start x)) := by
  induction t with
  | zero => exact hStart
  | succ t ih =>
    let state (x : α) := (routedTapeStep select advance (tapes x))^[t] (start x)
    let slot (x : α) := select (state x).1
    let index (x : α) := (state x).2 (slot x)
    have hState : Measurable (fun x => (state x).1) := measurable_fst.comp ih
    have hCount (j : Slot) : Measurable (fun x => (state x).2 j) :=
      measurable_pi_iff.mp (measurable_snd.comp ih) j
    have hSlot : Measurable slot := hSelect.comp hState
    have hIndex : Measurable index := by
      have h : Measurable (fun z : Slot × α => (state z.2).2 z.1) :=
        measurable_from_prod_countable_right hCount
      exact h.comp (hSlot.prodMk measurable_id)
    have hOne (j : Slot) : Measurable (fun x => tapes x j (index x)) := by
      have h : Measurable (fun z : ℕ × α => tapes z.2 j z.1) :=
        measurable_from_prod_countable_right (hTape j)
      exact h.comp (hIndex.prodMk measurable_id)
    have hDraw : Measurable (fun x => tapes x (slot x) (index x)) := by
      have h : Measurable (fun z : Slot × α => tapes z.2 z.1 (index z.2)) :=
        measurable_from_prod_countable_right hOne
      exact h.comp (hSlot.prodMk measurable_id)
    have hMoved : Measurable (fun x => advance (state x).1 (tapes x (slot x) (index x))) :=
      hAdvance.comp (hState.prodMk hDraw)
    have hUpdated : Measurable (fun x => Function.update (state x).2 (slot x) (index x + 1)) := by
      apply measurable_pi_iff.mpr
      intro j
      simp only [Function.update_apply]
      exact (hIndex.add_const 1).ite (measurableSet_eq_fun measurable_const hSlot) (hCount j)
    simpa only [Function.iterate_succ_apply', routedTapeStep, state, slot, index] using
      hMoved.prodMk hUpdated

private theorem measurable_routedReadRun {α State Slot : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [DecidableEq Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (k : ℕ) :
    Measurable (fun x => (routedReadStep draw select advance (tapes x))^[k] (start x)) := by
  classical
  induction k with
  | zero => exact hStart
  | succ k ih =>
    let previous (x : α) := (routedReadStep draw select advance (tapes x))^[k] (start x)
    have sampled := measurable_routedTapeRun select hSelect advance hAdvance tapes hTape previous ih 1
    have fixed : Measurable (fun s => advance s 0) := hAdvance.comp (measurable_id.prodMk measurable_const)
    have deterministic : Measurable (fun x => (advance (previous x).1 0,(previous x).2)) :=
      (fixed.comp (measurable_fst.comp ih)).prodMk (measurable_snd.comp ih)
    have sampleStep : Measurable (fun x => routedTapeStep select advance (tapes x) (previous x)) := by
      simpa only [Function.iterate_one] using sampled
    have chosen : Measurable (fun x => if (previous x).1 ∈ draw then
        routedTapeStep select advance (tapes x) (previous x) else (advance (previous x).1 0,(previous x).2)) :=
      sampleStep.ite ((measurable_fst.comp ih) hDraw) deterministic
    simpa only [Function.iterate_succ_apply',routedReadStep,previous] using chosen

private theorem measurable_replayIndexOn {α : Type*} [MeasurableSpace α]
    (isHit : α → History → ℕ → Prop) (hist : α → History)
    (meas : ∀ k, MeasurableSet {x | isHit x (hist x) k}) :
    Measurable (fun x => replayIndex (isHit x) (hist x)) := by
  classical
  unfold replayIndex
  apply measurable_find (fun x => replayHit_exists (isHit x) (hist x))
  intro k
  by_cases zero : k = 0
  · subst k
    have hits : MeasurableSet {x | ∃ j, isHit x (hist x) j} := by
      simpa only [Set.ofPred_exists] using MeasurableSet.iUnion meas
    have absent : MeasurableSet {x | ¬ ∃ j, isHit x (hist x) j} := hits.compl
    simpa only [replayHit,true_and,Set.ofPred_or] using (meas 0).union absent
  · simpa [replayHit,zero] using meas k

private theorem measurable_replayedChildResponse_family {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (start : State × (Slot → ℕ)) (hist : α → History) (hHist : Measurable hist)
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload) :
    Measurable (fun x => replayedChildResponse draw arrivals select advance (tapes x)
      start slot available ordinal payload (hist x)) := by
  classical
  have stream (j : Slot) (i : ℕ) :
      Measurable (fun x => Function.update (tapes x) slot (replayTape (hist x)) j i) := by
    by_cases same : j = slot
    · subst j
      simpa only [Function.update_self,Function.comp_def] using
        ((measurable_pi_iff.mp childReplay_measurable_replayTape) i).comp hHist
    · simpa only [Function.update_of_ne same] using hTape j i
  have run (t : ℕ) : Measurable (fun x => replayedChildState draw select advance (tapes x) start slot (hist x) t) :=
    measurable_routedReadRun draw hDraw select hSelect advance hAdvance _ stream _ measurable_const t
  let matchDelivery := fun x h i =>
    let q := replayedChildState draw select advance (tapes x) start slot h i
    q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h
  let reply i x := if matchDelivery x (hist x) i then
    payload (replayedChildState draw select advance (tapes x) start slot (hist x) i).1 else ([],[])
  have measurableMatches (i : ℕ) : MeasurableSet {x | matchDelivery x (hist x) i} := by
    have visible := measurable_fst.comp (run i)
    have count := measurable_pi_iff.mp (measurable_snd.comp (run i)) slot
    exact (visible hArrival).inter
      ((measurableSet_eq_fun (hOrdinal.comp visible) (childReplay_measurable_childYieldCount.comp hHist)).inter
        (measurableSet_le count (hAvailable.comp hHist)))
  have hr (i : ℕ) : Measurable (reply i) :=
    (hPayload.comp (measurable_fst.comp (run i))).ite (measurableMatches i) measurable_const
  have joint : Measurable (fun z : ℕ × α => reply z.1 z.2) := measurable_from_prod_countable_right hr
  change Measurable (fun x => reply (replayIndex (matchDelivery x) (hist x)) x)
  exact joint.comp ((measurable_replayIndexOn matchDelivery hist measurableMatches).prodMk measurable_id)

private theorem measurable_replayedChildResponse [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload) :
    Measurable (replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload) :=
  measurable_replayedChildResponse_family draw arrivals hDraw hArrival select hSelect advance hAdvance
    (fun _ : History => tapes) (fun _ _ => measurable_const) start id measurable_id slot available hAvailable
    ordinal hOrdinal payload hPayload

private theorem replayedChildResponse_agrees_through
    (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate) (through : ℕ)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : let q := (routedReadStep draw select advance tapes)^[through] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k ≤ through, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg) :
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg := by
  let real k := (routedReadStep draw select advance tapes)^[k] start
  let replay k := replayedChildState draw select advance tapes start slot h k
  have equalUpTo (j : Slot) (i : ℕ) (cap : j = slot → i < available h) :
      tapes j i = Function.update tapes slot (replayTape h) j i := by
    by_cases same : j = slot
    · subst j
      rw [Function.update_self]
      exact visible i (cap rfl)
    · rw [Function.update_of_ne same]
  have forward (k : ℕ) (cap : (real k).2 slot ≤ available h) : replay k = real k := by
    apply routedReadRun_visible
    intro j i hi
    exact equalUpTo j i (fun eq => by subst j; exact hi.trans_le cap)
  have backward (k : ℕ) (cap : (replay k).2 slot ≤ available h) : real k = replay k := by
    apply routedReadRun_visible
    intro j i hi
    exact (equalUpTo j i (fun eq => by subst j; exact hi.trans_le cap)).symm
  classical
  let check (history : History) (i : ℕ) :=
    let q := replayedChildState draw select advance tapes start slot history i
    q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount history ∧ q.2 slot ≤ available history
  have crosses : check h through := by
    change (replay through).1 ∈ arrivals ∧ ordinal (replay through).1 = childYieldCount h ∧
      (replay through).2 slot ≤ available h
    rw [forward through hit.2.2]
    exact hit
  let k := replayIndex check h
  have first : k ≤ through := by
    unfold k replayIndex
    exact Nat.find_min' _ (Or.inl crosses)
  have chosen : check h k := childReplay_replayIndex_spec check h ⟨through,crosses⟩
  change (if check h k then payload (replay k).1 else ([],[])) = msg
  have reached : real k = replay k := backward k chosen.2.2
  rw [if_pos chosen, ← reached]
  have arrivalsAt : (real k).1 ∈ arrivals := by
    rw [reached]
    exact chosen.1
  have ordinalAt : ordinal (real k).1 = childYieldCount h := by
    rw [reached]
    exact chosen.2.1
  exact determined k first arrivalsAt ordinalAt

private theorem replayedChildResponse_agrees
    (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : ∃ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg) :
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg := by
  obtain ⟨through,arrived⟩ := hit
  exact replayedChildResponse_agrees_through draw arrivals select advance tapes start slot available ordinal payload
    h msg through visible arrived (fun k _ => determined k)

private theorem replayedChildResponse_replace_local (draw arrivals : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (replacement : ℕ → ℝ) :
    replayedChildResponse draw arrivals select advance (Function.update tapes slot replacement)
      start slot available ordinal payload =
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload := by
  classical
  have same : replayedChildState draw select advance (Function.update tapes slot replacement) start slot =
      replayedChildState draw select advance tapes start slot := by
    funext h k
    simp only [replayedChildState,Function.update_idem]
  let respond (replay : History → ℕ → State × (Slot → ℕ)) : Strategy :=
    let deliver h i := (replay h i).1 ∈ arrivals ∧ ordinal (replay h i).1 = childYieldCount h ∧
      (replay h i).2 slot ≤ available h
    routedChildStrategy deliver (fun i h => if deliver h i then payload (replay h i).1 else ([],[]))
  exact congrArg respond same

private theorem routedReadRun_count_mono (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot) :
    Monotone (fun i => ((routedReadStep draw select advance tapes)^[i] start).2 slot) := by
  classical
  apply monotone_nat_of_le_succ
  intro i
  rw [Function.iterate_succ_apply']
  let q := (routedReadStep draw select advance tapes)^[i] start
  change q.2 slot ≤ (routedReadStep draw select advance tapes q).2 slot
  by_cases drawing : q.1 ∈ draw
  · by_cases selected : slot = select q.1
    · rw [selected]
      simp [routedReadStep,drawing,routedTapeStep]
    · simp [routedReadStep,drawing,routedTapeStep,Function.update_of_ne selected]
  · simp [routedReadStep,drawing]

private theorem measurable_historyDrawCount : Measurable (fun h : History => h.2.2.length) := by
  have hLength : Continuous (fun xs : List ℝ => xs.length) := by
    apply continuous_iff_continuousAt.mpr
    intro xs
    induction xs with
    | nil => rw [ContinuousAt,nhds_nil]; exact tendsto_pure_nhds _ _
    | cons x xs ih =>
      rw [ContinuousAt,List.tendsto_cons_iff]
      exact Tendsto.comp
        ((continuous_of_discreteTopology : Continuous (fun n : ℕ => n+1)).continuousAt.tendsto)
        (Tendsto.comp ih.tendsto tendsto_snd)
  letI : BorelSpace (List ℝ) := ⟨rfl⟩
  exact hLength.measurable.comp (measurable_snd.comp measurable_snd)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_child_replay_specifications :
  (∀ {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (old new : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) (k : ℕ),
    (∀ j i, i < ((routedReadStep draw select advance old)^[k] s).2 j → old j i = new j i) →
    (routedReadStep draw select advance new)^[k] s = (routedReadStep draw select advance old)^[k] s) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (ticks : ℕ) (slot : Slot) (fresh : ((routedReadStep draw select advance tapes)^[ticks] start).2 slot = 0)
    (replacement : ℕ → ℝ),
    (routedReadStep draw select advance (Function.update tapes slot replacement))^[ticks] start =
      (routedReadStep draw select advance tapes)^[ticks] start) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot] [Countable Slot]
    [MeasurableSingletonClass Slot]
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (t : ℕ),
    Measurable (fun x => (routedTapeStep select advance (tapes x))^[t] (start x))) ∧
  (∀ {α State Slot : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [DecidableEq Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (k : ℕ),
    Measurable (fun x => (routedReadStep draw select advance (tapes x))^[k] (start x))) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (start : State × (Slot → ℕ)) (hist : α → History) (hHist : Measurable hist)
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload),
    Measurable (fun x => replayedChildResponse draw arrivals select advance (tapes x)
      start slot available ordinal payload (hist x))) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload),
    Measurable (replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload)) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate) (through : ℕ)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : let q := (routedReadStep draw select advance tapes)^[through] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k ≤ through, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg),
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : ∃ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg),
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (replacement : ℕ → ℝ),
    replayedChildResponse draw arrivals select advance (Function.update tapes slot replacement)
      start slot available ordinal payload =
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot),
    Monotone (fun i => ((routedReadStep draw select advance tapes)^[i] start).2 slot)) ∧
  (Measurable (fun h : History => h.2.2.length)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (isHit : α → History → ℕ → Prop) (hist : α → History)
    (meas : ∀ k, MeasurableSet {x | isHit x (hist x) k}),
    Measurable (fun x => replayIndex (isHit x) (hist x))) :=
  ⟨@routedReadRun_visible,
    @routedReadRun_before_first_draw,
    @measurable_routedTapeRun,
    @measurable_routedReadRun,
    @measurable_replayedChildResponse_family,
    @measurable_replayedChildResponse,
    @replayedChildResponse_agrees_through,
    @replayedChildResponse_agrees,
    @replayedChildResponse_replace_local,
    @routedReadRun_count_mono,
    @measurable_historyDrawCount,
    @measurable_replayIndexOn⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open MeasureTheory Classical
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace

universe strategyProof_u0_1 strategyProof_u0_2 strategyProof_u0_3 strategyProof_u0_4 strategyProof_u0_5 strategyProof_u0_6 strategyProof_u0_7 strategyProof_u0_8 strategyProof_u0_9 strategyProof_u0_10 strategyProof_u0_11 strategyProof_u0_12 strategyProof_u0_13 strategyProof_u0_14 strategyProof_u0_15 strategyProof_u0_16 strategyProof_u0_17 strategyProof_u0_18 strategyProof_u0_19 strategyProof_u0_20 strategyProof_u0_21 strategyProof_u0_22 strategyProof_u0_23 strategyProof_u0_24

private theorem strategyProof_measurable_replayedChildResponse_family : (∀ {Slot : Type strategyProof_u0_11} {State : Type strategyProof_u0_12} [DecidableEq Slot] {α : Type strategyProof_u0_13} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (start : State × (Slot → ℕ)) (hist : α → History) (hHist : Measurable hist)
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload),
    Measurable (fun x => replayedChildResponse draw arrivals select advance (tapes x)
      start slot available ordinal payload (hist x))) :=
  scheduler_child_replay_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, strategyProof_u0_11, strategyProof_u0_12, strategyProof_u0_13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1

private theorem strategyProof_measurable_historyDrawCount : (Measurable (fun h : History => h.2.2.length)) :=
  scheduler_child_replay_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.1

private theorem strategyProof_replayedChildResponse_agrees_through : (∀ {Slot : Type strategyProof_u0_16} {State : Type strategyProof_u0_17} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate) (through : ℕ)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : let q := (routedReadStep draw select advance tapes)^[through] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k ≤ through, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg),
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg) :=
  scheduler_child_replay_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, strategyProof_u0_16, strategyProof_u0_17, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.1

private theorem strategyProof_replayedChildResponse_agrees : (∀ {Slot : Type strategyProof_u0_18} {State : Type strategyProof_u0_19} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : ∃ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg),
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg) :=
  scheduler_child_replay_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, strategyProof_u0_18, strategyProof_u0_19, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.1

private theorem strategyProof_replayedChildResponse_replace_local : (∀ {Slot : Type strategyProof_u0_20} {State : Type strategyProof_u0_21} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (replacement : ℕ → ℝ),
    replayedChildResponse draw arrivals select advance (Function.update tapes slot replacement)
      start slot available ordinal payload =
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload) :=
  scheduler_child_replay_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, strategyProof_u0_20, strategyProof_u0_21, 0, 0, 0}.2.2.2.2.2.2.2.2.1

universe strategyProof_u1_1 strategyProof_u1_2 strategyProof_u1_3 strategyProof_u1_4

private theorem strategyProof_schedulerState_measurableFields : (MeasurableOnlineState (id : InteractionState → InteractionState)) :=
  scheduler_state_observation_specifications.{0, 0, 0, 0}.2.2.2.1

private theorem strategyProof_measurableSchedulerStep : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S),
    Measurable (fun p : InteractionState × ℝ => onlineStep P n m b T ε G dec S (fun _ => p.2) p.1)) :=
  scheduler_state_observation_specifications.{0, 0, 0, 0}.2.2.2.2.2.1

universe strategyProof_u2_1 strategyProof_u2_2 strategyProof_u2_3 strategyProof_u2_4 strategyProof_u2_5 strategyProof_u2_6 strategyProof_u2_7 strategyProof_u2_8

private theorem strategyProof_measurable_ramLookup : (∀ {α : Type strategyProof_u2_1} {β : Type strategyProof_u2_2} [MeasurableSpace α] [MeasurableSpace β]
    (bank : α → ℕ → β) (address : α → ℕ) (hb : ∀ i, Measurable (fun x => bank x i))
    (ha : Measurable address),
    Measurable fun x => bank x (address x)) :=
  measurable_machine_specifications.{strategyProof_u2_1, strategyProof_u2_2, 0, 0, 0, 0, 0, 0}.1

universe strategyProof_u3_1 strategyProof_u3_2

private theorem strategyProof_ChildArray_ofFn_eq : (∀ {α : Type strategyProof_u3_2} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values),
    List.ofFn (fun i : Fin len => mem (base+i.val)) = values) :=
  scheduler_child_input_specifications.{0, strategyProof_u3_2}.2.2.1

private theorem measurableSet_schedulerDrawStates (P : OnlineProgram) :
    MeasurableSet (schedulerDrawStates P) := by
  have fields := strategyProof_schedulerState_measurableFields
  have pcs : MeasurableSet {j : ℕ | ∃ r, P[j]? = some (.uniform r)} := MeasurableSet.of_discrete
  exact (measurableSet_eq_fun fields.done measurable_const).inter
    ((measurableSet_eq_fun fields.machine.halted measurable_const).inter (fields.machine.pc pcs))

private theorem measurable_schedulerActiveSlot (slots : ℕ) : Measurable (schedulerActiveSlot slots) := by
  let index (j : ℕ) : Fin (slots+1) := if h : j < slots+1 then ⟨j,h⟩ else 0
  exact (measurable_of_countable index).comp (strategyProof_schedulerState_measurableFields.machine.nr 1)

private theorem measurable_schedulerEncodedMessage : Measurable schedulerEncodedMessage := by
  let m := strategyProof_schedulerState_measurableFields.machine
  have naturals (j : ℕ) :
      Measurable (fun s : InteractionState => List.ofFn (fun i : Fin j => s.machine.nm (s.machine.nr 19+i.val))) := by
    have reads : Measurable (fun (s : InteractionState) (i : Fin j) => s.machine.nm (s.machine.nr 19+i.val)) :=
      measurable_pi_iff.mpr fun i => strategyProof_measurable_ramLookup (fun s : InteractionState => s.machine.nm)
        (fun s => s.machine.nr 19+i.val) m.nm ((m.nr 19).add_const i.val)
    exact (measurable_of_countable (List.ofFn : (Fin j → ℕ) → List ℕ)).comp reads
  have weight : Measurable (fun s : InteractionState => s.machine.rm (s.machine.nr 20)) :=
    strategyProof_measurable_ramLookup (fun s : InteractionState => s.machine.rm) (fun s => s.machine.nr 20) m.rm (m.nr 20)
  letI : BorelSpace (List ℝ) := ⟨rfl⟩
  have singleton : Measurable (fun w : ℝ => ([w] : List ℝ)) :=
    (List.continuous_cons.comp (continuous_id.prodMk continuous_const)).measurable
  exact ((naturals 2).prodMk measurable_const).ite (measurableSet_eq_fun (m.nr 23) measurable_const)
    (((naturals 4).prodMk (singleton.comp weight)).ite (measurableSet_eq_fun (m.nr 23) measurable_const)
      measurable_const)

private theorem schedulerEncodedMessage_of_arrays {s : InteractionState} {n m : ℕ} {η : ℝ}
    {G : Graph} {msg : EncodedUpdate} (arrays : ChildInputArrays s.machine n m η G msg)
    (shape : msg.1.length = 2 ∧ msg.2 = [] ∨ msg.1.length = 4 ∧ msg.2.length = 1) :
    schedulerEncodedMessage s = msg := by
  have natLength := arrays.updateN.length_eq
  have realLength := arrays.updateR.length_eq
  have payload := strategyProof_ChildArray_ofFn_eq arrays.updateN
  rcases shape with ⟨len,real⟩|⟨len,real⟩
  · rw [len] at natLength
    have data : List.ofFn (fun i : Fin 2 => s.machine.nm (s.machine.nr 19+i.val)) = msg.1 := by
      rw [← natLength]
      exact payload
    unfold schedulerEncodedMessage
    rw [if_pos natLength, data,← real]
  · rw [len] at natLength
    have data : List.ofFn (fun i : Fin 4 => s.machine.nm (s.machine.nr 19+i.val)) = msg.1 := by
      rw [← natLength]
      exact payload
    have values : [s.machine.rm (s.machine.nr 20)] = msg.2 := by
      cases h : msg.2 with
      | nil => simp [h] at real
      | cons w tail =>
        have empty : tail = [] := by simpa [h] using real
        subst tail
        have fetched := arrays.updateR.cells 0 (by simp [h])
        simpa [h] using fetched
    unfold schedulerEncodedMessage
    rw [if_neg (by omega : s.machine.nr 23 ≠ 2),if_pos natLength,data,values]

private theorem measurableSet_schedulerLiveEntry (slots entry : ℕ) (slot : Fin (slots+1)) :
    MeasurableSet (schedulerLiveEntry slots entry slot) := by
  let state := strategyProof_schedulerState_measurableFields
  exact (measurableSet_eq_fun state.done measurable_const).inter
    ((measurableSet_eq_fun state.machine.halted measurable_const).inter
      ((measurableSet_eq_fun state.machine.pc measurable_const).inter
        (measurableSet_eq_fun (measurable_schedulerActiveSlot slots) measurable_const)))

private theorem measurable_monitorScheduler (slots decomposition piece : ℕ)
    (advance : InteractionState → ℝ → InteractionState)
    (hAdvance : Measurable (Function.uncurry advance)) :
    Measurable (Function.uncurry (monitorScheduler slots decomposition piece advance)) := by
  classical
  let state (p : SchedulerMonitor slots × ℝ) := p.1.1
  let count (p : SchedulerMonitor slots × ℝ) := p.1.2
  let select (p : SchedulerMonitor slots × ℝ) := schedulerActiveSlot slots (state p)
  have stateMeas : Measurable state := measurable_fst.comp measurable_fst
  have counts : Measurable count := measurable_snd.comp measurable_fst
  have selected : Measurable select := (measurable_schedulerActiveSlot slots).comp stateMeas
  have pending (i : Fin (slots+1)) : Measurable (fun p => count p i) := measurable_pi_iff.mp counts i
  have updated : Measurable (fun p => count p (select p)+1) := by
    have dynamic : Measurable (fun q : Fin (slots+1) × (SchedulerMonitor slots × ℝ) =>
        count q.2 q.1) := measurable_from_prod_countable_right pending
    exact (dynamic.comp (selected.prodMk measurable_id)).add_const 1
  have entered : MeasurableSet {p | state p ∈ schedulerPauseEvent decomposition piece} := by
    have pc := strategyProof_schedulerState_measurableFields.machine.pc.comp stateMeas
    exact (measurableSet_eq_fun pc measurable_const).union (measurableSet_eq_fun pc measurable_const)
  refine (hAdvance.comp (stateMeas.prodMk measurable_snd)).prodMk ?_
  apply measurable_pi_iff.mpr
  intro i
  change Measurable (fun p =>
    (if state p ∈ schedulerPauseEvent decomposition piece then
      Function.update (count p) (select p) (count p (select p)+1) else count p) i)
  simp only [apply_ite (fun counters : Fin (slots+1) → ℕ => counters i),Function.update_apply]
  exact ((updated.ite (measurableSet_eq_fun measurable_const selected) (pending i)).ite entered (pending i))

private theorem schedulerInducedStrategy_agrees_through (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (history : History) (msg : EncodedUpdate)
    (through : ℕ)
    (observed : ∀ i < history.2.2.length, tapes slot i = replayTape history i) :
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let run := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let state k := run^[k] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
    (state through).1.1 ∈ schedulerLiveEntry slots resume slot →
    (state through).1.2 slot = childYieldCount history → (state through).2 slot ≤ history.2.2.length →
    (∀ k ≤ through, (state k).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state k).1.2 slot = childYieldCount history → schedulerEncodedMessage (state k).1.1 = msg) →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg := by
  dsimp only
  intro arrived ordinal visible earlier
  exact strategyProof_replayedChildResponse_agrees_through (Prod.fst ⁻¹' schedulerDrawStates P) (schedulerDeliveryEvents slots resume slot)
    (fun p => schedulerActiveSlot slots p.1) (monitorScheduler slots decomposition piece
      (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q))
    tapes (({G := G},fun _ => 0),fun _ => 0) slot (fun h => h.2.2.length)
    (fun p => p.2 slot) (fun p => schedulerEncodedMessage p.1) history msg through observed
    ⟨arrived,ordinal,visible⟩ earlier

private theorem schedulerInducedStrategy_agrees (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (history : History) (msg : EncodedUpdate)
    (observed : ∀ i < history.2.2.length, tapes slot i = replayTape history i)
    (hit : ∃ k,
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let state := (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
        (monitorScheduler slots decomposition piece advance) tapes)^[k]
        ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
      state.1.1 ∈ schedulerLiveEntry slots resume slot ∧ state.1.2 slot = childYieldCount history ∧
        state.2 slot ≤ history.2.2.length)
    (same : ∀ k,
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let state := (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
        (monitorScheduler slots decomposition piece advance) tapes)^[k]
        ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
      state.1.1 ∈ schedulerLiveEntry slots resume slot → state.1.2 slot = childYieldCount history →
        schedulerEncodedMessage state.1.1 = msg) :
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg :=
  strategyProof_replayedChildResponse_agrees (Prod.fst ⁻¹' schedulerDrawStates P) (schedulerDeliveryEvents slots resume slot)
    (fun p => schedulerActiveSlot slots p.1) (monitorScheduler slots decomposition piece
      (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q))
    tapes (({G := G},fun _ => 0),fun _ => 0) slot (fun h => h.2.2.length)
    (fun p => p.2 slot) (fun p => schedulerEncodedMessage p.1) history msg observed hit same

private theorem measurable_schedulerInducedStrategy_family {α : Type*} [MeasurableSpace α]
    (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : α → Fin (slots+1) → BucketTape) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (slot : Fin (slots+1)) (hist : α → History) (hHist : Measurable hist) :
    Measurable (fun x => schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (tapes x) slot (hist x)) := by
  unfold schedulerInducedStrategy
  apply strategyProof_measurable_replayedChildResponse_family
  · exact measurable_fst (measurableSet_schedulerDrawStates P)
  · exact (measurableSet_schedulerLiveEntry slots resume slot).preimage measurable_fst
  · exact (measurable_schedulerActiveSlot slots).comp measurable_fst
  · exact measurable_monitorScheduler _ _ _ _ (strategyProof_measurableSchedulerStep P n m 0 T ε G false S hS)
  · exact hTape
  · exact hHist
  · exact strategyProof_measurable_historyDrawCount
  · exact (measurable_pi_apply slot).comp measurable_snd
  · exact measurable_schedulerEncodedMessage.comp measurable_fst

private theorem measurable_schedulerInducedStrategy (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) :
    Measurable (schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot) :=
  measurable_schedulerInducedStrategy_family slots decomposition piece resume P n m T ε G S hS
    (fun _ : History => tapes) (fun _ _ => measurable_const) slot id measurable_id

private theorem schedulerInducedStrategy_replace_local (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (replacement : BucketTape) :
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (Function.update tapes slot replacement) slot =
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot := by
  unfold schedulerInducedStrategy
  apply strategyProof_replayedChildResponse_replace_local

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace

private theorem AdaptiveRefresh.Main.Reduction.scheduler_induced_strategy_specifications :
  (∀ (P : OnlineProgram),
    MeasurableSet (schedulerDrawStates P)) ∧
  (∀ (slots : ℕ),
    Measurable (schedulerActiveSlot slots)) ∧
  (Measurable schedulerEncodedMessage) ∧
  (∀ {s : InteractionState} {n m : ℕ} {η : ℝ}
    {G : Graph} {msg : EncodedUpdate} (arrays : ChildInputArrays s.machine n m η G msg)
    (shape : msg.1.length = 2 ∧ msg.2 = [] ∨ msg.1.length = 4 ∧ msg.2.length = 1),
    schedulerEncodedMessage s = msg) ∧
  (∀ (slots entry : ℕ) (slot : Fin (slots+1)),
    MeasurableSet (schedulerLiveEntry slots entry slot)) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (history : History) (msg : EncodedUpdate)
    (through : ℕ)
    (observed : ∀ i < history.2.2.length, tapes slot i = replayTape history i),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let run := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let state k := run^[k] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
    (state through).1.1 ∈ schedulerLiveEntry slots resume slot →
    (state through).1.2 slot = childYieldCount history → (state through).2 slot ≤ history.2.2.length →
    (∀ k ≤ through, (state k).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state k).1.2 slot = childYieldCount history → schedulerEncodedMessage (state k).1.1 = msg) →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (history : History) (msg : EncodedUpdate)
    (observed : ∀ i < history.2.2.length, tapes slot i = replayTape history i)
    (hit : ∃ k,
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let state := (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
        (monitorScheduler slots decomposition piece advance) tapes)^[k]
        ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
      state.1.1 ∈ schedulerLiveEntry slots resume slot ∧ state.1.2 slot = childYieldCount history ∧
        state.2 slot ≤ history.2.2.length)
    (same : ∀ k,
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let state := (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
        (monitorScheduler slots decomposition piece advance) tapes)^[k]
        ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
      state.1.1 ∈ schedulerLiveEntry slots resume slot → state.1.2 slot = childYieldCount history →
        schedulerEncodedMessage state.1.1 = msg),
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : α → Fin (slots+1) → BucketTape) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (slot : Fin (slots+1)) (hist : α → History) (hHist : Measurable hist),
    Measurable (fun x => schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (tapes x) slot (hist x))) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)),
    Measurable (schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot)) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (replacement : BucketTape),
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (Function.update tapes slot replacement) slot =
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot) :=
  ⟨@measurableSet_schedulerDrawStates,
    @measurable_schedulerActiveSlot,
    @measurable_schedulerEncodedMessage,
    @schedulerEncodedMessage_of_arrays,
    @measurableSet_schedulerLiveEntry,
    @schedulerInducedStrategy_agrees_through,
    @schedulerInducedStrategy_agrees,
    @measurable_schedulerInducedStrategy_family,
    @measurable_schedulerInducedStrategy,
    @schedulerInducedStrategy_replace_local⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open MeasureTheory Classical

namespace AdaptiveRefresh.Main.Reduction

attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace
open private firstBirthState from Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
open private replayHit_exists from Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay

universe firstBirth_u0_1 firstBirth_u0_2 firstBirth_u0_3 firstBirth_u0_4 firstBirth_u0_5 firstBirth_u0_6 firstBirth_u0_7 firstBirth_u0_8 firstBirth_u0_9 firstBirth_u0_10 firstBirth_u0_11 firstBirth_u0_12 firstBirth_u0_13 firstBirth_u0_14 firstBirth_u0_15 firstBirth_u0_16 firstBirth_u0_17 firstBirth_u0_18 firstBirth_u0_19 firstBirth_u0_20 firstBirth_u0_21 firstBirth_u0_22 firstBirth_u0_23 firstBirth_u0_24

private theorem firstBirthProof_routedReadRun_before_first_draw : (∀ {Slot : Type firstBirth_u0_3} {State : Type firstBirth_u0_4} [DecidableEq Slot] (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (ticks : ℕ) (slot : Slot) (fresh : ((routedReadStep draw select advance tapes)^[ticks] start).2 slot = 0)
    (replacement : ℕ → ℝ),
    (routedReadStep draw select advance (Function.update tapes slot replacement))^[ticks] start =
      (routedReadStep draw select advance tapes)^[ticks] start) :=
  scheduler_child_replay_specifications.{0, 0, firstBirth_u0_3, firstBirth_u0_4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.1

private theorem firstBirthProof_routedReadRun_count_mono : (∀ {Slot : Type firstBirth_u0_22} {State : Type firstBirth_u0_23} [DecidableEq Slot] (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot),
    Monotone (fun i => ((routedReadStep draw select advance tapes)^[i] start).2 slot)) :=
  scheduler_child_replay_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, firstBirth_u0_22, firstBirth_u0_23, 0}.2.2.2.2.2.2.2.2.2.1

private theorem firstBirthProof_measurable_routedReadRun : (∀ {α : Type firstBirth_u0_8} {State : Type firstBirth_u0_9} {Slot : Type firstBirth_u0_10} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [DecidableEq Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (k : ℕ),
    Measurable (fun x => (routedReadStep draw select advance (tapes x))^[k] (start x))) :=
  scheduler_child_replay_specifications.{0, 0, 0, 0, 0, 0, 0, firstBirth_u0_8, firstBirth_u0_9, firstBirth_u0_10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.1

private theorem firstBirthProof_measurable_replayIndexOn : (∀ {α : Type firstBirth_u0_24} [MeasurableSpace α]
    (isHit : α → History → ℕ → Prop) (hist : α → History)
    (meas : ∀ k, MeasurableSet {x | isHit x (hist x) k}),
    Measurable (fun x => replayIndex (isHit x) (hist x))) :=
  scheduler_child_replay_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, firstBirth_u0_24}.2.2.2.2.2.2.2.2.2.2.2

universe firstBirth_u1_1

private theorem firstBirthProof_measurableSet_schedulerDrawStates : (∀ (P : OnlineProgram),
    MeasurableSet (schedulerDrawStates P)) :=
  scheduler_induced_strategy_specifications.{0}.1

private theorem firstBirthProof_measurableSet_schedulerLiveEntry : (∀ (slots entry : ℕ) (slot : Fin (slots+1)),
    MeasurableSet (schedulerLiveEntry slots entry slot)) :=
  scheduler_induced_strategy_specifications.{0}.2.2.2.2.1

private theorem firstBirthProof_measurable_schedulerActiveSlot : (∀ (slots : ℕ),
    Measurable (schedulerActiveSlot slots)) :=
  scheduler_induced_strategy_specifications.{0}.2.1

universe firstBirth_u2_1

private theorem firstBirthProof_routedReadRun_tape_view : (∀ {State : Type firstBirth_u2_1} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ),
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2)) :=
  scheduler_delivery_monitor_specifications.{firstBirth_u2_1}.1

universe firstBirth_u3_1 firstBirth_u3_2 firstBirth_u3_3 firstBirth_u3_4

private theorem firstBirthProof_measurableSchedulerStep : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (hS : Measurable S),
    Measurable (fun p : InteractionState × ℝ => onlineStep P n m b T ε G dec S (fun _ => p.2) p.1)) :=
  scheduler_state_observation_specifications.{0, 0, 0, 0}.2.2.2.2.2.1

private theorem firstBirthProof_replayIndex_spec : (∀ (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j),
    isMatch h (replayIndex isMatch h)) :=
  tape_replay_specifications.2.2.2.2.2.1

variable {Slot State : Type*} [DecidableEq Slot]

private theorem routedBirthState_replace_local (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) (replacement : ℕ → ℝ) :
    routedBirthState draw birth select advance start (Function.update tapes slot replacement) slot =
    routedBirthState draw birth select advance start tapes slot := by
  unfold routedBirthState
  apply congrArg (firstBirthState birth)
  funext i
  simp only [Function.update_idem]

private theorem measurable_routedBirthState {α : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw birth : Set State) (drawMeas : MeasurableSet draw) (birthMeas : MeasurableSet birth)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (start : State × (Slot → ℕ)) (tapes : α → Slot → ℕ → ℝ)
    (hTape : ∀ j i, Measurable (fun x => tapes x j i)) (slot : Slot) :
    Measurable (fun x => routedBirthState draw birth select advance start (tapes x) slot) := by
  classical
  let run i x := (routedReadStep draw select advance (Function.update (tapes x) slot (fun _ => 0)))^[i] start
  let hit x (_ : History) i := (run i x).1 ∈ birth
  have stream (j : Slot) (i : ℕ) : Measurable (fun x => Function.update (tapes x) slot (fun _ => 0) j i) := by
    by_cases same : j = slot
    · subst j
      simpa only [Function.update_self] using (measurable_const (a := (0 : ℝ)))
    · simpa only [Function.update_of_ne same] using hTape j i
  have runMeas (i : ℕ) : Measurable (run i) :=
    firstBirthProof_measurable_routedReadRun draw drawMeas select hSelect advance hAdvance _ stream _ measurable_const i
  have time : Measurable (fun x => replayIndex (hit x) ([],[],[])) :=
    firstBirthProof_measurable_replayIndexOn hit _ (fun i => (measurable_fst.comp (runMeas i)) birthMeas)
  have family : Measurable (fun z : ℕ × α => (run z.1 z.2).1) :=
    measurable_from_prod_countable_right (fun i => measurable_fst.comp (runMeas i))
  have measured := family.comp (time.prodMk measurable_id)
  exact ((measurable_const (a := true)).ite (measured birthMeas) (measurable_const (a := false))).prodMk measured

private theorem routedBirthState_agrees (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) (k : ℕ)
    (found : ((routedReadStep draw select advance tapes)^[k] start).1 ∈ birth)
    (first : ∀ i < k, ((routedReadStep draw select advance tapes)^[i] start).1 ∉ birth)
    (fresh : ((routedReadStep draw select advance tapes)^[k] start).2 slot = 0) :
    routedBirthState draw birth select advance start tapes slot =
      (true,((routedReadStep draw select advance tapes)^[k] start).1) := by
  classical
  let run i := (routedReadStep draw select advance (Function.update tapes slot (fun _ => 0)))^[i] start
  let hit (_ : History) i := (run i).1 ∈ birth
  let hist : History := ([],[],[])
  have same (i : ℕ) (le : i ≤ k) : run i = (routedReadStep draw select advance tapes)^[i] start := by
    have leCount := firstBirthProof_routedReadRun_count_mono draw select advance tapes start slot le
    dsimp only at leCount
    rw [fresh] at leCount
    exact firstBirthProof_routedReadRun_before_first_draw draw select advance tapes start i slot (Nat.eq_zero_of_le_zero leCount) _
  have reached : hit hist k := by unfold hit; rw [same k le_rfl]; exact found
  let time := replayIndex hit hist
  have visible : hit hist time := firstBirthProof_replayIndex_spec hit hist ⟨k,reached⟩
  have lower : time ≤ k := Nat.find_min' (replayHit_exists hit hist) (Or.inl reached)
  have eq : time = k := by
    by_contra opposite
    have early : time < k := lt_of_le_of_ne lower opposite
    change (run time).1 ∈ birth at visible
    rw [same time lower] at visible
    exact first time early visible
  change (decide (hit hist time),(run time).1) = _
  rw [eq,same k le_rfl]
  simp [reached]

private theorem schedulerFirstBirth_at_fresh_entry (slots entry n m T : ℕ) (P : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (ticks : ℕ) (mounted : InteractionState) :
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let run k := (routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes)^[k]
      (({G := G} : InteractionState),fun _ => 0)
    (run ticks).1 = mounted → mounted ∈ schedulerLiveEntry slots entry slot →
    (∀ i < ticks, (run i).1 ∉ schedulerLiveEntry slots entry slot) → (run ticks).2 slot = 0 →
    schedulerFirstBirth slots entry P n m T ε G S tapes slot = (true,mounted) := by
  dsimp only
  intro state here earliest fresh
  have observed := routedBirthState_agrees (schedulerDrawStates P) (schedulerLiveEntry slots entry slot)
    (schedulerActiveSlot slots) (fun s x => onlineStep P n m 0 T ε G false S (fun _ => x) s)
    (({G := G} : InteractionState),fun _ => 0) tapes slot ticks (by rwa [state]) earliest fresh
  exact observed.trans (congrArg (fun s => (true,s)) state)

private theorem measurable_schedulerFirstBirth (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (hS : Measurable S) (slot : Fin (slots+1)) :
    Measurable (fun tapes => schedulerFirstBirth slots entry P n m T ε G S tapes slot) := by
  exact measurable_routedBirthState _ _ (firstBirthProof_measurableSet_schedulerDrawStates P)
    (firstBirthProof_measurableSet_schedulerLiveEntry slots entry slot) _ (firstBirthProof_measurable_schedulerActiveSlot slots)
    (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
    (firstBirthProof_measurableSchedulerStep P n m 0 T ε G false S hS) _ id
    (fun j i => (measurable_pi_apply i).comp (measurable_pi_apply j)) slot

private theorem schedulerFirstBirth_replace_local (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (replacement : BucketTape) :
    schedulerFirstBirth slots entry P n m T ε G S (Function.update tapes slot replacement) slot =
    schedulerFirstBirth slots entry P n m T ε G S tapes slot := by
  unfold schedulerFirstBirth
  apply routedBirthState_replace_local

private theorem schedulerFirstBirth_at_routed_entry
    {P : OnlineProgram} {slots entry n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (earlier : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),tapes)).1
      q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot))
    (live : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks]
      (({G := G} : InteractionState),tapes)).1 ∈ schedulerLiveEntry slots entry slot) :
    schedulerFirstBirth slots entry P n m T ε G S tapes slot =
      (true,((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)).1) := by
  let initial : InteractionState := {G := G}
  let step := bernsteinRoutedStep slots P n m T ε G S
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
  let run i := counter^[i] (initial,fun _ => 0)
  have view (i : ℕ) : (step^[i] (initial,tapes)).1 = (run i).1 := by
    have initially : unreadActivationTapes tapes (fun _ => 0) = tapes := by
      funext j k
      exact congrArg (tapes j) (Nat.zero_add k)
    have reaches := firstBirthProof_routedReadRun_tape_view (schedulerDrawStates P) advance
      (schedulerActiveSlot slots) tapes initial (fun _ => 0) i
    rw [initially] at reaches
    exact congrArg Prod.fst reaches
  have fresh (i : ℕ) (fits : i ≤ ticks) : (run i).2 slot = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have earlierIndex : i < ticks := by omega
      have count := ih (by omega)
      rw [show run (i+1) = counter (run i) by simp [run,Function.iterate_succ_apply']]
      have outside : (run i).1 ∈ schedulerDrawStates P → schedulerActiveSlot slots (run i).1 ≠ slot := by
        rw [← view i]
        exact (earlier i earlierIndex).2
      by_cases drawing : (run i).1 ∈ schedulerDrawStates P
      · simpa [counter,routedReadStep,drawing,routedTapeStep,Function.update_of_ne (Ne.symm (outside drawing))] using count
      · simpa [counter,routedReadStep,drawing] using count
  refine schedulerFirstBirth_at_fresh_entry slots entry n m T P ε G S tapes slot ticks _ (view ticks).symm live ?_
    (fresh ticks le_rfl)
  intro i bound
  change (run i).1 ∉ schedulerLiveEntry slots entry slot
  rw [← view i]
  exact (earlier i bound).1

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace

private theorem AdaptiveRefresh.Main.Reduction.scheduler_first_birth_specifications :
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) (replacement : ℕ → ℝ),
    routedBirthState draw birth select advance start (Function.update tapes slot replacement) slot =
    routedBirthState draw birth select advance start tapes slot) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw birth : Set State) (drawMeas : MeasurableSet draw) (birthMeas : MeasurableSet birth)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (start : State × (Slot → ℕ)) (tapes : α → Slot → ℕ → ℝ)
    (hTape : ∀ j i, Measurable (fun x => tapes x j i)) (slot : Slot),
    Measurable (fun x => routedBirthState draw birth select advance start (tapes x) slot)) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) (k : ℕ)
    (found : ((routedReadStep draw select advance tapes)^[k] start).1 ∈ birth)
    (first : ∀ i < k, ((routedReadStep draw select advance tapes)^[i] start).1 ∉ birth)
    (fresh : ((routedReadStep draw select advance tapes)^[k] start).2 slot = 0),
    routedBirthState draw birth select advance start tapes slot =
      (true,((routedReadStep draw select advance tapes)^[k] start).1)) ∧
  (∀ (slots entry n m T : ℕ) (P : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (ticks : ℕ) (mounted : InteractionState),
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let run k := (routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes)^[k]
      (({G := G} : InteractionState),fun _ => 0)
    (run ticks).1 = mounted → mounted ∈ schedulerLiveEntry slots entry slot →
    (∀ i < ticks, (run i).1 ∉ schedulerLiveEntry slots entry slot) → (run ticks).2 slot = 0 →
    schedulerFirstBirth slots entry P n m T ε G S tapes slot = (true,mounted)) ∧
  (∀ (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (hS : Measurable S) (slot : Fin (slots+1)),
    Measurable (fun tapes => schedulerFirstBirth slots entry P n m T ε G S tapes slot)) ∧
  (∀ (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (replacement : BucketTape),
    schedulerFirstBirth slots entry P n m T ε G S (Function.update tapes slot replacement) slot =
    schedulerFirstBirth slots entry P n m T ε G S tapes slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (earlier : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),tapes)).1
      q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot))
    (live : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks]
      (({G := G} : InteractionState),tapes)).1 ∈ schedulerLiveEntry slots entry slot),
    schedulerFirstBirth slots entry P n m T ε G S tapes slot =
      (true,((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)).1)) :=
  ⟨@routedBirthState_replace_local,
    @measurable_routedBirthState,
    @routedBirthState_agrees,
    @schedulerFirstBirth_at_fresh_entry,
    @measurable_schedulerFirstBirth,
    @schedulerFirstBirth_replace_local,
    @schedulerFirstBirth_at_routed_entry⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

open MeasureTheory VehicleRoutingSurvey.Routing Classical
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace

universe decompFailure_u0_1 decompFailure_u0_2 decompFailure_u0_3 decompFailure_u0_4

private theorem decompFailureProof_measurable_outputGraph : (∀ {α : Type decompFailure_u0_1} [MeasurableSpace α] (q : α → ArithmeticState) (hq : MeasurableRAM q),
    Measurable (fun x => readOutput (q x))) :=
  scheduler_state_observation_specifications.{decompFailure_u0_1, 0, 0, 0}.1

private theorem decompFailureProof_step_frames : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let t := onlineStep P n m b T ε G dec S ω s
    t.outputs = if s.outputs.length < t.outputs.length then
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] else s.outputs) :=
  scheduler_state_observation_specifications.{0, 0, 0, 0}.2.1

universe decompFailure_u1_1 decompFailure_u1_2 decompFailure_u1_3 decompFailure_u1_4 decompFailure_u1_5 decompFailure_u1_6 decompFailure_u1_7 decompFailure_u1_8

private theorem decompFailureProof_measurable_interaction_family : (∀ {α : Type decompFailure_u1_8} [MeasurableSpace α] (P : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)) (k : ℕ),
    MeasurableOnlineState (fun x => interaction P n m b T ε G dec (S x) (ω x) k)) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, decompFailure_u1_8}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem decompFailureProof_measurable_rangeMap : (∀ {α : Type decompFailure_u1_3} {β : Type decompFailure_u1_4} [MeasurableSpace α] [TopologicalSpace β]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    [MeasurableSpace (List β)] [BorelSpace (List β)]
    (len : α → ℕ) (v : α → ℕ → β) (hl : Measurable len)
    (hv : ∀ i, Measurable (fun x => v x i)),
    Measurable fun x => (List.range (len x)).map (v x)) :=
  measurable_machine_specifications.{0, 0, decompFailure_u1_3, decompFailure_u1_4, 0, 0, 0, 0}.2.1

private theorem decompFailureProof_measurable_edgeId : (Measurable Edge.id) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1

private theorem decompFailureProof_measurable_edgeU : (Measurable Edge.u) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.1

private theorem decompFailureProof_measurable_edgeV : (Measurable Edge.v) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.1

private theorem decompFailureProof_measurable_edgeWeight : (Measurable Edge.weight) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.1

private theorem decompFailureProof_measurable_graphLength : (Measurable (List.length : Graph → ℕ)) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem decompFailureProof_measurable_graphRead : (∀ (i : ℕ),
    Measurable (fun G : Graph => G[i]?.getD ⟨0,0,0,0⟩)) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.1

private theorem decompFailureProof_measurableSet_allGraphEdges : (∀ (pred : Edge → Prop) (hp : MeasurableSet {e | pred e}),
    MeasurableSet {G : Graph | ∀ e ∈ G, pred e}) :=
  measurable_machine_specifications.{0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.1

universe decompFailure_u2_1

private theorem decompFailureProof_measurable_schedulerInducedStrategy_family : (∀ {α : Type decompFailure_u2_1} [MeasurableSpace α]
    (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : α → Fin (slots+1) → BucketTape) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (slot : Fin (slots+1)) (hist : α → History) (hHist : Measurable hist),
    Measurable (fun x => schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (tapes x) slot (hist x))) :=
  scheduler_induced_strategy_specifications.{decompFailure_u2_1}.2.2.2.2.2.2.2.1

private theorem decompFailureProof_schedulerInducedStrategy_replace_local : (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (replacement : BucketTape),
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (Function.update tapes slot replacement) slot =
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot) :=
  scheduler_induced_strategy_specifications.{0}.2.2.2.2.2.2.2.2.2

universe decompFailure_u3_1 decompFailure_u3_2 decompFailure_u3_3 decompFailure_u3_4

private theorem decompFailureProof_activationFailure_of_sections : (∀ {k : ℕ} (j : Fin (k + 1))
    (failure : Set (Fin (k + 1) → BucketTape)) (hMeas : MeasurableSet failure)
    (budget : ℝ≥0∞)
    (hSections : ∀ᵐ rest ∂activationTapeLaw k,
      continuousTapeLaw {localTape | (separateActivationTape j).symm (localTape, rest) ∈ failure} ≤
        budget),
    activationTapeLaw (k + 1) failure ≤ budget) :=
  scheduler_activation_law_specifications.{0, 0, 0, 0}.2.1

private def decompositionUnitRow (e : Edge) : Edge := {e with weight := 1}

private theorem decodeEdits_unitRows (fuel : ℕ) (rows : Graph) :
    decodeEdits fuel (rows.map decompositionUnitRow) = decodeEdits fuel rows := by
  induction fuel generalizing rows with
  | zero => cases rows <;> rfl
  | succ fuel ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      cases hid : r.id with
      | zero => simp [decodeEdits,decompositionUnitRow,hid,ih]
      | succ i =>
        cases i with
        | zero => simp [decodeEdits,decompositionUnitRow,hid,ih]
        | succ j =>
          cases j with
          | succ j => simp [decodeEdits,decompositionUnitRow,hid]
          | zero =>
            cases rs with
            | nil => simp [decodeEdits,decompositionUnitRow,hid]
            | cons dims records =>
              simp only [List.map_cons,decodeEdits,show (decompositionUnitRow r).id = 2 from hid,hid,
                show (decompositionUnitRow dims).id = dims.id by rfl,show (decompositionUnitRow dims).u = dims.u by rfl,
                List.length_map,← List.map_drop,← List.map_take,List.map_map,ih] <;> rfl

private theorem validDecomposition_unweighted {C φ : ℝ} {n m : ℕ} {G : Graph} {pieces : List ExpanderPiece}
    (valid : ValidDecomposition C φ n m G pieces) : UnweightedInput G := by
  intro e he
  obtain ⟨p,hp,ep⟩ := List.mem_flatMap.mp (valid.1.mem_iff.mpr he)
  obtain ⟨a,ha,image⟩ := List.mem_filterMap.mp ep
  have unit : a.weight = 1 := (valid.2.2.2.2 p hp).2.2.2.2.2.1 a ha
  cases hu : p.parent[a.u]? <;> simp [hu] at image
  rename_i u
  cases hv : p.parent[a.v]? <;> simp [hv] at image
  rw [← image.2]; exact unit

private def normalizeFrame (s : Snapshot) : Snapshot := ⟨s.G.map decompositionUnitRow,s.H.map decompositionUnitRow,s.work⟩

private theorem fixed_unitRows {G : Graph} (ok : UnweightedInput G) : G.map decompositionUnitRow = G := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id G)
  intro e he
  cases e
  simp [decompositionUnitRow,← ok _ he]

private theorem validDecompositionTrace_normalize (C φ : ℝ) (n m : ℕ) (pieces : List ExpanderPiece)
    (frames : List Snapshot) :
    ValidDecompositionTrace C φ n m pieces frames ↔
      (∀ f ∈ frames, UnweightedInput f.G) ∧
      ValidDecompositionTrace C φ n m pieces (frames.map normalizeFrame) := by
  induction frames generalizing pieces with
  | nil => simp [ValidDecompositionTrace]
  | cons f rest ih =>
    simp only [List.map_cons,ValidDecompositionTrace,normalizeFrame,List.length_map,decodeEdits_unitRows]
    constructor
    · rintro ⟨edits,next,decode,applyEdits,valid,tail⟩
      obtain ⟨later,ok⟩ := (ih next).mp tail
      have unit := validDecomposition_unweighted valid
      exact ⟨List.forall_mem_cons.mpr ⟨unit,later⟩,edits,next,decode,applyEdits,
        (fixed_unitRows unit).symm ▸ valid,ok⟩
    · rintro ⟨allUnit,edits,next,decode,applyEdits,valid,ok⟩
      obtain ⟨unit,later⟩ := List.forall_mem_cons.mp allUnit
      exact ⟨edits,next,decode,applyEdits,fixed_unitRows unit ▸ valid,(ih next).mpr ⟨later,ok⟩⟩

private abbrev Row := ℕ × ℕ × ℕ

private def fields (e : Edge) : Row := (e.id,e.u,e.v)

private def graphCode (G : Graph) := Encodable.encode (G.map fields)

private def unitGraph (code : ℕ) : Graph :=
  ((Encodable.decode (α := List Row) code).getD []).map fun r => ⟨r.1,r.2.1,r.2.2,1⟩

private noncomputable def unitFlag (G : Graph) : Bool := by classical exact decide (UnweightedInput G)

private abbrev FrameData := Bool × ℕ × ℕ × ℕ

private noncomputable def frameCode (f : Snapshot) :=
  Encodable.encode (α := FrameData) (unitFlag f.G,graphCode f.G,graphCode f.H,f.work)

private def unpack (c : ℕ) : FrameData := (Encodable.decode (α := FrameData) c).getD (false,0,0,0)

private def unitFrame (c : ℕ) : Snapshot :=
  ⟨unitGraph (unpack c).2.1,unitGraph (unpack c).2.2.1,(unpack c).2.2.2⟩

private theorem unitFrame_code (f : Snapshot) : unitFrame (frameCode f) = normalizeFrame f := by
  simp [unitFrame,frameCode,unpack,unitGraph,graphCode,Encodable.encodek,normalizeFrame,
    List.map_map,fields,decompositionUnitRow,Function.comp_def]

private theorem flag_code (f : Snapshot) : (unpack (frameCode f)).1 = true ↔ UnweightedInput f.G := by
  classical simp [unpack,frameCode,Encodable.encodek,unitFlag]

private theorem measurable_unitFlag : Measurable unitFlag := by
  classical
  have event : MeasurableSet {G : Graph | UnweightedInput G} :=
    decompFailureProof_measurableSet_allGraphEdges _ (measurableSet_eq_fun decompFailureProof_measurable_edgeWeight measurable_const)
  convert (measurable_const (a := true)).ite event (measurable_const (a := false)) using 1
  funext G
  by_cases ok : UnweightedInput G <;> simp [unitFlag,ok]
  exact fun G => Classical.propDecidable _

private theorem measurable_graphCode : Measurable graphCode := by
  letI : MeasurableSpace (List Row) := borel _
  haveI : BorelSpace (List Row) := ⟨rfl⟩
  have coords : Measurable fields := decompFailureProof_measurable_edgeId.prodMk (decompFailureProof_measurable_edgeU.prodMk decompFailureProof_measurable_edgeV)
  have rows := decompFailureProof_measurable_rangeMap List.length (fun (G : Graph) j => fields (G[j]?.getD ⟨0,0,0,0⟩))
    decompFailureProof_measurable_graphLength (fun j => coords.comp (decompFailureProof_measurable_graphRead j))
  have eq (G : Graph) :
      (List.range G.length).map (fun j => fields (G[j]?.getD ⟨0,0,0,0⟩)) = G.map fields := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < G.length
    · simp [hj,List.getElem?_eq_getElem hj]
    · simp [hj,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
  exact (measurable_of_countable (Encodable.encode (α := List Row))).comp (by simpa only [eq] using rows)

private theorem measurable_frame_history {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)) (k : ℕ) :
    Measurable fun x => ((interaction P n m b T ε G dec (S x) (ω x) k).outputs.map frameCode) := by
  classical
  let run := fun (j : ℕ) x => interaction P n m b T ε G dec (S x) (ω x) j
  have state (j : ℕ) : MeasurableOnlineState (run j) :=
    decompFailureProof_measurable_interaction_family P n m b T ε G dec S hS ω hω j
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let snap := fun x => (⟨(run k x).G, readOutput (run k x).machine,(run k x).work+1⟩ : Snapshot)
    have add : Measurable fun x => frameCode (snap x) := by
      apply (measurable_of_countable (Encodable.encode (α := FrameData))).comp
      exact (measurable_unitFlag.comp (state k).graph).prodMk ((measurable_graphCode.comp (state k).graph).prodMk
        ((measurable_graphCode.comp (decompFailureProof_measurable_outputGraph _ (state k).machine)).prodMk ((state k).work.add_const 1)))
    have append : Measurable fun x => (run k x).outputs.map frameCode ++ [frameCode (snap x)] :=
      (measurable_of_countable (fun p : List ℕ × ℕ => p.1 ++ [p.2])).comp (ih.prodMk add)
    have step (x : α) : (run (k+1) x).outputs = if (run k x).outputs.length < (run (k+1) x).outputs.length
        then (run k x).outputs ++ [snap x] else (run k x).outputs := by
      have r : run (k+1) x = onlineStep P n m b T ε G dec (S x) (ω x) (run k x) :=
        Function.iterate_succ_apply' _ _ _
      rw [r]
      exact decompFailureProof_step_frames P n m b T ε G dec (S x) (ω x) (run k x)
    convert append.ite (measurableSet_lt (state k).yields (state (k+1)).yields) ih using 1
    funext x
    change ((run (k+1) x).outputs.map frameCode) = _
    conv_lhs => rw [step]
    by_cases h : (run k x).outputs.length < (run (k+1) x).outputs.length <;>
      simp only [h,if_true,if_false,List.map_append,List.map_cons,List.map_nil] <;> rfl
    exact fun _ => Classical.propDecidable _

private def frameBudget (C φ : ℝ) (n m : ℕ) (first : Snapshot) (rest : List Snapshot) : Prop :=
  (first.work : ℝ) ≤ C * φ⁻¹ * (n+m+1) * logCapacity n^5 ∧
  (first.H.length : ℝ) ≤ C * φ⁻¹ * (n+m+1) * logCapacity n^5 ∧
  ∀ (j : ℕ) (o : Snapshot), (first::rest)[j]? = some o →
    (o.work : ℝ) - first.work ≤ C * φ⁻¹^3 * (j+1) * logCapacity n^7 ∧
    (((rest.take j).map fun f => f.H.length).sum : ℝ) ≤ C * φ⁻¹^3 * (j+1) * logCapacity n^7

private theorem budget_normalize (C φ : ℝ) (n m : ℕ) (first : Snapshot) (rest : List Snapshot) :
    frameBudget C φ n m first rest ↔ frameBudget C φ n m (normalizeFrame first) (rest.map normalizeFrame) := by
  have lengths (j : ℕ) : (((rest.map normalizeFrame).take j).map fun f => (f.H.length : ℝ)) =
      ((rest.take j).map fun f => (f.H.length : ℝ)) := by
    simp [← List.map_take,List.map_map,normalizeFrame,Function.comp_def]
  have firstLen : (normalizeFrame first).H.length = first.H.length := by simp [normalizeFrame]
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,firstLen.symm ▸ b,?_⟩
    intro j o atJ
    change ((first::rest).map normalizeFrame)[j]? = some o at atJ
    rw [List.getElem?_map] at atJ
    obtain ⟨orig,old,rfl⟩ := Option.map_eq_some_iff.mp atJ
    rw [lengths]
    exact h j orig old
  · rintro ⟨a,b,h⟩
    refine ⟨a,firstLen ▸ b,?_⟩
    intro j o atJ
    have hit : ((first::rest).map normalizeFrame)[j]? = some (normalizeFrame o) := by rw [List.getElem?_map,atJ]; rfl
    have found := h j _ hit
    rwa [lengths] at found

private def traceOfCodes (C φ : ℝ) (n m : ℕ) (codes : List ℕ) : Prop :=
  (∀ c ∈ codes, (unpack c).1 = true) ∧
  ValidDecompositionTrace C φ n m [] (codes.map unitFrame) ∧
  ∃ first rest, codes.map unitFrame = first::rest ∧ frameBudget C φ n m first rest

private theorem traceOfCodes_iff (C φ : ℝ) (n m : ℕ) (frames : List Snapshot) :
    traceOfCodes C φ n m (frames.map frameCode) ↔
    ∃ first rest, frames = first::rest ∧ ValidDecompositionTrace C φ n m [] frames ∧ frameBudget C φ n m first rest := by
  have norm : (frames.map frameCode).map unitFrame = frames.map normalizeFrame := by
    simp [List.map_map,Function.comp_def,unitFrame_code]
  have flags : (∀ c ∈ frames.map frameCode, (unpack c).1 = true) ↔ ∀ f ∈ frames, UnweightedInput f.G := by
    simp [flag_code]
  unfold traceOfCodes
  rw [norm,flags]
  have valid := validDecompositionTrace_normalize C φ n m [] frames
  cases frames with
  | nil => simp
  | cons f fs =>
    simp only [List.map_cons,List.cons.injEq]
    constructor
    · rintro ⟨unit,trace,_,_,⟨rfl,rfl⟩,budget⟩
      exact ⟨f,fs,⟨rfl,rfl⟩,valid.mpr ⟨unit,trace⟩,(budget_normalize C φ n m f fs).mpr budget⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,trace,budget⟩
      obtain ⟨unit,normalized⟩ := valid.mp trace
      exact ⟨unit,normalized,_,_,⟨rfl,rfl⟩,(budget_normalize C φ n m f fs).mp budget⟩

private theorem measurableSet_successfulDecomposition_family {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (C φ : ℝ) (n m T : ℕ) (G : Graph) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)) :
    MeasurableSet {x | SuccessfulDecomposition P C φ n m T G (S x) (ω x)} := by
  let run := fun k x => interaction P n m 0 T φ G false (S x) (ω x) k
  let good (k : ℕ) := {x | ((run k x).done = true ∨ ¬ UnweightedInput (run k x).G) ∧
    traceOfCodes C φ n m ((run k x).outputs.map frameCode)}
  have event : {x | SuccessfulDecomposition P C φ n m T G (S x) (ω x)} = ⋃ k, good k := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,good,traceOfCodes_iff,SuccessfulDecomposition]
    apply exists_congr
    intro k
    apply and_congr_right
    intro _
    dsimp [run]
    constructor <;> rintro ⟨first,rest,out,trace,budget⟩ <;> refine ⟨first,rest,out,trace,?_⟩
    · unfold frameBudget; rwa [← out]
    · unfold frameBudget at budget; rwa [out]
  rw [event]
  apply MeasurableSet.iUnion
  intro k
  have h := decompFailureProof_measurable_interaction_family P n m 0 T φ G false S hS ω hω k
  have valid : MeasurableSet {x : Graph | UnweightedInput x} :=
    decompFailureProof_measurableSet_allGraphEdges _ (measurableSet_eq_fun decompFailureProof_measurable_edgeWeight measurable_const)
  exact ((measurableSet_eq_fun h.done measurable_const).union (h.graph valid).compl).inter
    ((measurable_frame_history P n m 0 T φ G false S hS ω hω k)
      (MeasurableSet.of_discrete : MeasurableSet {l | traceOfCodes C φ n m l}))

private theorem measurableSet_successfulDecomposition (P : OnlineProgram) (C φ : ℝ) (n m T : ℕ)
    (G : Graph) (S : Strategy) (hS : Measurable S) :
    MeasurableSet {ω | SuccessfulDecomposition P C φ n m T G S ω} :=
  measurableSet_successfulDecomposition_family P C φ n m T G (fun _ : ℕ → ℝ => S)
    (hS.comp measurable_snd) id (fun i => measurable_pi_apply i)

private theorem separatedActivationTape_own {slots : ℕ} (slot : Fin (slots+1))
    (tape : BucketTape) (rest : Fin slots → BucketTape) :
    (separateActivationTape slot).symm (tape,rest) slot = tape := by
  simp [separateActivationTape]

private theorem separatedActivationTape_update {slots : ℕ} (slot : Fin (slots+1))
    (tape defaultTape : BucketTape) (rest : Fin slots → BucketTape) :
    (separateActivationTape slot).symm (tape,rest) =
      Function.update ((separateActivationTape slot).symm (defaultTape,rest)) slot tape := by
  apply funext
  exact (slot.forall_iff_succAbove (P := fun j => (separateActivationTape slot).symm (tape,rest) j =
    Function.update ((separateActivationTape slot).symm (defaultTape,rest)) slot tape j)).mpr
      ⟨by simp [separatedActivationTape_own],fun i => by simp [separateActivationTape]⟩

private theorem failure_of_successLowerBound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {good : Set α} {m : ℕ} {c : ℝ}
    (meas : MeasurableSet good) (lower : successLowerBound m c ≤ μ good) :
    μ goodᶜ ≤ ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c)) := by
  change ENNReal.ofReal (1-((max 2 m : ℕ) : ℝ)^(-c)) ≤ μ good at lower
  have nonneg : 0 ≤ ((max 2 m : ℕ) : ℝ)^(-c) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [ENNReal.ofReal_sub _ nonneg,ENNReal.ofReal_one] at lower
  apply ENNReal.le_of_add_le_add_left (measure_ne_top μ good)
  rw [measure_add_measure_compl meas,measure_univ]
  exact tsub_le_iff_right.mp lower

private theorem scheduler_decomposition_failure_from_family {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (C φ c : ℝ) (n m T : ℕ) (G : Graph)
    (family : (Fin (slots+1) → BucketTape) → Strategy)
    (joint : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => family p.1 p.2))
    (unchanged : ∀ tapes replacement, family (Function.update tapes slot replacement) = family tapes)
    (guarantee : ∀ S, Measurable S → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition P C φ n m T G S ω}) :
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition P C φ n m T G (family tapes) (tapes slot)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c)) := by
  let bad := {tapes | ¬ SuccessfulDecomposition P C φ n m T G (family tapes) (tapes slot)}
  have good : MeasurableSet {tapes | SuccessfulDecomposition P C φ n m T G (family tapes) (tapes slot)} :=
    measurableSet_successfulDecomposition_family P C φ n m T G family joint (fun tapes => tapes slot)
      (fun i => (measurable_pi_apply i).comp (measurable_pi_apply slot))
  apply decompFailureProof_activationFailure_of_sections slot bad good.compl
  apply Filter.Eventually.of_forall
  intro rest
  let fill tape := (separateActivationTape slot).symm (tape,rest)
  let frozen := fill (fun _ => 0)
  have own (tape : BucketTape) : fill tape slot = tape := separatedActivationTape_own slot tape rest
  have replace (tape : BucketTape) : fill tape = Function.update frozen slot tape :=
    separatedActivationTape_update slot tape (fun _ => 0) rest
  have sectionEq : {tape | fill tape ∈ bad} = {tape | SuccessfulDecomposition P C φ n m T G (family frozen) tape}ᶜ := by
    ext tape
    change (¬ SuccessfulDecomposition P C φ n m T G (family (fill tape)) (fill tape slot)) ↔ _
    rw [own,replace,unchanged] <;> rfl
  change continuousTapeLaw {tape | fill tape ∈ bad} ≤ _
  rw [sectionEq]
  have stable : Measurable (family frozen) := joint.comp (measurable_const.prodMk measurable_id)
  exact failure_of_successLowerBound (measurableSet_successfulDecomposition _ _ _ _ _ _ _ _ stable)
    (guarantee _ stable)

private theorem scheduler_decomposition_failure {slots : ℕ} (root : Fin (slots+1))
    (program decomposer : OnlineProgram) (decompCallback pieceCallback resume n m T : ℕ)
    (ε C φ c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (guarantee : ∀ A, Measurable A → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G A ω}) :
    let A tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume program n m T ε G S tapes root
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition decomposer C φ n m T G (A tapes) (tapes root)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c)) := by
  dsimp only
  refine scheduler_decomposition_failure_from_family root decomposer C φ c n m T G
    (fun tapes => schedulerInducedStrategy slots decompCallback pieceCallback resume program n m T ε G S tapes root)
    ?_ ?_ guarantee
  · exact decompFailureProof_measurable_schedulerInducedStrategy_family slots decompCallback pieceCallback resume
      program n m T ε G S hS Prod.fst
      (fun j i => (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))
      root Prod.snd measurable_snd
  · exact fun tapes replacement => decompFailureProof_schedulerInducedStrategy_replace_local slots decompCallback pieceCallback resume
      program n m T ε G S tapes root replacement

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace

private theorem AdaptiveRefresh.Main.Reduction.scheduler_decomposer_failure_specifications :
  (∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (C φ : ℝ) (n m T : ℕ) (G : Graph) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)),
    MeasurableSet {x | SuccessfulDecomposition P C φ n m T G (S x) (ω x)}) ∧
  (∀ (P : OnlineProgram) (C φ : ℝ) (n m T : ℕ)
    (G : Graph) (S : Strategy) (hS : Measurable S),
    MeasurableSet {ω | SuccessfulDecomposition P C φ n m T G S ω}) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (C φ c : ℝ) (n m T : ℕ) (G : Graph)
    (family : (Fin (slots+1) → BucketTape) → Strategy)
    (joint : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => family p.1 p.2))
    (unchanged : ∀ tapes replacement, family (Function.update tapes slot replacement) = family tapes)
    (guarantee : ∀ S, Measurable S → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition P C φ n m T G S ω}),
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition P C φ n m T G (family tapes) (tapes slot)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c))) ∧
  (∀ {slots : ℕ} (root : Fin (slots+1))
    (program decomposer : OnlineProgram) (decompCallback pieceCallback resume n m T : ℕ)
    (ε C φ c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (guarantee : ∀ A, Measurable A → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G A ω}),
    let A tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume program n m T ε G S tapes root
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition decomposer C φ n m T G (A tapes) (tapes root)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c))) :=
  ⟨@measurableSet_successfulDecomposition_family,
    @measurableSet_successfulDecomposition,
    @scheduler_decomposition_failure_from_family,
    @scheduler_decomposition_failure⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

open MeasureTheory VehicleRoutingSurvey.Routing Classical AdaptiveRefresh.Main.RAMImplementation
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace
open private unitEdgeWords sampledBirthSuccess from Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch

private theorem childFailureProof_globallyConfident_birth_additive : (∀ (K h : ℕ) (hK : 1 ≤ K) (c : ℝ) (hc : 0 ≤ c)
    (referenceAccuracy : ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c))
    (n globalM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (pos : 0 < η) (small : η < 1/2) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (horizon : T ≤ (n+G.length+2)^h) (hS : Measurable S),
    let b := capacityBits (max 2 globalM)
    let strength := K*b^2
    let B := sampledTransferBounds strength ((b : ℝ)*c)
    successLowerBound globalM c ≤ continuousTapeLaw
      {ω | AdditiveChildSuccess (sampledRefreshProgram strength) B n G.length T η G S ω}) :=
  scheduler_birth_guarantee_specifications.2.1

universe childFailure_u1_1 childFailure_u1_2 childFailure_u1_3 childFailure_u1_4 childFailure_u1_5 childFailure_u1_6 childFailure_u1_7

private theorem childFailureProof_measurable_schedulerFirstBirth : (∀ (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (hS : Measurable S) (slot : Fin (slots+1)),
    Measurable (fun tapes => schedulerFirstBirth slots entry P n m T ε G S tapes slot)) :=
  scheduler_first_birth_specifications.{0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1

private theorem childFailureProof_schedulerFirstBirth_replace_local : (∀ (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (replacement : BucketTape),
    schedulerFirstBirth slots entry P n m T ε G S (Function.update tapes slot replacement) slot =
    schedulerFirstBirth slots entry P n m T ε G S tapes slot) :=
  scheduler_first_birth_specifications.{0, 0, 0, 0, 0, 0, 0}.2.2.2.2.2.1

universe childFailure_u2_1

private theorem childFailureProof_measurable_schedulerInducedStrategy_family : (∀ {α : Type childFailure_u2_1} [MeasurableSpace α]
    (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : α → Fin (slots+1) → BucketTape) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (slot : Fin (slots+1)) (hist : α → History) (hHist : Measurable hist),
    Measurable (fun x => schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (tapes x) slot (hist x))) :=
  scheduler_induced_strategy_specifications.{childFailure_u2_1}.2.2.2.2.2.2.2.1

private theorem childFailureProof_measurable_schedulerInducedStrategy : (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)),
    Measurable (schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot)) :=
  scheduler_induced_strategy_specifications.{0}.2.2.2.2.2.2.2.2.1

private theorem childFailureProof_schedulerInducedStrategy_replace_local : (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (replacement : BucketTape),
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (Function.update tapes slot replacement) slot =
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot) :=
  scheduler_induced_strategy_specifications.{0}.2.2.2.2.2.2.2.2.2

universe childFailure_u3_1

private theorem childFailureProof_measurableSet_successful_family : (∀ {α : Type childFailure_u3_1} [MeasurableSpace α]
    (P : OnlineProgram) (B : ResourceBounds) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : α → Strategy) (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun p => ω p i))
    (accuracy : Set (Graph × Graph)) (accurate : MeasurableSet accuracy),
    MeasurableSet {x | Successful P B n m b T ε G dec (S x) (fun H H' => (H,H') ∈ accuracy) (ω x)}) :=
  scheduler_terminal_event_specifications.{childFailure_u3_1}.2.2.2.2.2.2.1

private theorem childFailureProof_measurableSet_additiveError : (∀ (n : ℕ) (bound : ℝ),
    MeasurableSet {p : Graph × Graph | opNorm (laplacian n p.2 - laplacian n p.1) ≤ bound}) :=
  scheduler_terminal_event_specifications.{0}.1

universe childFailure_u4_1 childFailure_u4_2 childFailure_u4_3 childFailure_u4_4

private theorem childFailureProof_schedulerState_measurableFields : (MeasurableOnlineState (id : InteractionState → InteractionState)) :=
  scheduler_state_observation_specifications.{0, 0, 0, 0}.2.2.2.1

universe childFailure_u5_1 childFailure_u5_2 childFailure_u5_3 childFailure_u5_4 childFailure_u5_5 childFailure_u5_6 childFailure_u5_7 childFailure_u5_8

private theorem childFailureProof_measurable_ramLookup : (∀ {α : Type childFailure_u5_1} {β : Type childFailure_u5_2} [MeasurableSpace α] [MeasurableSpace β]
    (bank : α → ℕ → β) (address : α → ℕ) (hb : ∀ i, Measurable (fun x => bank x i))
    (ha : Measurable address),
    Measurable fun x => bank x (address x)) :=
  measurable_machine_specifications.{childFailure_u5_1, childFailure_u5_2, 0, 0, 0, 0, 0, 0}.1

universe childFailure_u6_1 childFailure_u6_2

private theorem childFailureProof_ChildArray_ofFn_eq : (∀ {α : Type childFailure_u6_2} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values),
    List.ofFn (fun i : Fin len => mem (base+i.val)) = values) :=
  scheduler_child_input_specifications.{0, childFailure_u6_2}.2.2.1

private theorem schedulerBirthWords_of_arrays {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg) :
    schedulerBirthWords s = initialNatInput n m G := by
  exact childFailureProof_ChildArray_ofFn_eq ready.initN

private theorem measurable_schedulerBirthWords : Measurable schedulerBirthWords := by
  let fields := childFailureProof_schedulerState_measurableFields.machine
  have fixed (count : ℕ) : Measurable (fun s : InteractionState =>
      List.ofFn (fun i : Fin count => s.machine.nm (s.machine.nr 17+i.val))) := by
    have each (i : Fin count) : Measurable (fun s : InteractionState => s.machine.nm (s.machine.nr 17+i.val)) :=
      childFailureProof_measurable_ramLookup (fun s : InteractionState => s.machine.nm) (fun s => s.machine.nr 17+i.val)
        fields.nm ((fields.nr 17).add_const i.val)
    exact (measurable_of_countable (List.ofFn : (Fin count → ℕ) → List ℕ)).comp (measurable_pi_iff.mpr each)
  have read : Measurable (fun p : ℕ × InteractionState =>
      List.ofFn (fun i : Fin p.1 => p.2.machine.nm (p.2.machine.nr 17+i.val))) :=
    measurable_from_prod_countable_right fixed
  exact read.comp ((fields.nr 21).prodMk measurable_id)

private theorem unitEdgeWords_input (G : Graph) (unit : UnweightedInput G) :
    unitEdgeWords (G.flatMap fun e => [e.id,e.u,e.v]) = G := by
  induction G with
  | nil => rfl
  | cons edge rest ih =>
    have head : edge.weight = 1 := unit edge (by simp)
    have tail : UnweightedInput rest := fun v hv => unit v (List.mem_cons_of_mem _ hv)
    cases edge with
    | mk id u v w =>
      change w = 1 at head
      simp [unitEdgeWords,ih tail,head]

private theorem schedulerBirthGraph_of_arrays {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg) (unit : UnweightedInput G) :
    (schedulerBirthWords s).headD 0 = n ∧ schedulerBirthGraph (schedulerBirthWords s) = G := by
  rw [schedulerBirthWords_of_arrays ready]
  simp [schedulerBirthGraph,initialNatInput,unitEdgeWords_input G unit]

private theorem unitEdgeWords_unit : ∀ words, UnweightedInput (unitEdgeWords words)
  | [] | [_] | [_,_] => by simp [unitEdgeWords,UnweightedInput]
  | _::_::_::more => by
    intro edge mem
    simp only [unitEdgeWords,List.mem_cons] at mem
    rcases mem with rfl|inside
    · rfl
    · exact unitEdgeWords_unit more _ inside

private theorem schedulerBirthGraph_unit (words : List ℕ) : UnweightedInput (schedulerBirthGraph words) :=
  unitEdgeWords_unit (words.drop 3)

private theorem schedulerBirthFailure.success_at_entry {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ)
    (confidence η : ℝ) (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (response : (Fin (slots+1) → BucketTape) → Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (n m : ℕ) (G : Graph) (input : ChildInputArrays s.machine n m η G ([],[]))
    (seen : birth tapes = (true,schedulerBirthWords s)) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (good : tapes ∉ schedulerBirthFailure slot K globalM confidence η birth response) :
    let bits := capacityBits (max 2 globalM)
    let strength := K*bits^2
    Successful (sampledRefreshProgram strength) (sampledTransferBounds strength ((bits : ℝ)*confidence))
      n G.length 0 G.length η G true (response tapes)
      (fun live output => opNorm (laplacian n output-laplacian n live) ≤ η*initialMaxDegree n G) (tapes slot) := by
  obtain ⟨labels,edges⟩ := schedulerBirthGraph_of_arrays input unit
  unfold schedulerBirthFailure at good
  simp only [Set.mem_setOf_eq,seen,Prod.fst,Prod.snd,labels,edges,true_and] at good
  have success : sampledBirthSuccess K globalM confidence η (schedulerBirthWords s) (response tapes) (tapes slot) :=
    not_not.mp (fun failed => good ⟨valid,failed⟩)
  unfold sampledBirthSuccess at success
  dsimp only at success
  rw [labels,edges] at success
  exact success

private theorem measurableSet_schedulerBirthFailure {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ)
    (confidence η : ℝ) (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ) (birthMeas : Measurable birth)
    (response : (Fin (slots+1) → BucketTape) → Strategy)
    (responseMeas : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => response p.1 p.2)) :
    MeasurableSet (schedulerBirthFailure slot K globalM confidence η birth response) := by
  let bad (words : List ℕ) := {tapes | (birth tapes).1 = true ∧ (birth tapes).2 = words ∧
    ValidGraph (words.headD 0) (schedulerBirthGraph words) ∧
    ¬ sampledBirthSuccess K globalM confidence η words (response tapes) (tapes slot)}
  have form : schedulerBirthFailure slot K globalM confidence η birth response = ⋃ w, bad w := by
    ext tapes
    simp [schedulerBirthFailure,bad]
  rw [form]
  apply MeasurableSet.iUnion
  intro words
  have good : MeasurableSet {tapes | sampledBirthSuccess K globalM confidence η words (response tapes) (tapes slot)} := by
    unfold sampledBirthSuccess
    exact childFailureProof_measurableSet_successful_family _ _ _ _ _ _ _ _ true response responseMeas (fun t => t slot)
      (fun i => (measurable_pi_apply i).comp (measurable_pi_apply slot)) _ (childFailureProof_measurableSet_additiveError _ _)
  exact (measurableSet_eq_fun (measurable_fst.comp birthMeas) measurable_const).inter
    ((measurableSet_eq_fun (measurable_snd.comp birthMeas) measurable_const).inter
      ((MeasurableSet.const _).inter good.compl))







private theorem schedulerBirthFailure_sections {slots : ℕ} (slot : Fin (slots+1))
    (K globalM : ℕ) (strength : 1 ≤ K) (confidence η : ℝ)
    (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
      0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^1 → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T ε G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ ε * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m confidence))
    (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (birthStable : ∀ tapes replacement, birth (Function.update tapes slot replacement) = birth tapes)
    (response : (Fin (slots+1) → BucketTape) → Strategy)
    (responseMeas : ∀ tapes, Measurable (response tapes))
    (responseStable : ∀ tapes replacement, response (Function.update tapes slot replacement) = response tapes) :
    ∀ rest, continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈
      schedulerBirthFailure slot K globalM confidence η birth response} ≤
      ENNReal.ofReal (((max 2 globalM : ℕ) : ℝ)^(-confidence)) := by
  classical
  intro rest
  let fill tape := (separateActivationTape slot).symm (tape,rest)
  let frozen := fill (fun _ => 0)
  let words := (birth frozen).2
  let n := words.headD 0
  let G := schedulerBirthGraph words
  let bad := {tape | fill tape ∈ schedulerBirthFailure slot K globalM confidence η birth response}
  let good := {tape | sampledBirthSuccess K globalM confidence η words (response frozen) tape}
  have frozenFacts (tape : BucketTape) (hit : tape ∈ bad) : ValidGraph n G ∧ tape ∉ good := by
    change (birth (fill tape)).1 = true ∧ ValidGraph ((birth (fill tape)).2.headD 0)
      (schedulerBirthGraph (birth (fill tape)).2) ∧
      ¬ sampledBirthSuccess K globalM confidence η (birth (fill tape)).2 (response (fill tape)) (fill tape slot) at hit
    have own : fill tape slot = tape := separatedActivationTape_own slot tape rest
    have replace : fill tape = Function.update frozen slot tape :=
      separatedActivationTape_update slot tape (fun _ => 0) rest
    rw [own,replace,birthStable,responseStable] at hit
    exact hit.2
  by_cases valid : ValidGraph n G
  · have prob := childFailureProof_globallyConfident_birth_additive K 1 strength confidence hc referenceAccuracy
      n globalM G.length η G (response frozen) pos small valid (schedulerBirthGraph_unit words)
      (by simp <;> omega) (responseMeas frozen)
    have lower : successLowerBound globalM confidence ≤ continuousTapeLaw good := prob
    have goodMeas : MeasurableSet good := by
      unfold good sampledBirthSuccess
      exact childFailureProof_measurableSet_successful_family _ _ _ _ _ _ _ _ true (fun _ : BucketTape => response frozen)
        ((responseMeas frozen).comp measurable_snd) id (fun i => measurable_pi_apply i) _
        (childFailureProof_measurableSet_additiveError _ _)
    exact (measure_mono (fun tape hit => (frozenFacts tape hit).2)).trans (failure_of_successLowerBound goodMeas lower)
  · have none : bad = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr (fun tape hit => valid (frozenFacts tape hit).1)
    change continuousTapeLaw bad ≤ _
    rw [none,measure_empty]
    exact bot_le

private theorem scheduler_induced_birth_failure {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (entry decompCallback pieceCallback resume K n m T : ℕ)
    (ε confidence η : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (strength : 1 ≤ K) (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (A : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable A →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H A (fun live output =>
        opNorm (laplacian cn output - laplacian cn live) ≤ δ * initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm confidence)) :
    let birth tapes := let observed := schedulerFirstBirth slots entry P n m T ε G S tapes slot
      (observed.1,schedulerBirthWords observed.2)
    let response tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot
    let failure := schedulerBirthFailure slot K m confidence η birth response
    MeasurableSet failure ∧ (∀ rest,
      continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈ failure} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-confidence))) := by
  let observed tapes := schedulerFirstBirth slots entry P n m T ε G S tapes slot
  let birth tapes := ((observed tapes).1,schedulerBirthWords (observed tapes).2)
  let response tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot
  have measurableBirth : Measurable birth := by
    have h := childFailureProof_measurable_schedulerFirstBirth slots entry P n m T ε G S hS slot
    exact (measurable_fst.comp h).prodMk (measurable_schedulerBirthWords.comp (measurable_snd.comp h))
  have measurableResponse : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => response p.1 p.2) :=
    childFailureProof_measurable_schedulerInducedStrategy_family slots decompCallback pieceCallback resume P n m T ε G S hS
      Prod.fst (fun j i => (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))
      slot Prod.snd measurable_snd
  refine ⟨measurableSet_schedulerBirthFailure slot K m confidence η birth measurableBirth response measurableResponse,
    schedulerBirthFailure_sections slot K m strength confidence η hc pos small referenceAccuracy birth ?_ response ?_ ?_⟩
  · intro tapes replacement
    simp only [birth,observed,childFailureProof_schedulerFirstBirth_replace_local]
  · intro tapes
    exact childFailureProof_measurable_schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S hS tapes slot
  · exact fun tapes replacement => childFailureProof_schedulerInducedStrategy_replace_local slots decompCallback pieceCallback resume
      P n m T ε G S tapes slot replacement

private theorem bernsteinChildBad_sampler_at_birth (slots entry decompCallback pieceCallback resume K n m T : ℕ)
    (P : OnlineProgram) (ε confidence η : ℝ) (G : Graph) (S : Strategy) (slot : Fin (slots+1))
    (tapes : Fin (slots+1) → BucketTape) (mounted : InteractionState) (labels : ℕ) (birth : Graph)
    (first : schedulerFirstBirth slots entry P n m T ε G S tapes slot = (true,mounted))
    (input : ChildInputArrays mounted.machine labels birth.length η birth ([],[]))
    (valid : ValidGraph labels birth) (unit : UnweightedInput birth)
    (good : tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P ε confidence η G S slot) :
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (sampledRefreshProgram strength) (sampledTransferBounds strength ((bits : ℝ)*confidence))
      labels birth.length 0 birth.length η birth true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot)
      (fun live output => opNorm (laplacian labels output-laplacian labels live) ≤ η*initialMaxDegree labels birth)
      (tapes slot) := by
  exact schedulerBirthFailure.success_at_entry slot K m confidence η _ _ tapes mounted labels birth.length birth input
    (by rw [first]) valid unit good

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace

private theorem AdaptiveRefresh.Main.Reduction.scheduler_child_failure_specifications :
  (∀ {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg),
    schedulerBirthWords s = initialNatInput n m G) ∧
  (Measurable schedulerBirthWords) ∧
  (∀ {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg) (unit : UnweightedInput G),
    (schedulerBirthWords s).headD 0 = n ∧ schedulerBirthGraph (schedulerBirthWords s) = G) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ)
    (confidence η : ℝ) (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (response : (Fin (slots+1) → BucketTape) → Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (n m : ℕ) (G : Graph) (input : ChildInputArrays s.machine n m η G ([],[]))
    (seen : birth tapes = (true,schedulerBirthWords s)) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (good : tapes ∉ schedulerBirthFailure slot K globalM confidence η birth response),
    let bits := capacityBits (max 2 globalM)
    let strength := K*bits^2
    Successful (sampledRefreshProgram strength) (sampledTransferBounds strength ((bits : ℝ)*confidence))
      n G.length 0 G.length η G true (response tapes)
      (fun live output => opNorm (laplacian n output-laplacian n live) ≤ η*initialMaxDegree n G) (tapes slot)) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ)
    (confidence η : ℝ) (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ) (birthMeas : Measurable birth)
    (response : (Fin (slots+1) → BucketTape) → Strategy)
    (responseMeas : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => response p.1 p.2)),
    MeasurableSet (schedulerBirthFailure slot K globalM confidence η birth response)) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (K globalM : ℕ) (strength : 1 ≤ K) (confidence η : ℝ)
    (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
      0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^1 → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T ε G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ ε * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m confidence))
    (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (birthStable : ∀ tapes replacement, birth (Function.update tapes slot replacement) = birth tapes)
    (response : (Fin (slots+1) → BucketTape) → Strategy)
    (responseMeas : ∀ tapes, Measurable (response tapes))
    (responseStable : ∀ tapes replacement, response (Function.update tapes slot replacement) = response tapes),
    ∀ rest, continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈
      schedulerBirthFailure slot K globalM confidence η birth response} ≤
      ENNReal.ofReal (((max 2 globalM : ℕ) : ℝ)^(-confidence))) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (entry decompCallback pieceCallback resume K n m T : ℕ)
    (ε confidence η : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (strength : 1 ≤ K) (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (A : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable A →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H A (fun live output =>
        opNorm (laplacian cn output - laplacian cn live) ≤ δ * initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm confidence)),
    let birth tapes := let observed := schedulerFirstBirth slots entry P n m T ε G S tapes slot
      (observed.1,schedulerBirthWords observed.2)
    let response tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot
    let failure := schedulerBirthFailure slot K m confidence η birth response
    MeasurableSet failure ∧ (∀ rest,
      continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈ failure} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-confidence)))) ∧
  (∀ (slots entry decompCallback pieceCallback resume K n m T : ℕ)
    (P : OnlineProgram) (ε confidence η : ℝ) (G : Graph) (S : Strategy) (slot : Fin (slots+1))
    (tapes : Fin (slots+1) → BucketTape) (mounted : InteractionState) (labels : ℕ) (birth : Graph)
    (first : schedulerFirstBirth slots entry P n m T ε G S tapes slot = (true,mounted))
    (input : ChildInputArrays mounted.machine labels birth.length η birth ([],[]))
    (valid : ValidGraph labels birth) (unit : UnweightedInput birth)
    (good : tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P ε confidence η G S slot),
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (sampledRefreshProgram strength) (sampledTransferBounds strength ((bits : ℝ)*confidence))
      labels birth.length 0 birth.length η birth true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot)
      (fun live output => opNorm (laplacian labels output-laplacian labels live) ≤ η*initialMaxDegree labels birth)
      (tapes slot)) :=
  ⟨@schedulerBirthWords_of_arrays,
    @measurable_schedulerBirthWords,
    @schedulerBirthGraph_of_arrays,
    @schedulerBirthFailure.success_at_entry,
    @measurableSet_schedulerBirthFailure,
    @schedulerBirthFailure_sections,
    @scheduler_induced_birth_failure,
    @bernsteinChildBad_sampler_at_birth⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open MeasureTheory VehicleRoutingSurvey.Routing Classical
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1

private theorem BernsteinFramePath.reaches_terminal : (∀ {slots : ℕ} {P : OnlineProgram} {B : ResourceBounds}
    {C φ ε A : ℝ} {n m T : ℕ} {G : Graph} {S : Strategy} {tapes : Fin (slots+1) → BucketTape}
    (path : BernsteinFramePath slots P B C φ ε A n m T G S tapes)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε),
    ∃ ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)).1 ∈
      schedulerTerminalEvent B n m ε) :=
  scheduler_dense_timeline_specifications.{0}.2.2.2.1

universe bundle_u2 bundle_u3 bundle_u4

private theorem runProbability_activationTapeLaw_ae_unit : (∀ (k : ℕ),
    ∀ᵐ tapes ∂activationTapeLaw k, ∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.1

private theorem runProbability_scheduler_induced_birth_failure : (∀ {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (entry decompCallback pieceCallback resume K n m T : ℕ)
    (ε confidence η : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (strength : 1 ≤ K) (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (A : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable A →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H A (fun live output =>
        opNorm (laplacian cn output - laplacian cn live) ≤ δ * initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm confidence)),
    let birth tapes := let observed := schedulerFirstBirth slots entry P n m T ε G S tapes slot
      (observed.1,schedulerBirthWords observed.2)
    let response tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot
    let failure := schedulerBirthFailure slot K m confidence η birth response
    MeasurableSet failure ∧ (∀ rest,
      continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈ failure} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-confidence)))) :=
  scheduler_child_failure_specifications.2.2.2.2.2.2.1


private theorem runProbability_scheduler_decomposition_failure : (∀ {slots : ℕ} (root : Fin (slots+1))
    (program decomposer : OnlineProgram) (decompCallback pieceCallback resume n m T : ℕ)
    (ε C φ c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (guarantee : ∀ A, Measurable A → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G A ω}),
    let A tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume program n m T ε G S tapes root
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition decomposer C φ n m T G (A tapes) (tapes root)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c))) :=
  scheduler_decomposer_failure_specifications.{0}.2.2.2

private noncomputable def BernsteinScheduledRun.of_checkpoints {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {ε c : ℝ} {G : Graph} {S : Strategy} (slots exponent : ℕ)
    (activation : slots+1 ≤ (max 2 m)^exponent)
    (badDecomposition : Set (Fin (slots+1) → BucketTape)) (badChild : Fin (slots+1) → Set (Fin (slots+1) → BucketTape))
    (decomposition : activationTapeLaw (slots+1) badDecomposition ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))))
    (childMeas : ∀ slot, MeasurableSet (badChild slot))
    (childBound : ∀ slot, ∀ᵐ rest ∂activationTapeLaw slots,
      continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈ badChild slot} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(exponent : ℝ)))))
    (C φ A : ℝ) (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (path : ∀ tapes, tapes ∉ badDecomposition → (∀ slot, tapes ∉ badChild slot) →
      Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) : BernsteinScheduledRun P B n m T ε c G S where
  slots := slots
  exponent := exponent
  activationBound := activation
  badDecomposition := badDecomposition
  badChild := badChild
  measurableChild := childMeas
  decompositionBound := decomposition
  childSections := childBound
  checkpointPath := fun tapes decomp child =>
    let ⟨checkpoints⟩ := path tapes decomp child
    checkpoints.reaches_terminal hC hφ hε hA size

private noncomputable def BernsteinScheduledRun.of_concrete_failures (P decomposer : OnlineProgram) (B : ResourceBounds)
    (slots exponent entry decompCallback pieceCallback resume K n m T : ℕ) (root : Fin (slots+1))
    (ε c C φ η A : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (activation : slots+1 ≤ (max 2 m)^exponent) (strength : 1 ≤ K) (hc : 0 ≤ c)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hη : 0 < η) (small : η < 1/2) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (guarantee : ∀ D, Measurable D → successLowerBound m (c+1) ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G D ω})
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (D : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable D →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H D (fun live output =>
        opNorm (laplacian cn output-laplacian cn live) ≤ δ*initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm (c+1+(exponent : ℝ))))
    (path : ∀ tapes, (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
      SuccessfulDecomposition decomposer C φ n m T G
        (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes root) (tapes root) →
      (∀ slot, tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P
        ε (c+1+(exponent : ℝ)) η G S slot) →
      Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) : BernsteinScheduledRun P B n m T ε c G S := by
  classical
  let decomp := {tapes | ¬ SuccessfulDecomposition decomposer C φ n m T G
    (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes root) (tapes root)}
  let outside : Set (Fin (slots+1) → BucketTape) := {tapes | ¬ ∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1}
  let child := bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P ε (c+1+(exponent : ℝ)) η G S
  have rootBound := runProbability_scheduler_decomposition_failure root P decomposer decompCallback pieceCallback resume n m T
    ε C φ (c+1) G S hS guarantee
  have childEvent (slot : Fin (slots+1)) := runProbability_scheduler_induced_birth_failure slot P entry decompCallback pieceCallback
    resume K n m T ε (c+1+(exponent : ℝ)) η G S hS strength (by positivity) hη small referenceAccuracy
  have support : activationTapeLaw (slots+1) outside = 0 := by
    simpa only [outside] using ae_iff.mp (runProbability_activationTapeLaw_ae_unit (slots+1))
  have combined : activationTapeLaw (slots+1) (decomp ∪ outside) ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1))) := by
    refine (measure_union_le _ _).trans ?_
    rw [support,add_zero]
    exact rootBound
  refine BernsteinScheduledRun.of_checkpoints slots exponent activation (decomp ∪ outside) child combined
    (fun slot => (childEvent slot).1) (fun slot => Filter.Eventually.of_forall (childEvent slot).2)
    C φ A hC hφ hε hA size ?_
  intro tapes hdecomp hchild
  exact path tapes (not_not.mp (fun bad => hdecomp (Or.inr bad))) (not_not.mp (fun bad => hdecomp (Or.inl bad))) hchild

private theorem runOfConcreteFailures (P decomposer : OnlineProgram) (B : ResourceBounds)
    (slots exponent entry decompCallback pieceCallback resume K n m T : ℕ) (root : Fin (slots+1))
    (ε c C φ η A : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (activation : slots+1 ≤ (max 2 m)^exponent) (strength : 1 ≤ K) (hc : 0 ≤ c)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hη : 0 < η) (small : η < 1/2) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (guarantee : ∀ D, Measurable D → successLowerBound m (c+1) ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G D ω})
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (D : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable D →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H D (fun live output =>
        opNorm (laplacian cn output-laplacian cn live) ≤ δ*initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm (c+1+(exponent : ℝ))))
    (path : ∀ tapes, (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
      SuccessfulDecomposition decomposer C φ n m T G
        (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes root) (tapes root) →
      (∀ slot, tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P
        ε (c+1+(exponent : ℝ)) η G S slot) →
      Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) :
    Nonempty (BernsteinScheduledRun P B n m T ε c G S) := by
  exact ⟨BernsteinScheduledRun.of_concrete_failures P decomposer B
    slots exponent entry decompCallback pieceCallback resume K n m T root ε c C φ η A G S hS
    activation strength hc hC hφ hε hη small hA size guarantee referenceAccuracy path⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_run_of_concrete_failures :
  ∀ (P decomposer : OnlineProgram) (B : ResourceBounds)
    (slots exponent entry decompCallback pieceCallback resume K n m T : ℕ) (root : Fin (slots+1))
    (ε c C φ η A : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (activation : slots+1 ≤ (max 2 m)^exponent) (strength : 1 ≤ K) (hc : 0 ≤ c)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hη : 0 < η) (small : η < 1/2) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (guarantee : ∀ D, Measurable D → successLowerBound m (c+1) ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G D ω})
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (D : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable D →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H D (fun live output =>
        opNorm (laplacian cn output-laplacian cn live) ≤ δ*initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm (c+1+(exponent : ℝ))))
    (path : ∀ tapes, (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
      SuccessfulDecomposition decomposer C φ n m T G
        (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes root) (tapes root) →
      (∀ slot, tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P
        ε (c+1+(exponent : ℝ)) η G S slot) →
      Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)),
    Nonempty (BernsteinScheduledRun P B n m T ε c G S) := @runOfConcreteFailures
end

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open VehicleRoutingSurvey.Routing
open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
open scoped ENNReal
open MeasureTheory Classical
open MeasureTheory Filter Classical
open scoped Topology
attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace
open MeasureTheory VehicleRoutingSurvey.Routing Classical
open MeasureTheory VehicleRoutingSurvey.Routing Classical AdaptiveRefresh.Main.RAMImplementation

theorem solution :
  ((∀ {P : OnlineProgram} {slots n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {a b : ℕ} {forbidden : List ℕ}
    (first : BernsteinQuiet P slots n m T ε G S start a forbidden)
    (second : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[a] start) b forbidden),
    BernsteinQuiet P slots n m T ε G S start (a+b) forbidden) ∧
  (∀ (pre code post : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (ticks : ℕ) (forbidden : List ℕ)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨ pre.length+code.length ≤ pc),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    let P := pre++code++post
    endpoint.done = false → endpoint.machine.halted = false → endpoint.history.2.2 = s.history.2.2 →
      BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread)) ∧
  (∀ (P : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (closed : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.history.2.2 = s.history.2.2),
    ∀ i ≤ ticks,
      (bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread) =
      ((onlineStep P n m 0 T ε G false S ω)^[i] s,unread)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden),
    ∀ i < ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 ∉ schedulerDrawStates P) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ∀ i ≤ ticks, (bernsteinRoutedStep slots P n m T ε G S)^[i] start =
      ((onlineStep P n m 0 T ε G false S ω)^[i] start.1,start.2)) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] start.1).history.2.2 = start.1.history.2.2) ∧
  (∀ {P : OnlineProgram} {slots n m T atTime ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s next : BernsteinRoutedState slots}
    (prior : BernsteinCheckpointTime P slots n m T ε G S full atTime s)
    (steps : (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s = next),
    BernsteinCheckpointTime P slots n m T ε G S full (ticks+atTime) next) ∧
  (∀ {P : OnlineProgram} {slots n m T atTime : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s : BernsteinRoutedState slots}
    (exit : BernsteinCheckpointTime P slots n m T ε G S full atTime s) (leave : ℕ),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let before := step^[leave] s
    BernsteinCheckpointTime P slots n m T ε G S full (leave+atTime+1) (step before))) ∧
  ((∀ (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy)
    (hK : 1 ≤ K) (hη : 0 < η) (hu : η < 1 / 2) (hg : ValidGraph n G)
    (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1) (hS : Measurable S),
    ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
      (∀ live H, H.Perm live → Q live H) →
      (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
      continuousTapeLaw
        (Successful (RAMImplementation.sampledRefreshProgram K)
          (RAMImplementation.sampledTransferBounds K c) n m 0 T η G true S Q)ᶜ ≤
        continuousTapeLaw (budgetReferenceGood K n m T η G S' Q)ᶜ +
          ENNReal.ofReal (budgetFailureHalf m c)) ∧
  (∀ (K h : ℕ) (hK : 1 ≤ K) (c : ℝ) (hc : 0 ≤ c)
    (referenceAccuracy : ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c))
    (n globalM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (pos : 0 < η) (small : η < 1/2) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (horizon : T ≤ (n+G.length+2)^h) (hS : Measurable S),
    let b := capacityBits (max 2 globalM)
    let strength := K*b^2
    let B := RAMImplementation.sampledTransferBounds strength ((b : ℝ)*c)
    successLowerBound globalM c ≤ continuousTapeLaw
      {ω | AdditiveChildSuccess (RAMImplementation.sampledRefreshProgram strength) B n G.length T η G S ω}) ∧
  (∀ (K d : ℕ) (c : ℝ),
    ∃ Csize Cwork : ℝ, 0 < Csize ∧ 0 < Cwork ∧
      ∀ n globalM birthM j : ℕ, max 2 birthM ≤ (max 2 globalM)^d →
        ∀ η : ℝ, 0 < η →
        let b := capacityBits (max 2 globalM)
        let B := RAMImplementation.sampledTransferBounds (K*b^2) ((b : ℝ)*c)
        sizeBudget B n birthM η ≤ Csize*n*logCapacity globalM^4*η⁻¹^2 ∧
        initBudget B n birthM η ≤ Cwork*(n+birthM+1)*logCapacity globalM^8*η⁻¹^4 ∧
        updateBudget B birthM j η ≤ Cwork*(j+1)*logCapacity globalM^8*η⁻¹^4)) ∧
  ((∀ {State : Type*} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ),
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let u := monitor^[ticks] ((s,yields),seen)
    (u.1.1,u.2) = actual^[ticks] (s,seen)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    let q := monitor^[ticks] ((s,yields),seen)
    routed^[ticks] (s,unreadActivationTapes tapes seen) = (q.1.1,unreadActivationTapes tapes q.2)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let u i := monitor^[i] ((s,yields),seen)
    let visits := (List.range ticks).countP fun i => @decide
      ((u i).1.1 ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots (u i).1.1 = slot)
      (Classical.propDecidable _)
    (u ticks).1.2 slot = yields slot+visits) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)) (ticks : ℕ)
    (visit : Option ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    (∀ i < ticks, let q := (actual^[i] (s,seen)).1
      (q ∈ schedulerPauseEvent decomposition piece ∧ schedulerActiveSlot slots q = slot) ↔ visit = some i) →
    ((monitor^[ticks] ((s,yields),seen)).1.2 slot) =
      yields slot+(if ∃ i < ticks, visit = some i then 1 else 0)) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) full
    (∀ i < ticks, let q := (routed^[i] (s,unreadActivationTapes full seen)).1
      q.machine.pc ≠ decomposition ∧ q.machine.pc ≠ piece) →
    (monitor^[ticks] ((s,yields),seen)).1.2 = yields) ∧
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (initial : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    Monotone (fun time => ((monitor^[time]) ((initial,yields),seen)).1.2 slot)) ∧
  (∀ (slots decomposition piece resume : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (callback delivery boundary : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let state time := monitor^[time] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
    (state callback).1.2 slot < (state boundary).1.2 slot →
    (∀ i, callback < i → i < delivery → (state i).1.1 ∉ schedulerLiveEntry slots resume slot) →
    ∀ i < delivery, (state i).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state i).1.2 slot ≠ (state boundary).1.2 slot)) ∧
  ((∀ {State Slot : Type*} [DecidableEq Slot]
    (draw : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (old new : Slot → ℕ → ℝ) (s : State × (Slot → ℕ)) (k : ℕ),
    (∀ j i, i < ((routedReadStep draw select advance old)^[k] s).2 j → old j i = new j i) →
    (routedReadStep draw select advance new)^[k] s = (routedReadStep draw select advance old)^[k] s) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (ticks : ℕ) (slot : Slot) (fresh : ((routedReadStep draw select advance tapes)^[ticks] start).2 slot = 0)
    (replacement : ℕ → ℝ),
    (routedReadStep draw select advance (Function.update tapes slot replacement))^[ticks] start =
      (routedReadStep draw select advance tapes)^[ticks] start) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot] [Countable Slot]
    [MeasurableSingletonClass Slot]
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (t : ℕ),
    Measurable (fun x => (routedTapeStep select advance (tapes x))^[t] (start x))) ∧
  (∀ {α State Slot : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [DecidableEq Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw : Set State) (hDraw : MeasurableSet draw)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ slot i, Measurable (fun x => tapes x slot i))
    (start : α → State × (Slot → ℕ)) (hStart : Measurable start) (k : ℕ),
    Measurable (fun x => (routedReadStep draw select advance (tapes x))^[k] (start x))) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α]
    [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : α → Slot → ℕ → ℝ) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (start : State × (Slot → ℕ)) (hist : α → History) (hHist : Measurable hist)
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload),
    Measurable (fun x => replayedChildResponse draw arrivals select advance (tapes x)
      start slot available ordinal payload (hist x))) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] [MeasurableSpace State] [MeasurableSpace Slot]
    [Countable Slot] [MeasurableSingletonClass Slot]
    (draw arrivals : Set State) (hDraw : MeasurableSet draw) (hArrival : MeasurableSet arrivals)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (hAvailable : Measurable available)
    (ordinal : State → ℕ) (hOrdinal : Measurable ordinal)
    (payload : State → EncodedUpdate) (hPayload : Measurable payload),
    Measurable (replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload)) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate) (through : ℕ)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : let q := (routedReadStep draw select advance tapes)^[through] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k ≤ through, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg),
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot) (advance : State → ℝ → State)
    (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot)
    (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (h : History) (msg : EncodedUpdate)
    (visible : ∀ i < available h, tapes slot i = replayTape h i)
    (hit : ∃ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals ∧ ordinal q.1 = childYieldCount h ∧ q.2 slot ≤ available h)
    (determined : ∀ k, let q := (routedReadStep draw select advance tapes)^[k] start
      q.1 ∈ arrivals → ordinal q.1 = childYieldCount h → payload q.1 = msg),
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload h = msg) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw arrivals : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ))
    (slot : Slot) (available : History → ℕ) (ordinal : State → ℕ) (payload : State → EncodedUpdate)
    (replacement : ℕ → ℝ),
    replayedChildResponse draw arrivals select advance (Function.update tapes slot replacement)
      start slot available ordinal payload =
    replayedChildResponse draw arrivals select advance tapes start slot available ordinal payload) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (tapes : Slot → ℕ → ℝ) (start : State × (Slot → ℕ)) (slot : Slot),
    Monotone (fun i => ((routedReadStep draw select advance tapes)^[i] start).2 slot)) ∧
  (Measurable (fun h : History => h.2.2.length)) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (isHit : α → History → ℕ → Prop) (hist : α → History)
    (meas : ∀ k, MeasurableSet {x | isHit x (hist x) k}),
    Measurable (fun x => replayIndex (isHit x) (hist x)))) ∧
  ((∀ (P : OnlineProgram),
    MeasurableSet (schedulerDrawStates P)) ∧
  (∀ (slots : ℕ),
    Measurable (schedulerActiveSlot slots)) ∧
  (Measurable schedulerEncodedMessage) ∧
  (∀ {s : InteractionState} {n m : ℕ} {η : ℝ}
    {G : Graph} {msg : EncodedUpdate} (arrays : ChildInputArrays s.machine n m η G msg)
    (shape : msg.1.length = 2 ∧ msg.2 = [] ∨ msg.1.length = 4 ∧ msg.2.length = 1),
    schedulerEncodedMessage s = msg) ∧
  (∀ (slots entry : ℕ) (slot : Fin (slots+1)),
    MeasurableSet (schedulerLiveEntry slots entry slot)) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (history : History) (msg : EncodedUpdate)
    (through : ℕ)
    (observed : ∀ i < history.2.2.length, tapes slot i = replayTape history i),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let run := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let state k := run^[k] ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
    (state through).1.1 ∈ schedulerLiveEntry slots resume slot →
    (state through).1.2 slot = childYieldCount history → (state through).2 slot ≤ history.2.2.length →
    (∀ k ≤ through, (state k).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state k).1.2 slot = childYieldCount history → schedulerEncodedMessage (state k).1.1 = msg) →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (history : History) (msg : EncodedUpdate)
    (observed : ∀ i < history.2.2.length, tapes slot i = replayTape history i)
    (hit : ∃ k,
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let state := (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
        (monitorScheduler slots decomposition piece advance) tapes)^[k]
        ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
      state.1.1 ∈ schedulerLiveEntry slots resume slot ∧ state.1.2 slot = childYieldCount history ∧
        state.2 slot ≤ history.2.2.length)
    (same : ∀ k,
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let state := (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
        (monitorScheduler slots decomposition piece advance) tapes)^[k]
        ((({G := G} : InteractionState),fun _ => 0),fun _ => 0)
      state.1.1 ∈ schedulerLiveEntry slots resume slot → state.1.2 slot = childYieldCount history →
        schedulerEncodedMessage state.1.1 = msg),
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg) ∧
  (∀ {α : Type*} [MeasurableSpace α]
    (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : α → Fin (slots+1) → BucketTape) (hTape : ∀ j i, Measurable (fun x => tapes x j i))
    (slot : Fin (slots+1)) (hist : α → History) (hHist : Measurable hist),
    Measurable (fun x => schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (tapes x) slot (hist x))) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)),
    Measurable (schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot)) ∧
  (∀ (slots decomposition piece resume : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) (replacement : BucketTape),
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S
      (Function.update tapes slot replacement) slot =
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot)) ∧
  ((∀ {Slot State : Type*} [DecidableEq Slot] (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) (replacement : ℕ → ℝ),
    routedBirthState draw birth select advance start (Function.update tapes slot replacement) slot =
    routedBirthState draw birth select advance start tapes slot) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] {α : Type*} [MeasurableSpace α] [MeasurableSpace State]
    [MeasurableSpace Slot] [Countable Slot] [MeasurableSingletonClass Slot]
    (draw birth : Set State) (drawMeas : MeasurableSet draw) (birthMeas : MeasurableSet birth)
    (select : State → Slot) (hSelect : Measurable select)
    (advance : State → ℝ → State) (hAdvance : Measurable (Function.uncurry advance))
    (start : State × (Slot → ℕ)) (tapes : α → Slot → ℕ → ℝ)
    (hTape : ∀ j i, Measurable (fun x => tapes x j i)) (slot : Slot),
    Measurable (fun x => routedBirthState draw birth select advance start (tapes x) slot)) ∧
  (∀ {Slot State : Type*} [DecidableEq Slot] (draw birth : Set State) (select : State → Slot)
    (advance : State → ℝ → State) (start : State × (Slot → ℕ))
    (tapes : Slot → ℕ → ℝ) (slot : Slot) (k : ℕ)
    (found : ((routedReadStep draw select advance tapes)^[k] start).1 ∈ birth)
    (first : ∀ i < k, ((routedReadStep draw select advance tapes)^[i] start).1 ∉ birth)
    (fresh : ((routedReadStep draw select advance tapes)^[k] start).2 slot = 0),
    routedBirthState draw birth select advance start tapes slot =
      (true,((routedReadStep draw select advance tapes)^[k] start).1)) ∧
  (∀ (slots entry n m T : ℕ) (P : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (ticks : ℕ) (mounted : InteractionState),
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let run k := (routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes)^[k]
      (({G := G} : InteractionState),fun _ => 0)
    (run ticks).1 = mounted → mounted ∈ schedulerLiveEntry slots entry slot →
    (∀ i < ticks, (run i).1 ∉ schedulerLiveEntry slots entry slot) → (run ticks).2 slot = 0 →
    schedulerFirstBirth slots entry P n m T ε G S tapes slot = (true,mounted)) ∧
  (∀ (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (hS : Measurable S) (slot : Fin (slots+1)),
    Measurable (fun tapes => schedulerFirstBirth slots entry P n m T ε G S tapes slot)) ∧
  (∀ (slots entry : ℕ) (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (replacement : BucketTape),
    schedulerFirstBirth slots entry P n m T ε G S (Function.update tapes slot replacement) slot =
    schedulerFirstBirth slots entry P n m T ε G S tapes slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    (tapes : Fin (slots+1) → BucketTape) (slot : Fin (slots+1))
    (earlier : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),tapes)).1
      q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot))
    (live : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks]
      (({G := G} : InteractionState),tapes)).1 ∈ schedulerLiveEntry slots entry slot),
    schedulerFirstBirth slots entry P n m T ε G S tapes slot =
      (true,((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)).1))) ∧
  ((∀ {α : Type*} [MeasurableSpace α]
    (P : OnlineProgram) (C φ : ℝ) (n m T : ℕ) (G : Graph) (S : α → Strategy)
    (hS : Measurable (fun p : α × History => S p.1 p.2))
    (ω : α → ℕ → ℝ) (hω : ∀ i, Measurable (fun x => ω x i)),
    MeasurableSet {x | SuccessfulDecomposition P C φ n m T G (S x) (ω x)}) ∧
  (∀ (P : OnlineProgram) (C φ : ℝ) (n m T : ℕ)
    (G : Graph) (S : Strategy) (hS : Measurable S),
    MeasurableSet {ω | SuccessfulDecomposition P C φ n m T G S ω}) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (C φ c : ℝ) (n m T : ℕ) (G : Graph)
    (family : (Fin (slots+1) → BucketTape) → Strategy)
    (joint : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => family p.1 p.2))
    (unchanged : ∀ tapes replacement, family (Function.update tapes slot replacement) = family tapes)
    (guarantee : ∀ S, Measurable S → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition P C φ n m T G S ω}),
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition P C φ n m T G (family tapes) (tapes slot)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c))) ∧
  (∀ {slots : ℕ} (root : Fin (slots+1))
    (program decomposer : OnlineProgram) (decompCallback pieceCallback resume n m T : ℕ)
    (ε C φ c : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (guarantee : ∀ A, Measurable A → successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G A ω}),
    let A tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume program n m T ε G S tapes root
    activationTapeLaw (slots+1) {tapes | ¬ SuccessfulDecomposition decomposer C φ n m T G (A tapes) (tapes root)} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-c)))) ∧
  ((∀ {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg),
    schedulerBirthWords s = initialNatInput n m G) ∧
  (Measurable schedulerBirthWords) ∧
  (∀ {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg) (unit : UnweightedInput G),
    (schedulerBirthWords s).headD 0 = n ∧ schedulerBirthGraph (schedulerBirthWords s) = G) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ)
    (confidence η : ℝ) (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (response : (Fin (slots+1) → BucketTape) → Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (n m : ℕ) (G : Graph) (input : ChildInputArrays s.machine n m η G ([],[]))
    (seen : birth tapes = (true,schedulerBirthWords s)) (valid : ValidGraph n G) (unit : UnweightedInput G)
    (good : tapes ∉ schedulerBirthFailure slot K globalM confidence η birth response),
    let bits := capacityBits (max 2 globalM)
    let strength := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram strength) (RAMImplementation.sampledTransferBounds strength ((bits : ℝ)*confidence))
      n G.length 0 G.length η G true (response tapes)
      (fun live output => opNorm (laplacian n output-laplacian n live) ≤ η*initialMaxDegree n G) (tapes slot)) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1)) (K globalM : ℕ)
    (confidence η : ℝ) (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ) (birthMeas : Measurable birth)
    (response : (Fin (slots+1) → BucketTape) → Strategy)
    (responseMeas : Measurable (fun p : (Fin (slots+1) → BucketTape) × History => response p.1 p.2)),
    MeasurableSet (schedulerBirthFailure slot K globalM confidence η birth response)) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (K globalM : ℕ) (strength : 1 ≤ K) (confidence η : ℝ)
    (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
      0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m → UnweightedInput G →
      T ≤ (n+m+2)^1 → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T ε G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ ε * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m confidence))
    (birth : (Fin (slots+1) → BucketTape) → Bool × List ℕ)
    (birthStable : ∀ tapes replacement, birth (Function.update tapes slot replacement) = birth tapes)
    (response : (Fin (slots+1) → BucketTape) → Strategy)
    (responseMeas : ∀ tapes, Measurable (response tapes))
    (responseStable : ∀ tapes replacement, response (Function.update tapes slot replacement) = response tapes),
    ∀ rest, continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈
      schedulerBirthFailure slot K globalM confidence η birth response} ≤
      ENNReal.ofReal (((max 2 globalM : ℕ) : ℝ)^(-confidence))) ∧
  (∀ {slots : ℕ} (slot : Fin (slots+1))
    (P : OnlineProgram) (entry decompCallback pieceCallback resume K n m T : ℕ)
    (ε confidence η : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (strength : 1 ≤ K) (hc : 0 ≤ confidence) (pos : 0 < η) (small : η < 1/2)
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (A : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable A →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H A (fun live output =>
        opNorm (laplacian cn output - laplacian cn live) ≤ δ * initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm confidence)),
    let birth tapes := let observed := schedulerFirstBirth slots entry P n m T ε G S tapes slot
      (observed.1,schedulerBirthWords observed.2)
    let response tapes := schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot
    let failure := schedulerBirthFailure slot K m confidence η birth response
    MeasurableSet failure ∧ (∀ rest,
      continuousTapeLaw {tape | (separateActivationTape slot).symm (tape,rest) ∈ failure} ≤
        ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-confidence)))) ∧
  (∀ (slots entry decompCallback pieceCallback resume K n m T : ℕ)
    (P : OnlineProgram) (ε confidence η : ℝ) (G : Graph) (S : Strategy) (slot : Fin (slots+1))
    (tapes : Fin (slots+1) → BucketTape) (mounted : InteractionState) (labels : ℕ) (birth : Graph)
    (first : schedulerFirstBirth slots entry P n m T ε G S tapes slot = (true,mounted))
    (input : ChildInputArrays mounted.machine labels birth.length η birth ([],[]))
    (valid : ValidGraph labels birth) (unit : UnweightedInput birth)
    (good : tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P ε confidence η G S slot),
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram strength) (RAMImplementation.sampledTransferBounds strength ((bits : ℝ)*confidence))
      labels birth.length 0 birth.length η birth true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes slot)
      (fun live output => opNorm (laplacian labels output-laplacian labels live) ≤ η*initialMaxDegree labels birth)
      (tapes slot))) ∧
  (∀ (P decomposer : OnlineProgram) (B : ResourceBounds)
    (slots exponent entry decompCallback pieceCallback resume K n m T : ℕ) (root : Fin (slots+1))
    (ε c C φ η A : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (activation : slots+1 ≤ (max 2 m)^exponent) (strength : 1 ≤ K) (hc : 0 ≤ c)
    (hC : 0 < C) (hφ : 0 < φ) (hε : 0 ≤ ε) (hη : 0 < η) (small : η < 1/2) (hA : 0 ≤ A)
    (size : A*(C*n*logCapacity m^3) ≤ sizeBudget B n m ε)
    (guarantee : ∀ D, Measurable D → successLowerBound m (c+1) ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition decomposer C φ n m T G D ω})
    (referenceAccuracy : ∀ (cn cm cT : ℕ) (δ : ℝ) (H : Graph) (D : Strategy),
      0 < δ → δ < 1/2 → ValidGraph cn H → H.length ≤ cm → UnweightedInput H →
      cT ≤ (cn+cm+2)^1 → Measurable D →
      continuousTapeLaw (budgetReferenceGood K cn cm cT δ H D (fun live output =>
        opNorm (laplacian cn output-laplacian cn live) ≤ δ*initialMaxDegree cn H))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf cm (c+1+(exponent : ℝ))))
    (path : ∀ tapes, (∀ slot i, tapes slot i ∈ Set.Ico (0 : ℝ) 1) →
      SuccessfulDecomposition decomposer C φ n m T G
        (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S tapes root) (tapes root) →
      (∀ slot, tapes ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P
        ε (c+1+(exponent : ℝ)) η G S slot) →
      Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)),
    Nonempty (BernsteinScheduledRun P B n m T ε c G S)) :=
  ⟨@AdaptiveRefresh.Main.Reduction.scheduler_quiet_control_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_birth_guarantee_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_delivery_monitor_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_child_replay_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_induced_strategy_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_first_birth_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_decomposer_failure_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_child_failure_specifications,
    @AdaptiveRefresh.Main.Reduction.scheduler_run_of_concrete_failures⟩

#print axioms solution
