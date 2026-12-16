-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_checkpoint_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T17:11:15.536387+00:00
-- url     : https://prove2.me/submissions/3553b063-79f6-485a-98b4-cc8f2093fdea

import Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications
import Theorems.hex_a9.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_lifetime_specifications
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_a5.hex_ce.Thm_AdaptiveRefresh_Main_Reduction_scheduler_parameter_specifications
import Theorems.hex_65.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_cost_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_91.hex_61.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_normalization_specifications
import Theorems.hex_c2.hex_08.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_report_restore_specifications
import Definitions.hex_8a.hex_ff.Def_AdaptiveRefresh_Main_Reduction_SchedulerProbabilityBatch
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
import Theorems.hex_d4.hex_81.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_restore_specifications
import Theorems.hex_f9.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_ledger_frame_specification
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline
import Theorems.hex_f3.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_public_update_specifications
import Theorems.hex_c8.hex_0b.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_invariant_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications

set_option linter.unusedVariables false

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
open VehicleRoutingSurvey.Routing
open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation
open scoped ENNReal
open MeasureTheory Classical
open MeasureTheory Filter Classical
open scoped Topology
attribute [local instance] AdaptiveRefresh.Main.Reduction.schedulerInteractionSpace
open MeasureTheory VehicleRoutingSurvey.Routing Classical
open MeasureTheory VehicleRoutingSurvey.Routing Classical AdaptiveRefresh.Main.RAMImplementation
universe bundle_u1 bundle_u2 bundle_u3 bundle_u4 bundle_u5 bundle_u6 bundle_u7 bundle_u8 bundle_u9 bundle_u10 bundle_u11 bundle_u12 bundle_u13 bundle_u14 bundle_u15 bundle_u16 bundle_u17 bundle_u18 bundle_u19 bundle_u20 bundle_u21 bundle_u22 bundle_u23 bundle_u24 bundle_u25 bundle_u26 bundle_u27 bundle_u28 bundle_u29 bundle_u30 bundle_u31 bundle_u32 bundle_u33 bundle_u34
namespace AdaptiveRefresh.Main.Reduction

private theorem scheduler_quiet_control_specifications : ((∀ {P : OnlineProgram} {slots n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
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
    BernsteinCheckpointTime P slots n m T ε G S full (leave+atTime+1) (step before))) :=
  scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1

private theorem scheduler_delivery_monitor_specifications : ((∀ {State : Type bundle_u1} {k : ℕ} (draw : Set State)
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
      (state i).1.2 slot ≠ (state boundary).1.2 slot)) :=
  scheduler_probability_specifications.{bundle_u1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.1

private theorem scheduler_induced_strategy_specifications : ((∀ (P : OnlineProgram),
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
  (∀ {α : Type bundle_u26} [MeasurableSpace α]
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
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot)) :=
  scheduler_probability_specifications.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, bundle_u26, 0, 0, 0, 0, 0, 0, 0, 0}.2.2.2.2.1

end AdaptiveRefresh.Main.Reduction
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem StoredChild.preserve_bank : (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (base : t.nr 56 = s.nr 56) (bits : t.nr 2 = s.nr 2)
    (nat : contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (real : contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx),
    StoredChild regs (atContext t ctx) q) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem pausedYield_visible_frame : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.1

private theorem onlineStep_eq_resume_pausedYield : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    resumeYield n m b T dec paused (S paused.history) =
      onlineStep P n m b T ε G dec S ω s) :=
  scheduler_yield_guard_specifications.2.1

private theorem sourceCheckpoint_onlineStep_yield_outputs : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield),
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem sourceCheckpoint_interaction_outputs_prefix : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j),
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem bernsteinRootInputEnd_congr {before after : ArithmeticState} {j : ℕ}
    (registers : ∀ k, 17 ≤ k → k ≤ 22 → after.nr k = before.nr k)
    (lower : 17 ≤ j) (upper : j ≤ 20) :
    bernsteinRootInputEnd after j = bernsteinRootInputEnd before j := by
  by_cases initial : j ≤ 18
  · simp only [bernsteinRootInputEnd, if_pos initial, registers j lower (by omega),
      registers (j+4) (by omega) (by omega)]
  · simp only [bernsteinRootInputEnd, if_neg initial, registers j lower (by omega)]

private theorem BernsteinRootReservation.mono {buffer : ArithmeticState} {before after : ℕ}
    (reservation : BernsteinRootReservation buffer before) (cursor : before ≤ after) :
    BernsteinRootReservation buffer after :=
  ⟨fun j lo hi => (reservation.ends j lo hi).trans cursor,
    reservation.updateNatLength, reservation.updateRealLength⟩

private theorem BernsteinRootReservation.occupied_le {buffer : ArithmeticState} {cursor j : ℕ}
    (reservation : BernsteinRootReservation buffer cursor)
    (lower : 17 ≤ j) (upper : j ≤ 20) :
    buffer.nr j+buffer.nr (j+4) ≤ bernsteinRootInputEnd buffer j := by
  have natLength := reservation.updateNatLength
  have realLength := reservation.updateRealLength
  interval_cases j <;> simp [bernsteinRootInputEnd] <;> omega

private theorem BernsteinRootBuffers.input_registers_agree
    {decomposer : OnlineProgram} {leftEntry rightEntry n m : ℕ}
    {regs : List (Bool × ℕ)} {φ : ℝ} {G : Graph} {machine leftRoot rightRoot : ArithmeticState}
    (left : BernsteinRootBuffers decomposer leftEntry regs n m φ G machine leftRoot)
    (right : BernsteinRootBuffers decomposer rightEntry regs n m φ G machine rightRoot)
    (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 22) :
    left.buffer.nr j = right.buffer.nr j := by
  have same (index : Fin 9) :
      left.buffer.nr (childMetadataRegisters[index.val]'index.isLt) =
        right.buffer.nr (childMetadataRegisters[index.val]'index.isLt) :=
    (left.descriptor index).symm.trans (right.descriptor index)
  interval_cases j
  all_goals first | exact same 0 | exact same 1 | exact same 2 | exact same 3 | exact same 4 | exact same 5

private theorem bernsteinSource_firstFrame
    {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {tick : ℕ} {frame : Snapshot}
    (success : SuccessfulDecomposition P C φ n m T G strategy tape)
    (running : (interaction P n m 0 T φ G false strategy tape tick).done = false)
    (live : (interaction P n m 0 T φ G false strategy tape tick).machine.halted = false)
    (yield : let before := interaction P n m 0 T φ G false strategy tape tick
      P[before.machine.pc]? = some .yield)
    (reported : let before := interaction P n m 0 T φ G false strategy tape tick
      (pausedYield P n m 0 T φ G false tape before).outputs = [frame]) :
    ∃ finish later, (interaction P n m 0 T φ G false strategy tape finish).outputs = frame::later ∧
      ValidDecompositionTrace C φ n m [] (frame::later) ∧
      (frame.work : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (frame.H.length : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      ((interaction P n m 0 T φ G false strategy tape finish).done = true ∨
        ¬ UnweightedInput (interaction P n m 0 T φ G false strategy tape finish).G) := by
  obtain ⟨finish,terminal,first,later,outputs,trace,work,records,_⟩ := success
  let before := interaction P n m 0 T φ G false strategy tape tick
  have snapshot := pausedYield_visible_frame (ω := tape) (b := 0) (T := T) (n := n) (m := m)
    (ε := φ) (G := G) (dec := false) running live yield
  have physical : (interaction P n m 0 T φ G false strategy tape (tick+1)).outputs = [frame] := by
    rw [interaction,Function.iterate_succ_apply']
    change (onlineStep P n m 0 T φ G false strategy tape before).outputs = _
    rw [sourceCheckpoint_onlineStep_yield_outputs P n m 0 T φ G false strategy tape before running live yield,← snapshot.1]
    exact reported
  have head : first = frame := by
    rcases le_total finish (tick+1) with early | late
    · have priorOutputs := sourceCheckpoint_interaction_outputs_prefix P n m 0 T φ G false strategy tape early
      rw [outputs,physical] at priorOutputs
      have same := List.prefix_iff_getElem?.mp priorOutputs 0 (by simp)
      simpa using same.symm
    · have priorOutputs := sourceCheckpoint_interaction_outputs_prefix P n m 0 T φ G false strategy tape late
      rw [outputs,physical] at priorOutputs
      have same := List.prefix_iff_getElem?.mp priorOutputs 0 (by simp)
      simpa using same
  subst first
  refine ⟨finish,later,outputs,?_,work,records,terminal⟩
  rwa [← outputs]

private theorem BernsteinSourceYield.resume
    {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message) :
    resumeYield n m 0 T false parked message = interaction P n m 0 T φ G false strategy tape (source.tick+1) := by
  have next := onlineStep_eq_resume_pausedYield (n := n) (m := m) (b := 0) (T := T)
    (ε := φ) (G := G) (dec := false) (S := strategy) (ω := tape)
    source.live.1 source.live.2.1 source.live.2.2
  dsimp only at next
  rw [← reply]
  rw [interaction,Function.iterate_succ_apply']
  rw [← source.parkedState] at next
  exact next

private theorem BernsteinSourceYield.accept_update
    {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root parent : InteractionState} {prior : Snapshot}
    (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (delivery : deliver n m 0 false prior.G parent.message = some parent.G)
    (graph : root.G = prior.G) (count : root.outputs.length = parent.outputs.length)
    (room : parent.outputs.length < T+1) :
    let ch := resumeYield n m 0 T false root parent.message
    ch.done = false ∧ ch.G = parent.G ∧ ch.message = parent.message := by
  have native := pausedYield_visible_frame (ω := tape) (b := 0) (T := T) (n := n) (m := m) (ε := φ)
    (G := G) (dec := false) source.live.1 source.live.2.1 source.live.2.2
  have stopped : root.done = true := by rw [source.parkedState]; exact native.2.2.2.1
  have below : root.outputs.length ≤ T := by omega
  have deliver : deliver n m 0 false root.G parent.message = some parent.G := by rwa [graph]
  have allowed : ¬ T < root.outputs.length := Nat.not_lt.mpr below
  simp [resumeYield,allowed,deliver]

private def BernsteinRootBuffers.movePC
    {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s q : ArithmeticState} {root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (move : q = {s with pc := q.pc}) :
    BernsteinRootBuffers decomposer entry regs n m φ G q root where
  buffer := saved.buffer
  oldMessage := saved.oldMessage
  parked := saved.parked.preserve_bank (by rw [move]) (by rw [move]) (by rw [move]) (by rw [move])
  input := saved.input
  nativePC := saved.nativePC
  naturalBank := by rw [move]; exact saved.naturalBank
  realBank := by rw [move]; exact saved.realBank
  floor := by rw [move]; exact saved.floor
  descriptor := by intro j; rw [move]; exact saved.descriptor j
  arraysNat := saved.arraysNat
  arraysReal := saved.arraysReal
  updateNat := saved.updateNat
  updateReal := saved.updateReal

private noncomputable def BernsteinSourceYield.advance
    {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message) (ticks : ℕ)
    (running : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.done = false)
    (live : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.machine.halted = false)
    (atYield : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      P[v.machine.pc]? = some .yield) :
    let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
    BernsteinSourceYield P n m T φ G strategy tape (pausedYield P n m 0 T φ G false tape v) := by
  let run := onlineStep P n m 0 T φ G false strategy tape
  have reached : run^[ticks] (resumeYield n m 0 T false parked message) =
      interaction P n m 0 T φ G false strategy tape (ticks+(source.tick+1)) := by
    rw [source.resume message reply,interaction,← Function.iterate_add_apply]
    rfl
  refine ⟨ticks+(source.tick+1),?_,?_⟩
  · rw [← reached]; exact ⟨running,live,atYield⟩
  · rw [reached]

private theorem sourceCheckpoint_movePC : (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s q : ArithmeticState} {root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (move : q = {s with pc := q.pc}),
    ∃ next : BernsteinRootBuffers decomposer entry regs n m φ G q root, next.buffer = saved.buffer ∧ next.oldMessage = saved.oldMessage) := by
  intro decomposer entry regs n m φ G s q root saved move
  exact ⟨saved.movePC move,rfl,rfl⟩

private theorem sourceCheckpoint_advance : (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message) (ticks : ℕ)
    (running : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.done = false)
    (live : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.machine.halted = false)
    (atYield : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      P[v.machine.pc]? = some .yield),
    let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
    ∃ next : BernsteinSourceYield P n m T φ G strategy tape (pausedYield P n m 0 T φ G false tape v),
      next.tick = ticks+(source.tick+1)) := by
  intro P n m T φ G strategy tape parked source message reply ticks running live atYield
  exact ⟨source.advance message reply ticks running live atYield,rfl⟩

private theorem sourceCheckpoint_onlineStep_outputs_prefix : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem sourceCheckpoint_interaction_after_inactive : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true),
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem onlineRun_same_outputs_graph : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).outputs = s.outputs),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).G = s.G) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.1

private theorem sourceRun_outputs_prefix (P : OnlineProgram) (n m T : ℕ) (φ : ℝ)
    (G : Graph) (strategy : Strategy) (tape : BucketTape) (s : InteractionState)
    {a b : ℕ} (order : a ≤ b) :
    let run := onlineStep P n m 0 T φ G false strategy tape
    (run^[a] s).outputs <+: (run^[b] s).outputs := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction extra with
  | zero => simpa only [Nat.add_zero] using List.prefix_rfl
  | succ extra ih =>
    dsimp only at ih ⊢
    rw [Nat.add_succ,Function.iterate_succ_apply']
    exact ih.trans (sourceCheckpoint_onlineStep_outputs_prefix P n m 0 T φ G false strategy tape _)

private theorem bernsteinSource_finish_has_next
    {P : OnlineProgram} {φ : ℝ} {n m T finish : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (ended : (interaction P n m 0 T φ G false strategy tape finish).done = true ∨
      ¬ UnweightedInput (interaction P n m 0 T φ G false strategy tape finish).G) (start : ℕ)
    (running : (interaction P n m 0 T φ G false strategy tape start).done = false)
    (unitPrefix : ∀ k ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape k).G) :
    let ch := interaction P n m 0 T φ G false strategy tape start
    ∃ frame later, (interaction P n m 0 T φ G false strategy tape finish).outputs = ch.outputs++frame::later := by
  let ch := interaction P n m 0 T φ G false strategy tape start
  let run := onlineStep P n m 0 T φ G false strategy tape
  have after : start ≤ finish := by
    by_contra! early
    rcases ended with done | nonunit
    · have stopped := sourceCheckpoint_interaction_after_inactive P n m 0 T φ G false strategy tape early.le (Or.inl done)
      rw [stopped,done] at running
      contradiction
    · exact nonunit (unitPrefix finish early.le)
  have earlier := sourceCheckpoint_interaction_outputs_prefix P n m 0 T φ G false strategy tape after
  obtain ⟨rest',joined⟩ := earlier
  cases rest' with
  | cons next later =>
    exact ⟨next,later,joined.symm⟩
  | nil =>
    have sameOutputs : (run^[finish-start] ch).outputs = ch.outputs := by
      change (run^[finish-start] (run^[start] ({G := G} : InteractionState))).outputs = _
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel after]
      change (interaction P n m 0 T φ G false strategy tape finish).outputs =
        (interaction P n m 0 T φ G false strategy tape start).outputs
      simpa using joined.symm
    have sameGraph := onlineRun_same_outputs_graph ch (finish-start) sameOutputs
    have doneAtStart (Q : InteractionState) (h : Q.done = false) (same : (run Q).outputs = Q.outputs) :
        (run Q).done = false := by
      by_cases halt : Q.machine.halted = true
      · simp [run,onlineStep,halt,h]
      · have live : Q.machine.halted = false := Bool.eq_false_of_not_eq_true halt
        cases fetch : P[Q.machine.pc]? with
        | none => simp [run,onlineStep,h,live,fetch]
        | some op =>
          cases op with
          | yield =>
            have changed := sourceCheckpoint_onlineStep_yield_outputs P n m 0 T φ G false strategy tape Q h live fetch
            change (onlineStep P n m 0 T φ G false strategy tape Q).outputs = Q.outputs at same
            rw [same] at changed
            have impossible := congrArg List.length changed
            simp at impossible
          | _ => simp [run,onlineStep,h,live,fetch]
    have still : (run^[finish-start] ch).done = false := by
      have samePrior : ∀ j ≤ finish-start, (run^[j] ch).outputs = ch.outputs := by
        intro j hj
        have lo := sourceRun_outputs_prefix P n m T φ G strategy tape ch (Nat.zero_le j)
        have hi := sourceRun_outputs_prefix P n m T φ G strategy tape ch hj
        dsimp only at lo hi
        change (run^[j] ch).outputs <+: (run^[finish-start] ch).outputs at hi
        simp only [Function.iterate_zero,Function.id_def] at lo
        rw [sameOutputs] at hi
        exact List.IsPrefix.eq_of_length_le hi (List.IsPrefix.length_le lo)
      have aliveThrough (j : ℕ) (h : j ≤ finish-start) : (run^[j] ch).done = false := by
        induction j with
        | zero => exact running
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          apply doneAtStart _ (ih (by omega))
          change (run (run^[k] ch)).outputs = (run^[k] ch).outputs
          rw [← Function.iterate_succ_apply' run k ch,samePrior _ h,samePrior _ (by omega)]
      exact aliveThrough _ le_rfl
    have state : run^[finish-start] ch = interaction P n m 0 T φ G false strategy tape finish := by
      change run^[finish-start] (run^[start] ({G := G} : InteractionState)) = run^[finish] {G := G}
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel after]
    change (run^[finish-start] ch).G = ch.G at sameGraph
    rw [← state,still,sameGraph] at ended
    rcases ended with impossible | outside
    · contradiction
    · exact (outside (unitPrefix start le_rfl)).elim

private theorem bernsteinSource_nextFrame
    {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (success : SuccessfulDecomposition P C φ n m T G strategy tape) (start : ℕ)
    (running : (interaction P n m 0 T φ G false strategy tape start).done = false)
    (unitPrefix : ∀ k ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape k).G) :
    let ch := interaction P n m 0 T φ G false strategy tape start
    ∃ finish frame later, (interaction P n m 0 T φ G false strategy tape finish).outputs =
      ch.outputs++frame::later ∧ ValidDecompositionTrace C φ n m []
        (interaction P n m 0 T φ G false strategy tape finish).outputs := by
  obtain ⟨finish,ended,_,_,_,certified,_⟩ := success
  obtain ⟨frame,later,outputs⟩ := bernsteinSource_finish_has_next ended start running unitPrefix
  exact ⟨finish,frame,later,outputs,certified⟩

private theorem BernsteinSourceContinuation.next
    {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} {pieces : List PieceBatch}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (source : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (unitPrefix : ∀ i ≤ source.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (message : EncodedUpdate) (reply : strategy root.history = message)
    (running : (resumeYield n m 0 T false root message).done = false)
    (accepted : UnweightedInput (resumeYield n m 0 T false root message).G) :
    ∃ frame later, prior.remaining = frame::later ∧
      (interaction decomposer n m 0 T φ G false strategy tape prior.finish).outputs =
        (interaction decomposer n m 0 T φ G false strategy tape (source.tick+1)).outputs++frame::later ∧
      ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later) := by
  have delivered := source.resume message reply
  have unitThrough : ∀ i ≤ source.tick+1, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G := by
    intro i bound
    by_cases atResume : i = source.tick+1
    · rw [atResume, ← delivered]
      exact accepted
    · exact unitPrefix i (by omega)
  obtain ⟨frame,later,out⟩ := bernsteinSource_finish_has_next prior.terminal (source.tick+1)
    (by rwa [← delivered]) unitThrough
  have visible : (interaction decomposer n m 0 T φ G false strategy tape (source.tick+1)).outputs = root.outputs := by
    rw [← delivered]
    simp only [resumeYield]
    split <;> try rfl
    split <;> rfl
  have residual : prior.remaining = frame::later := by
    have joined : root.outputs++prior.remaining = root.outputs++frame::later := by
      rw [← prior.outputs,← visible]
      exact out
    exact List.append_cancel_left joined
  exact ⟨frame,later,residual,out,residual ▸ prior.certified⟩

private def BernsteinSourceContinuation.checked_advance
    {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root next : InteractionState} {pieces nextPieces : List PieceBatch} {expected observed : Snapshot} {later : List Snapshot}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (cursor : BernsteinSourceYield decomposer n m T φ G strategy tape next)
    (unitPrefix : ∀ i ≤ cursor.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (hasFrame : prior.remaining = expected::later) (published : next.outputs = root.outputs++[observed])
    (certified : ValidDecompositionTrace C φ n m (nextPieces.map PieceBatch.checkpoint) later) :
    BernsteinSourceContinuation decomposer n m T C φ G strategy tape next nextPieces := by
  have beforeTerminal : cursor.tick < prior.finish := by
    by_contra! stopped
    rcases prior.terminal with done | external
    · have inactive := sourceCheckpoint_interaction_after_inactive decomposer n m 0 T φ G false strategy tape stopped (Or.inl done)
      have live := cursor.live.1
      rw [inactive,done] at live
      contradiction
    · exact external (unitPrefix prior.finish stopped)
  have sourceOutput : (interaction decomposer n m 0 T φ G false strategy tape (cursor.tick+1)).outputs = next.outputs := by
    rw [← cursor.resume (strategy next.history) rfl]
    simp only [resumeYield]
    split <;> try rfl
    split <;> rfl
  have same : observed = expected := by
    obtain ⟨tail,whole⟩ := sourceCheckpoint_interaction_outputs_prefix decomposer n m 0 T φ G false strategy tape beforeTerminal
    rw [sourceOutput,published,prior.outputs,hasFrame,List.append_assoc,List.singleton_append] at whole
    exact (List.cons.inj (List.append_cancel_left whole)).1
  exact prior.advance hasFrame (by rwa [same] at published) certified

private theorem sourceCheckpoint_checkedAdvance : (∀ {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root next : InteractionState} {pieces nextPieces : List PieceBatch} {expected observed : Snapshot} {later : List Snapshot}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (cursor : BernsteinSourceYield decomposer n m T φ G strategy tape next)
    (unitPrefix : ∀ i ≤ cursor.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (hasFrame : prior.remaining = expected::later) (published : next.outputs = root.outputs++[observed])
    (certified : ValidDecompositionTrace C φ n m (nextPieces.map PieceBatch.checkpoint) later),
    ∃ cursor : BernsteinSourceContinuation decomposer n m T C φ G strategy tape next nextPieces,
      cursor.finish = prior.finish ∧ cursor.remaining = later) := by
  intro decomposer n m T C φ G strategy tape root next pieces nextPieces expected observed later prior cursor
    unitPrefix hasFrame published certified
  exact ⟨prior.checked_advance cursor unitPrefix hasFrame published certified,rfl,rfl⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_source_checkpoint_specifications :
  (∀ {before after : ArithmeticState} {j : ℕ}
    (registers : ∀ k, 17 ≤ k → k ≤ 22 → after.nr k = before.nr k)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    bernsteinRootInputEnd after j = bernsteinRootInputEnd before j) ∧
  (∀ {buffer : ArithmeticState} {before after : ℕ}
    (reservation : BernsteinRootReservation buffer before) (cursor : before ≤ after),
    BernsteinRootReservation buffer after) ∧
  (∀ {buffer : ArithmeticState} {cursor j : ℕ}
    (reservation : BernsteinRootReservation buffer cursor)
    (lower : 17 ≤ j) (upper : j ≤ 20),
    buffer.nr j+buffer.nr (j+4) ≤ bernsteinRootInputEnd buffer j) ∧
  (∀ {decomposer : OnlineProgram} {leftEntry rightEntry n m : ℕ}
    {regs : List (Bool × ℕ)} {φ : ℝ} {G : Graph} {machine leftRoot rightRoot : ArithmeticState}
    (left : BernsteinRootBuffers decomposer leftEntry regs n m φ G machine leftRoot)
    (right : BernsteinRootBuffers decomposer rightEntry regs n m φ G machine rightRoot)
    (j : ℕ) (lo : 17 ≤ j) (hi : j ≤ 22),
    left.buffer.nr j = right.buffer.nr j) ∧
  (∀ {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {tick : ℕ} {frame : Snapshot}
    (success : SuccessfulDecomposition P C φ n m T G strategy tape)
    (running : (interaction P n m 0 T φ G false strategy tape tick).done = false)
    (live : (interaction P n m 0 T φ G false strategy tape tick).machine.halted = false)
    (yield : let before := interaction P n m 0 T φ G false strategy tape tick
      P[before.machine.pc]? = some .yield)
    (reported : let before := interaction P n m 0 T φ G false strategy tape tick
      (pausedYield P n m 0 T φ G false tape before).outputs = [frame]),
    ∃ finish later, (interaction P n m 0 T φ G false strategy tape finish).outputs = frame::later ∧
      ValidDecompositionTrace C φ n m [] (frame::later) ∧
      (frame.work : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (frame.H.length : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      ((interaction P n m 0 T φ G false strategy tape finish).done = true ∨
        ¬ UnweightedInput (interaction P n m 0 T φ G false strategy tape finish).G)) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message),
    resumeYield n m 0 T false parked message = interaction P n m 0 T φ G false strategy tape (source.tick+1)) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root parent : InteractionState} {prior : Snapshot}
    (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (delivery : deliver n m 0 false prior.G parent.message = some parent.G)
    (graph : root.G = prior.G) (count : root.outputs.length = parent.outputs.length)
    (room : parent.outputs.length < T+1),
    let ch := resumeYield n m 0 T false root parent.message
    ch.done = false ∧ ch.G = parent.G ∧ ch.message = parent.message) ∧
  (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s q : ArithmeticState} {root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (move : q = {s with pc := q.pc}),
    ∃ next : BernsteinRootBuffers decomposer entry regs n m φ G q root, next.buffer = saved.buffer ∧ next.oldMessage = saved.oldMessage) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {parked : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape parked)
    (message : EncodedUpdate) (reply : strategy parked.history = message) (ticks : ℕ)
    (running : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.done = false)
    (live : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      v.machine.halted = false)
    (atYield : let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
      P[v.machine.pc]? = some .yield),
    let v := (onlineStep P n m 0 T φ G false strategy tape)^[ticks] (resumeYield n m 0 T false parked message)
    ∃ next : BernsteinSourceYield P n m T φ G strategy tape (pausedYield P n m 0 T φ G false tape v),
      next.tick = ticks+(source.tick+1)) ∧
  (∀ {P : OnlineProgram} {φ : ℝ} {n m T finish : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (ended : (interaction P n m 0 T φ G false strategy tape finish).done = true ∨
      ¬ UnweightedInput (interaction P n m 0 T φ G false strategy tape finish).G) (start : ℕ)
    (running : (interaction P n m 0 T φ G false strategy tape start).done = false)
    (unitPrefix : ∀ k ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape k).G),
    let ch := interaction P n m 0 T φ G false strategy tape start
    ∃ frame later, (interaction P n m 0 T φ G false strategy tape finish).outputs = ch.outputs++frame::later) ∧
  (∀ {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    (success : SuccessfulDecomposition P C φ n m T G strategy tape) (start : ℕ)
    (running : (interaction P n m 0 T φ G false strategy tape start).done = false)
    (unitPrefix : ∀ k ≤ start, UnweightedInput (interaction P n m 0 T φ G false strategy tape k).G),
    let ch := interaction P n m 0 T φ G false strategy tape start
    ∃ finish frame later, (interaction P n m 0 T φ G false strategy tape finish).outputs =
      ch.outputs++frame::later ∧ ValidDecompositionTrace C φ n m []
        (interaction P n m 0 T φ G false strategy tape finish).outputs) ∧
  (∀ {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} {pieces : List PieceBatch}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (source : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (unitPrefix : ∀ i ≤ source.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (message : EncodedUpdate) (reply : strategy root.history = message)
    (running : (resumeYield n m 0 T false root message).done = false)
    (accepted : UnweightedInput (resumeYield n m 0 T false root message).G),
    ∃ frame later, prior.remaining = frame::later ∧
      (interaction decomposer n m 0 T φ G false strategy tape prior.finish).outputs =
        (interaction decomposer n m 0 T φ G false strategy tape (source.tick+1)).outputs++frame::later ∧
      ValidDecompositionTrace C φ n m (pieces.map PieceBatch.checkpoint) (frame::later)) ∧
  (∀ {decomposer : OnlineProgram} {n m T : ℕ} {C φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root next : InteractionState} {pieces nextPieces : List PieceBatch} {expected observed : Snapshot} {later : List Snapshot}
    (prior : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root pieces)
    (cursor : BernsteinSourceYield decomposer n m T φ G strategy tape next)
    (unitPrefix : ∀ i ≤ cursor.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (hasFrame : prior.remaining = expected::later) (published : next.outputs = root.outputs++[observed])
    (certified : ValidDecompositionTrace C φ n m (nextPieces.map PieceBatch.checkpoint) later),
    ∃ cursor : BernsteinSourceContinuation decomposer n m T C φ G strategy tape next nextPieces,
      cursor.finish = prior.finish ∧ cursor.remaining = later) :=
  ⟨@bernsteinRootInputEnd_congr, @BernsteinRootReservation.mono, @BernsteinRootReservation.occupied_le, @BernsteinRootBuffers.input_registers_agree, @bernsteinSource_firstFrame, @BernsteinSourceYield.resume, @BernsteinSourceYield.accept_update, @sourceCheckpoint_movePC, @sourceCheckpoint_advance, @bernsteinSource_finish_has_next, @bernsteinSource_nextFrame, @BernsteinSourceContinuation.next, @sourceCheckpoint_checkedAdvance⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1350000
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

private theorem archiveImported_visibleCheckpoint : (∀ {strength maxBirth : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState} {B : ResourceBounds}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (born : b.start.live = b.checkpoint.birth) (labels : b.start.parent = b.checkpoint.parent)
    (current : paused.G = b.checkpoint.live) (capacity : b.start.live.length ≤ maxBirth)
    (success : Successful (sampledRefreshProgram strength) B b.start.parent.length b.start.live.length 0
      b.start.live.length η b.start.live true S
      (fun live H => opNorm (laplacian b.start.parent.length H-laplacian b.start.parent.length live) ≤
        η*initialMaxDegree b.start.parent.length b.start.live) ω),
    Nonempty (ChildCheckpoint (sampledRefreshProgram strength) B maxBirth η b.checkpoint (readOutput paused.machine))) :=
  scheduler_sampler_lifetime_specifications.2.2.2.2.2.2.2.2

private theorem ChildCheckpoint.output_count_le_birth : (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (decremental : p.live.Sublist p.birth),
    H.length ≤ p.birth.length) :=
  scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.1

private theorem PieceBatch.samplerArchive_checkpoint_live_sublist : (∀ (batch : PieceBatch),
    batch.checkpoint.live.Sublist batch.start.live) :=
  piece_batch_specifications.2.1

private theorem liveSampler_transport_eq
    {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ} {batch : PieceBatch}
    {before after : InteractionState} (same : before = after)
    (actual : BernsteinLiveSampler strength maxBirth B η batch before) :
    (same ▸ actual : BernsteinLiveSampler strength maxBirth B η batch after).tape = actual.tape ∧
      (same ▸ actual : BernsteinLiveSampler strength maxBirth B η batch after).strategy = actual.strategy := by
  cases same
  exact ⟨rfl,rfl⟩

private theorem BernsteinSamplerArchive.forget_authority
    {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {unread : Fin (slots+1) → BucketTape}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archived : BernsteinSamplerArchive strength maxBirth slots B η ledger unread authority) :
    BernsteinSamplerArchive strength maxBirth slots B η ledger unread := by
  cases authority with
  | none => exact archived
  | some _ =>
    intro batch member
    obtain ⟨fits,actual,stream,_⟩ := archived batch member
    exact ⟨fits,actual,stream⟩

private theorem BernsteinSamplerArchive.keep
    {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches following : List PieceBatch} {s t : ArithmeticState}
    {before : SchedulerLiveLedger regs batches s} {after : SchedulerLiveLedger regs following t}
    {unread future : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η before unread authority)
    (batch : PieceBatch) (member : batch ∈ batches)
    (slotAt : after.slot batch.start.key = before.slot batch.start.key)
    (pausedAt : after.paused batch.start.key = before.paused batch.start.key)
    (tape : ∀ fit : before.slot batch.start.key < slots+1,
      future ⟨after.slot batch.start.key,by rwa [slotAt]⟩ = unread ⟨before.slot batch.start.key,fit⟩) :
    ∃ fit : after.slot batch.start.key < slots+1,
      ∃ actual : BernsteinLiveSampler strength maxBirth B η batch (after.paused batch.start.key),
        let shifted := future ⟨after.slot batch.start.key,fit⟩ =
          (fun i => actual.tape ((after.paused batch.start.key).history.2.2.length+i))
        match authority with
        | none => shifted
        | some valid => shifted ∧ valid (after.slot batch.start.key) actual.strategy actual.tape := by
  obtain ⟨fit,actual,certified⟩ := archive batch member
  let retained : BernsteinLiveSampler strength maxBirth B η batch (after.paused batch.start.key) := pausedAt.symm ▸ actual
  have ⟨retainedTape,retainedStrategy⟩ := liveSampler_transport_eq pausedAt.symm actual
  have room : after.slot batch.start.key < slots+1 := by rwa [slotAt]
  refine ⟨room,retained,?_⟩
  have sameTape : future ⟨after.slot batch.start.key,room⟩ = unread ⟨before.slot batch.start.key,fit⟩ := tape fit
  cases authority with
  | none =>
    change future ⟨after.slot batch.start.key,room⟩ =
      (fun i => retained.tape ((after.paused batch.start.key).history.2.2.length+i))
    rwa [sameTape,show retained.tape = actual.tape from retainedTape,pausedAt]
  | some predicate =>
    change (future ⟨after.slot batch.start.key,room⟩ =
      (fun i => retained.tape ((after.paused batch.start.key).history.2.2.length+i))) ∧ _
    rw [sameTape,show retained.tape = actual.tape from retainedTape,
      show retained.strategy = actual.strategy from retainedStrategy,pausedAt]
    refine ⟨certified.1,?_⟩
    rw [slotAt]
    exact certified.2

private theorem BernsteinSamplerArchive.transport
    {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches following : List PieceBatch} {s t : ArithmeticState}
    {before : SchedulerLiveLedger regs batches s} {after : SchedulerLiveLedger regs following t}
    {unread future : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η before unread authority)
    (included : ∀ b ∈ following, b ∈ batches)
    (slot : ∀ b ∈ following, after.slot b.start.key = before.slot b.start.key)
    (paused : ∀ b ∈ following, after.paused b.start.key = before.paused b.start.key)
    (tape : future = unread) :
    BernsteinSamplerArchive strength maxBirth slots B η after future authority := by
  subst future
  intro batch member
  exact archive.keep batch (included batch member) (slot batch member) (paused batch member)
    (fun _ => congrArg unread (Fin.ext (slot batch member)))

private theorem BernsteinSamplerArchive.output_rows
    {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {streams : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger streams) :
    ∀ b ∈ batches, (readOutput (ledger.paused b.start.key).machine).length ≤ maxBirth := by
  intro b member
  obtain ⟨_,saved,_⟩ := archive b member
  obtain ⟨certificate⟩ := archiveImported_visibleCheckpoint saved.saved saved.born saved.labels
    (ledger.graph b member) saved.capacity saved.success
  have sublist : b.checkpoint.live.Sublist b.checkpoint.birth := by rw [← saved.born]; exact b.samplerArchive_checkpoint_live_sublist
  exact (certificate.output_count_le_birth sublist).trans (by rw [← saved.born]; exact saved.capacity)

private theorem BernsteinSamplerArchive.retire
    {strength maxBirth slots key : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.remove key)) t}
    {unread : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread)
    (slotsKept : ∀ other, other ≠ key → next.slot other = old.slot other)
    (paused : next.paused = old.paused) :
    BernsteinSamplerArchive strength maxBirth slots B η next unread := by
  intro b member
  have belongs : b ∈ batches ∧ b.start.key ≠ key := by
    simpa [advancePieceBatches] using member
  exact archive.keep b belongs.1 (slotsKept _ belongs.2) (congrFun paused _)
    (fun _ => congrArg unread (Fin.ext (slotsKept _ belongs.2)))

private theorem BernsteinSamplerArchive.same_batches
    {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    {unread : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread authority)
    (batches : after = before) (slotsKept : next.slot = old.slot) (paused : next.paused = old.paused) :
    BernsteinSamplerArchive strength maxBirth slots B η next unread authority :=
  archive.transport (fun b hb => batches ▸ hb) (fun b _ => congrFun slotsKept b.start.key)
    (fun b _ => congrFun paused b.start.key) rfl

private theorem BernsteinSamplerArchive.birth
    {strength maxBirth slots key : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {parents : List ℕ} {edges : Graph} {batches : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t}
    {unread following : Fin (slots+1) → BucketTape} {strategy : Strategy} {tape : BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread)
    (freshKey : ∀ b ∈ batches, b.start.key ≠ key)
    (used : s.nr 59 < slots+1) (slot : next.slot key = s.nr 59)
    (others : ∀ other, other ≠ key → next.slot other = old.slot other ∧ next.paused other = old.paused other)
    (shifted : following = Function.update unread ⟨s.nr 59,used⟩
      (fun i => tape ((next.paused key).history.2.2.length+i)))
    (checkpoint : Nonempty (SchedulerSamplerCheckpoint strength η (initialPieceBatch (newPiece key parents edges))
      strategy tape (next.paused key)))
    (capacity : edges.length ≤ maxBirth)
    (validBirth : ValidGraph parents.length edges) (unitBirth : UnweightedInput edges)
    (unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (ordinal : (next.paused key).outputs.length = 1)
    (success : Successful (sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true strategy
      (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) tape) :
    BernsteinSamplerArchive strength maxBirth slots B η next following := by
  intro b member
  rcases List.mem_cons.mp member with rfl | oldMember
  · obtain ⟨saved⟩ := checkpoint
    refine ⟨by change next.slot key < slots+1; rwa [slot],⟨strategy,tape,saved,rfl,rfl,capacity,validBirth,unitBirth,unitTape,
      ordinal,by simp [initialPieceBatch,PieceBatch.checkpoint],success⟩,?_⟩
    simp [shifted,initialPieceBatch,newPiece,slot,Function.update_self]
  · obtain ⟨whereAt,paused⟩ := others b.start.key (freshKey b oldMember)
    exact archive.keep b oldMember whereAt paused (by
      intro fits
      have prior := (old.allocated b oldMember).2
      rw [shifted,Function.update_of_ne (fun same => (Nat.ne_of_lt prior) (whereAt.symm.trans (congrArg Fin.val same)))]
      exact congrArg unread (Fin.ext whereAt))

private theorem BernsteinSamplerArchive.erase
    {strength maxBirth slots id : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s t : ArithmeticState} {b : PieceBatch}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge b.start.key id)) t}
    {unread following : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread) (member : b ∈ batches)
    (actual : BernsteinLiveSampler strength maxBirth B η b (old.paused b.start.key))
    (fit : old.slot b.start.key < slots+1) (slotsKept : next.slot = old.slot)
    (others : ∀ other, other ≠ b.start.key → next.paused other = old.paused other)
    (shifted : following = Function.update unread ⟨old.slot b.start.key,fit⟩
      (fun i => actual.tape ((next.paused b.start.key).history.2.2.length+i)))
    (checkpoint : Nonempty (SchedulerSamplerCheckpoint strength η {b with erasedRev := id::b.erasedRev}
      actual.strategy actual.tape (next.paused b.start.key)))
    (published : (next.paused b.start.key).outputs.length = (old.paused b.start.key).outputs.length+1)
    (removed : ({b with erasedRev := id::b.erasedRev} : PieceBatch).checkpoint.live.length+1 =
      b.checkpoint.live.length) :
    BernsteinSamplerArchive strength maxBirth slots B η next following := by
  intro current inside
  obtain ⟨prior,priorMember,eq⟩ := List.mem_map.mp inside
  by_cases isChanged : prior.start.key = b.start.key
  · have same := List.inj_on_of_nodup_map old.keys priorMember member isChanged
    subst prior
    change (if b.start.key = b.start.key then {b with erasedRev := id::b.erasedRev} else b) = current at eq
    rw [if_pos rfl] at eq
    subst current
    obtain ⟨saved⟩ := checkpoint
    refine ⟨by rw [slotsKept]; exact fit,⟨actual.strategy,actual.tape,saved,?_,?_,actual.capacity,
      actual.validBirth,actual.unitBirth,actual.unitTape,?_,?_,actual.success⟩,?_⟩
    · exact actual.born
    · exact actual.labels
    · rw [published,actual.ordinal]; rfl
    · simp only [List.length_cons]
      have oldCount := actual.remaining
      omega
    · simp [shifted,slotsKept,Function.update_self]
  · simp only [if_neg isChanged] at eq
    subst current
    exact archive.keep prior priorMember (congrFun slotsKept _) (others _ isChanged) (by
      intro fits
      have distinct : old.slot prior.start.key ≠ old.slot b.start.key := by
        intro same
        exact isChanged (congrArg (fun piece : PieceBatch => piece.start.key)
          (List.inj_on_of_nodup_map old.slots priorMember member same))
      rw [shifted,Function.update_of_ne (fun same => distinct ((congrFun slotsKept _).symm.trans (congrArg Fin.val same)))]
      exact congrArg unread (Fin.ext (congrFun slotsKept _)))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_sampler_archive_specifications :
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {unread : Fin (slots+1) → BucketTape}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archived : BernsteinSamplerArchive strength maxBirth slots B η ledger unread authority),
    BernsteinSamplerArchive strength maxBirth slots B η ledger unread) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches following : List PieceBatch} {s t : ArithmeticState}
    {before : SchedulerLiveLedger regs batches s} {after : SchedulerLiveLedger regs following t}
    {unread future : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η before unread authority)
    (batch : PieceBatch) (member : batch ∈ batches)
    (slotAt : after.slot batch.start.key = before.slot batch.start.key)
    (pausedAt : after.paused batch.start.key = before.paused batch.start.key)
    (tape : ∀ fit : before.slot batch.start.key < slots+1,
      future ⟨after.slot batch.start.key,by rwa [slotAt]⟩ = unread ⟨before.slot batch.start.key,fit⟩),
    ∃ fit : after.slot batch.start.key < slots+1,
      ∃ actual : BernsteinLiveSampler strength maxBirth B η batch (after.paused batch.start.key),
        let shifted := future ⟨after.slot batch.start.key,fit⟩ =
          (fun i => actual.tape ((after.paused batch.start.key).history.2.2.length+i))
        match authority with
        | none => shifted
        | some valid => shifted ∧ valid (after.slot batch.start.key) actual.strategy actual.tape) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches following : List PieceBatch} {s t : ArithmeticState}
    {before : SchedulerLiveLedger regs batches s} {after : SchedulerLiveLedger regs following t}
    {unread future : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η before unread authority)
    (included : ∀ b ∈ following, b ∈ batches)
    (slot : ∀ b ∈ following, after.slot b.start.key = before.slot b.start.key)
    (paused : ∀ b ∈ following, after.paused b.start.key = before.paused b.start.key)
    (tape : future = unread),
    BernsteinSamplerArchive strength maxBirth slots B η after future authority) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s} {streams : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger streams),
    ∀ b ∈ batches, (readOutput (ledger.paused b.start.key).machine).length ≤ maxBirth) ∧
  (∀ {strength maxBirth slots key : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.remove key)) t}
    {unread : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread)
    (slotsKept : ∀ other, other ≠ key → next.slot other = old.slot other)
    (paused : next.paused = old.paused),
    BernsteinSamplerArchive strength maxBirth slots B η next unread) ∧
  (∀ {strength maxBirth slots : ℕ} {B : ResourceBounds} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    {unread : Fin (slots+1) → BucketTape} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread authority)
    (batches : after = before) (slotsKept : next.slot = old.slot) (paused : next.paused = old.paused),
    BernsteinSamplerArchive strength maxBirth slots B η next unread authority) ∧
  (∀ {strength maxBirth slots key : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {parents : List ℕ} {edges : Graph} {batches : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t}
    {unread following : Fin (slots+1) → BucketTape} {strategy : Strategy} {tape : BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread)
    (freshKey : ∀ b ∈ batches, b.start.key ≠ key)
    (used : s.nr 59 < slots+1) (slot : next.slot key = s.nr 59)
    (others : ∀ other, other ≠ key → next.slot other = old.slot other ∧ next.paused other = old.paused other)
    (shifted : following = Function.update unread ⟨s.nr 59,used⟩
      (fun i => tape ((next.paused key).history.2.2.length+i)))
    (checkpoint : Nonempty (SchedulerSamplerCheckpoint strength η (initialPieceBatch (newPiece key parents edges))
      strategy tape (next.paused key)))
    (capacity : edges.length ≤ maxBirth)
    (validBirth : ValidGraph parents.length edges) (unitBirth : UnweightedInput edges)
    (unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (ordinal : (next.paused key).outputs.length = 1)
    (success : Successful (sampledRefreshProgram strength) B parents.length edges.length 0 edges.length η edges true strategy
      (fun live H => opNorm (laplacian parents.length H-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) tape),
    BernsteinSamplerArchive strength maxBirth slots B η next following) ∧
  (∀ {strength maxBirth slots id : ℕ} {B : ResourceBounds} {η : ℝ} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s t : ArithmeticState} {b : PieceBatch}
    {old : SchedulerLiveLedger regs batches s}
    {next : SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge b.start.key id)) t}
    {unread following : Fin (slots+1) → BucketTape}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η old unread) (member : b ∈ batches)
    (actual : BernsteinLiveSampler strength maxBirth B η b (old.paused b.start.key))
    (fit : old.slot b.start.key < slots+1) (slotsKept : next.slot = old.slot)
    (others : ∀ other, other ≠ b.start.key → next.paused other = old.paused other)
    (shifted : following = Function.update unread ⟨old.slot b.start.key,fit⟩
      (fun i => actual.tape ((next.paused b.start.key).history.2.2.length+i)))
    (checkpoint : Nonempty (SchedulerSamplerCheckpoint strength η {b with erasedRev := id::b.erasedRev}
      actual.strategy actual.tape (next.paused b.start.key)))
    (published : (next.paused b.start.key).outputs.length = (old.paused b.start.key).outputs.length+1)
    (removed : ({b with erasedRev := id::b.erasedRev} : PieceBatch).checkpoint.live.length+1 =
      b.checkpoint.live.length),
    BernsteinSamplerArchive strength maxBirth slots B η next following) :=
  ⟨@BernsteinSamplerArchive.forget_authority, @BernsteinSamplerArchive.keep, @BernsteinSamplerArchive.transport, @BernsteinSamplerArchive.output_rows, @BernsteinSamplerArchive.retire, @BernsteinSamplerArchive.same_batches, @BernsteinSamplerArchive.birth, @BernsteinSamplerArchive.erase⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open private capacityLogFactor additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

namespace AdaptiveRefresh.Main.Reduction

private theorem schedulerBudgetImported_schedulerConductance_spec : (∀ {K : ℝ} (hK : 0 < K) (m : ℕ),
    0 < schedulerConductance K m ∧ schedulerConductance K m ≤ (K * logCapacity m ^ 4)⁻¹) :=
  scheduler_parameter_specifications.2.1

private theorem schedulerBudgetImported_scheduler_accuracy_inv_bound : (∀ {C K ε : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (m : ℕ),
    (schedulerAccuracy C (schedulerConductance K m) ε)⁻¹ ≤
      additiveScaleConstant C K * logCapacity m ^ 20 * ε⁻¹) :=
  scheduler_parameter_specifications.2.2.2.2.2.2.2.2.2.2

private theorem schedulerBudgetImported_scheduler_prefix_work_transfer : (∀ {L E D F rows decomposerWork total : ℝ}
    {j a δ : ℕ} (hL : 1 ≤ L) (hE : 1 ≤ E) (hF : 0 ≤ F)
    (hRows : rows ≤ D * (j + 1) * L ^ 19)
    (hDecomposer : decomposerWork ≤ D * (j + 1) * L ^ 19)
    (hTotal : total ≤ F * L ^ δ * E ^ a * (rows + decomposerWork + (j + 1))),
    total ≤ F * (2 * D + 1) * (j + 1) * L ^ (19 + δ) * E ^ a) :=
  scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem scheduler_logCapacity_nonneg (m : ℕ) : 0 ≤ logCapacity m := by
  have hBase : 1 ≤ ((max 2 m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 m by omega)
  exact add_nonneg (by norm_num) (Real.log_nonneg hBase)

private theorem scheduler_combined_size_bound (B : ResourceBounds) (hB : PositiveBounds B)
    {C K ε : ℝ} (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (n m : ℕ) :
    let L := logCapacity m
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    let a := B.sizeAccuracyExponent
    let l := B.sizeLogExponent
    B.sizeConstant * L ^ l * η⁻¹ ^ a * (C * n * L ^ 3) ≤
      (B.sizeConstant * C * (additiveScaleConstant C K) ^ a) *
        n * L ^ (l + 20 * a + 3) * ε⁻¹ ^ a := by
  let L := logCapacity m
  let η := schedulerAccuracy C (schedulerConductance K m) ε
  let a := B.sizeAccuracyExponent
  let l := B.sizeLogExponent
  let D := additiveScaleConstant C K
  have hL : 0 ≤ L := scheduler_logCapacity_nonneg m
  have hη : 0 < η := by
    dsimp [η, schedulerAccuracy]
    have hφ := (schedulerBudgetImported_schedulerConductance_spec hK m).1
    positivity
  have hBase : 0 ≤ B.sizeConstant * L ^ l :=
    mul_nonneg hB.1.le (pow_nonneg hL _)
  have hOuter : 0 ≤ C * (n : ℝ) * L ^ 3 :=
    mul_nonneg (mul_nonneg hC.le (by positivity)) (pow_nonneg hL _)
  have hInv : η⁻¹ ≤ D * L ^ 20 * ε⁻¹ := schedulerBudgetImported_scheduler_accuracy_inv_bound hC hK hε m
  calc
    _ ≤ B.sizeConstant * L ^ l * (D * L ^ 20 * ε⁻¹) ^ a * (C * n * L ^ 3) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hη.le) hInv _) hBase) hOuter
    _ = _ := by
      change B.sizeConstant * L ^ l * (D * L ^ 20 * ε⁻¹) ^ a * (C * n * L ^ 3) =
        B.sizeConstant * C * D ^ a * n * L ^ (l + 20 * a + 3) * ε⁻¹ ^ a
      rw [pow_add, pow_add, pow_mul]
      simp only [mul_pow]
      ring

/-- Convert a child's local update or initialization rate to the
parent's accuracy and capacity scale. -/
private theorem scheduler_child_work_factors {C K ε : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hε : 0 < ε) (m exponent : ℕ) :
    let L := logCapacity m
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    L^exponent * η⁻¹^4 ≤ additiveScaleConstant C K ^ 4 * L^(exponent+80) * ε⁻¹^4 := by
  let L := logCapacity m
  let η := schedulerAccuracy C (schedulerConductance K m) ε
  let A := additiveScaleConstant C K
  have hη : 0 < η := by
    dsimp [η,schedulerAccuracy]
    have hφ := (schedulerBudgetImported_schedulerConductance_spec hK m).1
    positivity
  have hInv : η⁻¹ ≤ A*L^20*ε⁻¹ := schedulerBudgetImported_scheduler_accuracy_inv_bound hC hK hε m
  have hL : 0 ≤ L := scheduler_logCapacity_nonneg m
  calc
    _ ≤ L^exponent * (A*L^20*ε⁻¹)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hη.le) hInv _) (pow_nonneg hL _)
    _ = _ := by
      change L^exponent * (A*L^20*ε⁻¹)^4 = A^4 * L^(exponent+80) * ε⁻¹^4
      rw [pow_add]
      simp only [mul_pow,← pow_mul]
      ring

private theorem bernsteinResourceBounds_positive {C K sizeRate initRate workRate decompositionRate : ℝ}
    (hC : 0 < C) (hK : 0 < K) (size : 0 < sizeRate) (startup : 0 < initRate) (work : 0 < workRate)
    (decomposition : 0 ≤ decompositionRate) (initLog workLog : ℕ) :
    PositiveBounds (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) := by
  unfold PositiveBounds bernsteinResourceBounds
  have factor : 0 < capacityLogFactor := by
    have logPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold capacityLogFactor
    positivity
  have scale : 0 < additiveScaleConstant C K := by
    unfold additiveScaleConstant
    positivity
  exact ⟨by positivity,startup,by positivity⟩

private theorem bernsteinResourceBounds_size (C K sizeRate initRate workRate decompositionRate ε : ℝ)
    (hC : 0 < C) (hK : 0 < K) (rate : 0 < sizeRate) (hε : 0 < ε)
    (initLog workLog n m : ℕ) :
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    let A := sizeRate*logCapacity m^4*η⁻¹^2
    A*(C*n*logCapacity m^3) ≤
      sizeBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) n m ε := by
  let base : ResourceBounds := ⟨sizeRate,1,1,4,2,0,0,0,0⟩
  have positive : PositiveBounds base := ⟨rate,by norm_num,by norm_num⟩
  simpa only [base,sizeBudget,bernsteinResourceBounds] using scheduler_combined_size_bound base positive hC hK hε n m

private theorem bernsteinResourceBounds_init (C K sizeRate workRate decompositionRate ε : ℝ)
    (startupRate rootRate : ℝ) (startup : 0 ≤ startupRate) (root : 0 ≤ rootRate)
    (positive : 0 < ε) (small : ε ≤ 1) (startupLog updateLog n m : ℕ)
    (rows decomposerWork total : ℝ)
    (records : rows ≤ rootRate*(n+m+1)*logCapacity m^9)
    (rootCost : decomposerWork ≤ rootRate*(n+m+1)*logCapacity m^9)
    (cost : total ≤ startupRate*logCapacity m^startupLog*ε⁻¹^4*(rows+decomposerWork+(n+m+1))) :
    total ≤ initBudget
      (bernsteinResourceBounds C K sizeRate (startupRate*(2*rootRate+1)) workRate decompositionRate
        (9+startupLog) updateLog) n m ε := by
  have logGe : 1 ≤ logCapacity m := by
    unfold logCapacity
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega)))
  have one : (n : ℝ)+m+1 ≤ ((n : ℝ)+m+1)*logCapacity m^9 := by
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ logGe)
  have charged : rows+decomposerWork+(n+m+1) ≤ (2*rootRate+1)*(n+m+1)*logCapacity m^9 := by
    calc
      _ ≤ rootRate*(n+m+1)*logCapacity m^9+rootRate*(n+m+1)*logCapacity m^9+
          (n+m+1)*logCapacity m^9 := add_le_add (add_le_add records rootCost) one
      _ = _ := by ring
  apply cost.trans
  calc
    _ ≤ (startupRate*logCapacity m^startupLog*ε⁻¹^4)*((2*rootRate+1)*(n+m+1)*logCapacity m^9) :=
      mul_le_mul_of_nonneg_left charged (by positivity)
    _ = _ := by
      unfold initBudget bernsteinResourceBounds
      rw [pow_add]
      ring

private theorem bernsteinResourceBounds_update (C K sizeRate initRate workRate decompositionRate ε : ℝ)
    (work : 0 ≤ workRate) (pos : 0 < ε) (small : ε ≤ 1) (initLog workLog m j : ℕ)
    (rows decomposerWork total : ℝ)
    (records : rows ≤ decompositionRate*(j+1)*logCapacity m^19)
    (rootCost : decomposerWork ≤ decompositionRate*(j+1)*logCapacity m^19)
    (cost : total ≤ workRate*logCapacity m^workLog*ε⁻¹^4*(rows+decomposerWork+(j+1))) :
    total ≤ updateBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) m j ε := by
  have logGe : 1 ≤ logCapacity m := by
    unfold logCapacity
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega)))
  have invGe : 1 ≤ ε⁻¹ := (one_le_inv₀ pos).mpr small
  simpa only [updateBudget,bernsteinResourceBounds] using
    schedulerBudgetImported_scheduler_prefix_work_transfer (j := j) (a := 4) (δ := workLog) logGe invGe work records rootCost cost

private theorem params_capacityBits_le_real_log : (∀ (m : ℕ),
    (capacityBits (max 2 m) : ℝ) ≤ 1 + Real.log (max 2 m : ℕ) / Real.log 2) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem SchedulerPrefixCharge.bound : (∀ {rootRate administrativeRate loadRate eraseRate rows sourceWork frames total : ℕ}
    (prefixCharge : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total),
    total ≤ (rootRate+administrativeRate+max loadRate (2*eraseRate))*(rows+sourceWork+frames)) :=
  scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem two_mul_bits_le_scaled_logCapacity (m : ℕ) :
    2 * (capacityBits (max 2 m) : ℝ) ≤ capacityLogFactor * logCapacity m := by
  let x := Real.log (max 2 m : ℕ)
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega))
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hBits := params_capacityBits_le_real_log m
  change 2 * (capacityBits (max 2 m) : ℝ) ≤ capacityLogFactor * (1 + x)
  apply (mul_le_mul_of_nonneg_left hBits (by norm_num : (0 : ℝ) ≤ 2)).trans
  change 2 * (1 + x / Real.log 2) ≤ (2 + 2 / Real.log 2) * (1 + x)
  have h₁ : 0 ≤ 2 / Real.log (2 : ℝ) := by positivity
  have h₂ : 0 ≤ 2 * x := by positivity
  calc
    _ ≤ 2 * (1 + x / Real.log 2) + (2 / Real.log 2 + 2 * x) :=
      le_add_of_nonneg_right (add_nonneg h₁ h₂)
    _ = _ := by ring

private theorem bernsteinPrefixCharge_updateBudget
    (C K sizeRate initRate workRate decompositionRate ε : ℝ) (initLog workLog m frames : ℕ)
    {rootRate administrativeRate loadRate eraseRate rows sourceWork total : ℕ}
    (charge : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total)
    (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+administrativeRate+max loadRate (2*eraseRate) : ℕ) : ℝ) ≤
      workRate*logCapacity m^workLog*ε⁻¹^4)
    (rowsBound : (rows : ℝ) ≤ decompositionRate*(frames+1)*logCapacity m^19)
    (rootBound : (sourceWork : ℝ) ≤ decompositionRate*(frames+1)*logCapacity m^19) :
    (total : ℝ) ≤ updateBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) m frames ε := by
  apply bernsteinResourceBounds_update C K sizeRate initRate workRate decompositionRate ε
    nonnegative positive small initLog workLog m frames rows sourceWork total rowsBound rootBound
  have numeric : (total : ℝ) ≤ ((rootRate+administrativeRate+max loadRate (2*eraseRate) : ℕ) : ℝ)*
      ((rows : ℝ)+sourceWork+frames) := by
    exact_mod_cast charge.bound
  have positiveRate : 0 ≤ workRate*logCapacity m^workLog*ε⁻¹^4 := by
    exact (by positivity : 0 ≤ ((rootRate+administrativeRate+max loadRate (2*eraseRate) : ℕ) : ℝ)).trans rate
  exact (numeric.trans (mul_le_mul_of_nonneg_right rate (by positivity))).trans
    (mul_le_mul_of_nonneg_left (by linarith) positiveRate)

private theorem bernsteinScheduler_rate_domination (d regs dispatchLimit m : ℕ) (native : ℝ) (ε : ℝ)
    (nativeNonneg : 0 ≤ native) (positive : 0 < ε) (small : ε ≤ 1) (dense : 2 ≤ m) :
    let L := logCapacity m
    let bits := (d+1)*capacityBits m
    let n := ⌈native*L^88*ε⁻¹^4⌉₊
    let r := regs+dispatchLimit+1
    let rootRate := 128*r*(bits+1)
    let adminRate := 256*(bits+1)
    let birthRate := 1024*(regs+1)*(bits+1)^2*(n+1)
    let eraseRate := 2048*r*(bits+1)^2*(3*n+1)
    let bitScale := (d+1 : ℝ)*capacityLogFactor+1
    let coefficient := 32768*(r : ℝ)*bitScale^2*(native+2)
    ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ coefficient*L^90*ε⁻¹^4 := by
  dsimp only
  let L := logCapacity m
  let b := (d+1)*capacityBits m
  let R := (regs+dispatchLimit+1 : ℕ)
  let X := L^88*ε⁻¹^4
  let z := ⌈native*L^88*ε⁻¹^4⌉₊
  let bitScale := (d+1 : ℝ)*capacityLogFactor+1
  have logGe : 1 ≤ L := by
    unfold L logCapacity
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast (show 1 ≤ max 2 m by omega)))
  have inverseGe : 1 ≤ ε⁻¹ := (one_le_inv₀ positive).mpr small
  have lPos : 0 ≤ L := (by norm_num : (0 : ℝ) ≤ 1).trans logGe
  have xNonneg : 0 ≤ X := by dsimp only [X]; positivity
  have xGe : 1 ≤ X := by dsimp [X]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ logGe) (one_le_pow₀ inverseGe)
  have br : (b : ℝ)+1 ≤ bitScale*L := by
    have h := two_mul_bits_le_scaled_logCapacity m
    rw [max_eq_right dense] at h
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ d+1 by positivity)
    dsimp [b,bitScale,L] at *
    push_cast
    nlinarith
  have ceilBound : (z : ℝ)+1 ≤ (native+2)*X := by
    have up : (z : ℝ) < native*X+1 := by
      rw [show native*X = native*L^88*ε⁻¹^4 by dsimp [X]; ring]
      exact Nat.ceil_lt_add_one (by positivity)
    calc
      _ ≤ native*X+2 := by linarith only [up]
      _ ≤ native*X+2*X := add_le_add (le_refl _) (by linarith only [xGe])
      _ = _ := by ring
  have dispatchGe : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by unfold R; omega)
  have squareGe : (b : ℝ)+1 ≤ (bitScale*L)^2 := by
    have positiveBase : 1 ≤ bitScale*L := by linarith [br,Nat.cast_nonneg (α := ℝ) b]
    exact br.trans (by nlinarith)
  have childChoose :
      max (1024*(regs+1)*(b+1)^2*(z+1)) (2*(2048*R*(b+1)^2*(3*z+1))) =
        2*(2048*R*(b+1)^2*(3*z+1)) := by
    apply max_eq_right
    have r : regs+1 ≤ R := by unfold R; omega
    have n : z+1 ≤ 3*z+1 := by omega
    calc
      _ ≤ 2048*R*(b+1)^2*(3*z+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide : (1024 : ℕ) ≤ 2048) r) le_rfl) n
      _ ≤ _ := by omega
  rw [show (d+1)*capacityBits m = b from rfl]
  change ((128*R*(b+1)+256*(b+1)+max (1024*(regs+1)*(b+1)^2*(z+1))
    (2*(2048*R*(b+1)^2*(3*z+1))) : ℕ) : ℝ) ≤ 32768*(R : ℝ)*bitScale^2*(native+2)*L^90*ε⁻¹^4
  rw [childChoose]
  push_cast
  have bitsNonneg : 0 ≤ (b : ℝ)+1 := add_nonneg (Nat.cast_nonneg b) zero_le_one
  have sq : ((b : ℝ)+1)^2 ≤ (bitScale*L)^2 := pow_le_pow_left₀ bitsNonneg br _
  have zBound : 3*(z : ℝ)+1 ≤ 3*((native+2)*X) := by linarith only [ceilBound]
  have squareNonneg : 0 ≤ (bitScale*L)^2 := sq_nonneg _
  have rateGe : 1 ≤ (native+2)*X := by
    exact one_le_mul_of_one_le_of_one_le (by linarith only [nativeNonneg]) xGe
  have dispatchNonneg : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
  have scaledDispatchNonneg : 0 ≤ 384*(R : ℝ) := mul_nonneg (by norm_num) dispatchNonneg
  have terms : 128*(R : ℝ)*((b : ℝ)+1)+256*((b : ℝ)+1) ≤
      384*(R : ℝ)*(bitScale*L)^2*((native+2)*X) := by
    have coef : 128*(R : ℝ)+256 ≤ 384*R := by linarith only [dispatchGe]
    calc
      _ = (128*(R : ℝ)+256)*((b : ℝ)+1) := by ring
      _ ≤ 384*(R : ℝ)*(bitScale*L)^2 :=
        mul_le_mul coef squareGe bitsNonneg scaledDispatchNonneg
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg scaledDispatchNonneg squareNonneg) rateGe
  have sample : 2*(2048*(R : ℝ)*((b : ℝ)+1)^2*(3*(z : ℝ)+1)) ≤
      12288*(R : ℝ)*(bitScale*L)^2*((native+2)*X) := by
    have dispatch : 0 ≤ 2048*(R : ℝ) := mul_nonneg (by norm_num) dispatchNonneg
    have draws : 0 ≤ 3*(z : ℝ)+1 := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg z)) zero_le_one
    calc
      _ ≤ 2*(2048*(R : ℝ)*(bitScale*L)^2*(3*((native+2)*X))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left sq dispatch) zBound
          draws (mul_nonneg dispatch squareNonneg)
      _ = _ := by ring
  calc
    _ ≤ 384*(R : ℝ)*(bitScale*L)^2*((native+2)*X) +
        12288*(R : ℝ)*(bitScale*L)^2*((native+2)*X) := add_le_add terms sample
    _ = (384+12288)*(R : ℝ)*(bitScale*L)^2*((native+2)*X) := by ring
    _ ≤ 32768*(R : ℝ)*(bitScale*L)^2*((native+2)*X) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg R)) squareNonneg)
        ((by norm_num : (0 : ℝ) ≤ 1).trans rateGe)
    _ = _ := by dsimp [X]; rw [show (90 : ℕ) = 2+88 by decide,pow_add]; ring

private theorem bernsteinScheduler_startup_rate (d regs dispatchLimit m : ℕ) (native ε : ℝ)
    (nonneg : 0 ≤ native) (positive : 0 < ε) (small : ε ≤ 1) (dense : 2 ≤ m) :
    let bits := (d+1)*capacityBits m
    let nativeRate := ⌈native*logCapacity m^88*ε⁻¹^4⌉₊
    let birthRate := 1024*(regs+1)*(bits+1)^2*(nativeRate+1)
    let coefficient := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(native+2)
    ((birthRate+512*(regs+1)*(bits+1) : ℕ) : ℝ) ≤ coefficient*logCapacity m^90*ε⁻¹^4 := by
  dsimp only
  let b := (d+1)*capacityBits m
  let N := ⌈native*logCapacity m^88*ε⁻¹^4⌉₊
  let R := regs+dispatchLimit+1
  let birth := 1024*(regs+1)*(b+1)^2*(N+1)
  let erase := 2048*R*(b+1)^2*(3*N+1)
  have admin : 512*(regs+1)*(b+1) ≤ 4*(128*R*(b+1)) := by
    have included : regs+1 ≤ R := by dsimp [R]; omega
    calc
      _ ≤ 512*R*(b+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ included)
      _ = _ := by ring
  have total : birth+512*(regs+1)*(b+1) ≤ 4*(128*R*(b+1)+256*(b+1)+max birth (2*erase)) := by
    have sample : birth ≤ max birth (2*erase) := le_max_left _ _
    omega
  have numeric := bernsteinScheduler_rate_domination d regs dispatchLimit m native ε nonneg positive small dense
  calc
    _ ≤ (4 : ℝ)*(((128*R*(b+1)+256*(b+1)+max birth (2*erase)) : ℕ) : ℝ) := by exact_mod_cast total
    _ ≤ 4*(32768*(R : ℝ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(native+2)*logCapacity m^90*ε⁻¹^4) :=
      mul_le_mul_of_nonneg_left numeric (by norm_num)
    _ = _ := by dsimp only [R]; push_cast; ring

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_resource_bound_specifications :
  (∀ (B : ResourceBounds) (hB : PositiveBounds B)
    {C K ε : ℝ} (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε) (n m : ℕ),
    let L := logCapacity m
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    let a := B.sizeAccuracyExponent
    let l := B.sizeLogExponent
    B.sizeConstant * L ^ l * η⁻¹ ^ a * (C * n * L ^ 3) ≤
      (B.sizeConstant * C * (additiveScaleConstant C K) ^ a) *
        n * L ^ (l + 20 * a + 3) * ε⁻¹ ^ a) ∧
  (∀ {C K ε : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hε : 0 < ε) (m exponent : ℕ),
    let L := logCapacity m
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    L^exponent * η⁻¹^4 ≤ additiveScaleConstant C K ^ 4 * L^(exponent+80) * ε⁻¹^4) ∧
  (∀ {C K sizeRate initRate workRate decompositionRate : ℝ}
    (hC : 0 < C) (hK : 0 < K) (size : 0 < sizeRate) (startup : 0 < initRate) (work : 0 < workRate)
    (decomposition : 0 ≤ decompositionRate) (initLog workLog : ℕ),
    PositiveBounds (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog)) ∧
  (∀ (C K sizeRate initRate workRate decompositionRate ε : ℝ)
    (hC : 0 < C) (hK : 0 < K) (rate : 0 < sizeRate) (hε : 0 < ε)
    (initLog workLog n m : ℕ),
    let η := schedulerAccuracy C (schedulerConductance K m) ε
    let A := sizeRate*logCapacity m^4*η⁻¹^2
    A*(C*n*logCapacity m^3) ≤
      sizeBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) n m ε) ∧
  (∀ (C K sizeRate workRate decompositionRate ε : ℝ)
    (startupRate rootRate : ℝ) (startup : 0 ≤ startupRate) (root : 0 ≤ rootRate)
    (positive : 0 < ε) (small : ε ≤ 1) (startupLog updateLog n m : ℕ)
    (rows decomposerWork total : ℝ)
    (records : rows ≤ rootRate*(n+m+1)*logCapacity m^9)
    (rootCost : decomposerWork ≤ rootRate*(n+m+1)*logCapacity m^9)
    (cost : total ≤ startupRate*logCapacity m^startupLog*ε⁻¹^4*(rows+decomposerWork+(n+m+1))),
    total ≤ initBudget
      (bernsteinResourceBounds C K sizeRate (startupRate*(2*rootRate+1)) workRate decompositionRate
        (9+startupLog) updateLog) n m ε) ∧
  (∀ (C K sizeRate initRate workRate decompositionRate ε : ℝ)
    (work : 0 ≤ workRate) (pos : 0 < ε) (small : ε ≤ 1) (initLog workLog m j : ℕ)
    (rows decomposerWork total : ℝ)
    (records : rows ≤ decompositionRate*(j+1)*logCapacity m^19)
    (rootCost : decomposerWork ≤ decompositionRate*(j+1)*logCapacity m^19)
    (cost : total ≤ workRate*logCapacity m^workLog*ε⁻¹^4*(rows+decomposerWork+(j+1))),
    total ≤ updateBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) m j ε) ∧
  (∀ (C K sizeRate initRate workRate decompositionRate ε : ℝ) (initLog workLog m frames : ℕ)
    {rootRate administrativeRate loadRate eraseRate rows sourceWork total : ℕ}
    (charge : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total)
    (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+administrativeRate+max loadRate (2*eraseRate) : ℕ) : ℝ) ≤
      workRate*logCapacity m^workLog*ε⁻¹^4)
    (rowsBound : (rows : ℝ) ≤ decompositionRate*(frames+1)*logCapacity m^19)
    (rootBound : (sourceWork : ℝ) ≤ decompositionRate*(frames+1)*logCapacity m^19),
    (total : ℝ) ≤ updateBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) m frames ε) ∧
  (∀ (d regs dispatchLimit m : ℕ) (native : ℝ) (ε : ℝ)
    (nativeNonneg : 0 ≤ native) (positive : 0 < ε) (small : ε ≤ 1) (dense : 2 ≤ m),
    let L := logCapacity m
    let bits := (d+1)*capacityBits m
    let n := ⌈native*L^88*ε⁻¹^4⌉₊
    let r := regs+dispatchLimit+1
    let rootRate := 128*r*(bits+1)
    let adminRate := 256*(bits+1)
    let birthRate := 1024*(regs+1)*(bits+1)^2*(n+1)
    let eraseRate := 2048*r*(bits+1)^2*(3*n+1)
    let bitScale := (d+1 : ℝ)*capacityLogFactor+1
    let coefficient := 32768*(r : ℝ)*bitScale^2*(native+2)
    ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ coefficient*L^90*ε⁻¹^4) ∧
  (∀ (d regs dispatchLimit m : ℕ) (native ε : ℝ)
    (nonneg : 0 ≤ native) (positive : 0 < ε) (small : ε ≤ 1) (dense : 2 ≤ m),
    let bits := (d+1)*capacityBits m
    let nativeRate := ⌈native*logCapacity m^88*ε⁻¹^4⌉₊
    let birthRate := 1024*(regs+1)*(bits+1)^2*(nativeRate+1)
    let coefficient := 131072*(regs+dispatchLimit+1 : ℕ)*((d+1 : ℝ)*capacityLogFactor+1)^2*(native+2)
    ((birthRate+512*(regs+1)*(bits+1) : ℕ) : ℝ) ≤ coefficient*logCapacity m^90*ε⁻¹^4) :=
  ⟨@scheduler_combined_size_bound,
    @scheduler_child_work_factors,
    @bernsteinResourceBounds_positive,
    @bernsteinResourceBounds_size,
    @bernsteinResourceBounds_init,
    @bernsteinResourceBounds_update,
    @bernsteinPrefixCharge_updateBudget,
    @bernsteinScheduler_rate_domination,
    @bernsteinScheduler_startup_rate⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

private theorem replayInvariant_fold_key (ids : List ℕ) (p : ExpanderPiece) :
    (ids.foldr (fun id p => eraseFromPiece p id) p).key = p.key := by
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

private theorem replayInvariant_checkpoint_key (batch : PieceBatch) :
    batch.checkpoint.key = batch.start.key :=
  replayInvariant_fold_key batch.erasedRev batch.start

private theorem replayInvariant_advanceFrameReplay_survivors : (∀ (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch),
    advanceFrameReplay
      ⟨frameRecordCount (edit::rest),(fun key => lastRemovalRank key (edit::rest)),survivingOldBatches (edit::rest) batches⟩ edit =
    ⟨frameRecordCount rest,(fun key => lastRemovalRank key rest),survivingOldBatches rest (advancePieceBatches batches edit)⟩) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem replayInvariant_surviving_erase_has_live_edge : (∀ (batches : List PieceBatch) (rest : List PieceEdit) (key id : ℕ)
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (batches.map PieceBatch.checkpoint) (.eraseEdge key id) = some next)
    (kept : .remove key ∉ rest),
    ∃ b ∈ survivingOldBatches (.eraseEdge key id::rest) batches,
      b.start.key = key ∧ ∃ e ∈ b.checkpoint.live, e.id = id) :=
  scheduler_frame_normalization_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem replayInvariant_lastRemovalRank_eq_zero : (∀ (key : ℕ) (edits : List PieceEdit),
    lastRemovalRank key edits = 0 ↔ PieceEdit.remove key ∉ edits) :=
  scheduler_frame_normalization_specifications.2.2.1

private theorem replayInvariant_checkpoint_advance : (∀ {batches : List PieceBatch} {edit : PieceEdit} {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next),
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next) :=
  scheduler_initial_normalization_specifications.1

private theorem replayInvariant_pieceEditRecords_sum_of_decode : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

private theorem SchedulerSavedInitialReport.preserve : (∀ {origin s t : ArithmeticState}
    (saved : SchedulerSavedInitialReport origin s)
    (width : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (natRoot : contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView s.nm (s.nr 56) (s.nr 2) 1)
    (realRoot : contextBankView t.rm (s.nr 56) (s.nr 2) 1 = contextBankView s.rm (s.nr 56) (s.nr 2) 1)
    (shadow : let slot := 2^s.nr 2-1
      contextBankView t.nm (s.nr 56) (s.nr 2) slot = contextBankView s.nm (s.nr 56) (s.nr 2) slot),
    SchedulerSavedInitialReport origin t) :=
  scheduler_root_report_restore_specifications.1

private theorem weaklyRetainsBatch (edits : List PieceEdit) (batches : List PieceBatch)
    (piece : ExpanderPiece) (kept : PieceEdit.remove piece.key ∉ edits)
    (existsBatch : ∃ b ∈ batches, b.start = piece) :
    ∃ b ∈ edits.foldl advancePieceBatches batches, b.start = piece := by
  induction edits generalizing batches with
  | nil => exact existsBatch
  | cons e rest ih =>
    apply ih (advancePieceBatches batches e) (fun hr => kept (List.mem_cons_of_mem _ hr))
    obtain ⟨b, mem, rfl⟩ := existsBatch
    cases e with
    | remove key =>
      have different : b.start.key ≠ key := by
        intro eq
        exact kept (List.mem_cons.mpr (Or.inl (by rw [eq])))
      exact ⟨b,List.mem_filter.mpr ⟨mem,by simp [different]⟩,rfl⟩
    | eraseEdge key id =>
      refine ⟨_,List.mem_map_of_mem mem,?_⟩
      split <;> rfl
    | create key parents edges =>
      exact ⟨b,List.mem_cons_of_mem _ mem,rfl⟩

private theorem sampler_has_original {pieces samplers : List PieceBatch}
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers) {b : PieceBatch}
    (member : b ∈ samplers) : ∃ p ∈ pieces, SamplerMatchesPiece p b := by
  induction related with
  | nil => simp at member
  | @cons p q ps qs head rest ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨p,by simp,head⟩
    · obtain ⟨prior,found,same⟩ := ih tail
      exact ⟨prior,List.mem_cons_of_mem _ found,same⟩

private theorem birth_batches_sublist (edits : List PieceEdit) (batches : List PieceBatch)
    (births : ∀ e ∈ edits, e.isBirth) : batches.Sublist (edits.foldl advancePieceBatches batches) := by
  induction edits generalizing batches with
  | nil => exact .refl _
  | cons edit rest ih =>
    have first := births edit (by simp)
    cases edit with
    | remove key => exact first.elim
    | eraseEdge key id => exact first.elim
    | create key parents edges =>
      exact (List.sublist_cons_self _ _).trans
        (ih (advancePieceBatches batches (.create key parents edges))
          (fun e he => births e (List.mem_cons_of_mem _ he)))

private def BernsteinReplayEdits.advance {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit}
    {final : List PieceBatch} (ready : BernsteinReplayEdits scan (edit::rest) final) :
    BernsteinReplayEdits (advanceFrameReplay scan edit) rest final := by
  refine ⟨advancePieceBatches ready.logical edit,?_,?_,ready.finish⟩
  · exact (congrArg (fun previous => advanceFrameReplay previous edit) ready.identity).trans
      (replayInvariant_advanceFrameReplay_survivors edit rest ready.logical)
  · have pending := ready.pending
    simp only [applyPieceEdits] at pending
    cases applied : applyPieceEdit (ready.logical.map PieceBatch.checkpoint) edit with
    | none => simp [applied] at pending
    | some next =>
       rw [applied] at pending
       change applyPieceEdits next rest = _ at pending
       rw [replayInvariant_checkpoint_advance applied]
       exact pending

private theorem BernsteinReplayEdits.advance_witness {scan : FrameScanState} {edit : PieceEdit}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (edit::rest) final) :
    ∃ advanced : BernsteinReplayEdits (advanceFrameReplay scan edit) rest final,
      advanced.logical = advancePieceBatches ready.logical edit := by
  exact ⟨ready.advance, rfl⟩

private theorem BernsteinReplayEdits.erase_present {scan : FrameScanState} {key id : ℕ} {rest : List PieceEdit}
    {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (kept : .remove key ∉ rest) :
    ∃ b ∈ scan.batches, b.start.key = key ∧ ∃ e ∈ b.checkpoint.live, e.id = id := by
  have pending := ready.pending
  simp only [applyPieceEdits] at pending
  cases applied : applyPieceEdit (ready.logical.map PieceBatch.checkpoint) (.eraseEdge key id) with
  | none => simp [applied] at pending
  | some next =>
    rw [ready.identity]
    exact replayInvariant_surviving_erase_has_live_edge ready.logical rest key id applied kept

private theorem BernsteinReplayEdits.create_fresh {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final) :
    ∀ b ∈ scan.batches, b.start.key ≠ key := by
  intro b member eq
  have full : b ∈ ready.logical := by
    rw [ready.identity] at member
    exact (List.mem_filter.mp member).1
  have found : (ready.logical.map PieceBatch.checkpoint).any (fun p => p.key == key) = true := by
    apply List.any_eq_true.mpr
    exact ⟨b.checkpoint,List.mem_map_of_mem full,
      beq_iff_eq.mpr ((replayInvariant_checkpoint_key b).trans eq)⟩
  have pending := ready.pending
  simp [applyPieceEdits,applyPieceEdit,found] at pending

private theorem BernsteinReplayEdits.create_survives {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (kept : .remove key ∉ rest) :
    ∃ b ∈ final, b.start = newPiece key parents edges := by
  rw [← ready.finish,List.foldl_cons]
  apply weaklyRetainsBatch rest _ (newPiece key parents edges) kept
  exact ⟨initialPieceBatch (newPiece key parents edges),by simp [advancePieceBatches],rfl⟩

private theorem BernsteinReplayEdits.create_input
    {scan : FrameScanState} {key maxBirth : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch}
    (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final) (kept : .remove key ∉ rest)
    (valid : ∀ b ∈ final, ValidGraph b.start.parent.length b.start.live ∧
      UnweightedInput b.start.live ∧ b.start.live.length ≤ maxBirth) :
    ValidGraph parents.length edges ∧ UnweightedInput edges ∧ edges.length ≤ maxBirth := by
  obtain ⟨b,member,start⟩ := ready.create_survives kept
  simpa only [start,newPiece] using valid b member

private theorem BernsteinReplayEdits.create_valid
    {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {pieces final : List PieceBatch} {C φ : ℝ} {n m : ℕ} {G : Graph}
    (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (kept : .remove key ∉ rest) (related : List.Forall₂ SamplerMatchesPiece pieces final)
    (valid : ValidDecomposition C φ n m G (pieces.map PieceBatch.checkpoint)) :
    ValidGraph parents.length edges ∧ UnweightedInput edges := by
  obtain ⟨b,member,start⟩ := ready.create_survives kept
  obtain ⟨p,prior,matching⟩ := sampler_has_original related member
  have retained (b : PieceBatch) : b.checkpoint.parent = b.start.parent ∧ b.checkpoint.birth = b.start.birth := by
    rcases b with ⟨start,ids⟩
    induction ids with
    | nil => exact ⟨rfl,rfl⟩
    | cons id rest ih => exact ih
  obtain ⟨labels,birth⟩ := retained b
  rw [start] at labels birth
  have lower := matching.birth
  have sameParent := matching.parent
  simp only [labels,birth,newPiece] at lower sameParent
  have original := valid.2.2.2.2 _ (List.mem_map_of_mem prior)
  have originalGraph := original.2.2.1
  rw [← sameParent] at originalGraph
  exact ⟨⟨(lower.map Edge.id).nodup originalGraph.1,
    fun e member => originalGraph.2 e (lower.subset member)⟩,
    fun e member => original.2.2.2.2.1 e (lower.subset member)⟩

private theorem schedulerBirth_edges_within_report
    {entry childPC bits floor key : ℕ} {parents : List ℕ} {rows edges : Graph} {rest : List PieceEdit}
    {s : InteractionState}
    (cursor : SchedulerFrameCursor entry childPC bits 1 floor rows (.create key parents edges::rest) s) :
    edges.length ≤ rows.length := by
  obtain ⟨fuel,decoded⟩ := cursor.decodes
  have used := replayInvariant_pieceEditRecords_sum_of_decode decoded
  rw [List.length_drop] at used
  simp only [frameRecordCount,List.map_cons,List.sum_cons,pieceEditRecords] at used ⊢
  omega

private theorem BernsteinReplayEdits.next_batch
    {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit} {final : List PieceBatch}
    (ready : BernsteinReplayEdits scan (edit::rest) final)
    (liveEdit : match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) :
    (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit := by
  have ranks := congrArg FrameScanState.ranks ready.identity
  cases edit with
  | remove key => exact liveEdit.elim
  | create key parents edges =>
    have mark : scan.ranks key = 0 := by rw [ranks,replayInvariant_lastRemovalRank_eq_zero]; simpa using liveEdit
    simp [advanceFrameReplay,mark]
  | eraseEdge key id =>
    have mark : scan.ranks key = 0 := by rw [ranks,replayInvariant_lastRemovalRank_eq_zero]; simpa using liveEdit
    simp [advanceFrameReplay,mark]

private theorem BernsteinReplayEdits.skip_batches {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit}
    (ranks : scan.ranks = fun key => lastRemovalRank key (edit::rest))
    (skip : match edit with | .remove _ => True | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest) :
    (advanceFrameReplay scan edit).batches = scan.batches := by
  cases edit with
  | remove key => rfl
  | create key parents edges =>
    have marked : lastRemovalRank key (.create key parents edges::rest) ≠ 0 := by
      intro zero
      exact ((replayInvariant_lastRemovalRank_eq_zero _ _).mp zero) (List.mem_cons_of_mem _ skip)
    simp [advanceFrameReplay,ranks,marked]
  | eraseEdge key id =>
    have marked : lastRemovalRank key (.eraseEdge key id::rest) ≠ 0 := by
      intro zero
      exact ((replayInvariant_lastRemovalRank_eq_zero _ _).mp zero) (List.mem_cons_of_mem _ skip)
    simp [advanceFrameReplay,ranks,marked]

private theorem apply_initial_births (edits : List PieceEdit) (batches : List PieceBatch)
    (births : ∀ e ∈ edits, e.isBirth)
    (unique : ((edits.foldl advancePieceBatches batches).map fun b => b.start.key).Nodup) :
    applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint) := by
  induction edits generalizing batches with
  | nil => rfl
  | cons edit rest ih =>
    have first := births edit (by simp)
    cases edit with
    | remove key => exact first.elim
    | eraseEdge key id => exact first.elim
    | create key parents edges =>
      let next := advancePieceBatches batches (.create key parents edges)
      have more (e : PieceEdit) (he : e ∈ rest) := births e (List.mem_cons_of_mem _ he)
      have keys : (next.map fun b => b.start.key).Nodup :=
        ((birth_batches_sublist rest next more).map _).nodup unique
      have fresh : key ∉ batches.map (fun b => b.start.key) := by
        exact (List.nodup_cons.mp keys).1
      have empty : (batches.map PieceBatch.checkpoint).any (fun p => p.key == key) = false := by
        cases h : (batches.map PieceBatch.checkpoint).any (fun p => p.key == key) with
        | false => rfl
        | true =>
          obtain ⟨p,member,equal⟩ := List.any_eq_true.mp h
          obtain ⟨b,hb,rfl⟩ := List.mem_map.mp member
          exact (fresh (List.mem_map.mpr
            ⟨b,hb,(replayInvariant_checkpoint_key b).symm.trans (beq_iff_eq.mp equal)⟩)).elim
      have fires : applyPieceEdit (batches.map PieceBatch.checkpoint) (.create key parents edges) =
          some (next.map PieceBatch.checkpoint) := by
        simp [applyPieceEdit,empty,next,advancePieceBatches,initialPieceBatch,PieceBatch.checkpoint,newPiece]
      simp only [applyPieceEdits,fires,Option.bind_some,List.foldl_cons]
      exact ih next more unique

private theorem SchedulerPrivateArrays.restrict {lower upper «protected» selected allocation : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper selected s t allocation) (range : «protected» ≤ upper) :
    SchedulerPrivateArrays lower «protected» selected s t allocation :=
  ⟨frame.metadata,frame.logStride,frame.initializeTag,frame.base,fun i above below inBank outside =>
    frame.unchanged i above (below.trans_le range) inBank outside,frame.calibration⟩

private theorem BernsteinReplayMemory.advance {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s)
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56)
    (allocation : s.nr 59 ≤ t.nr 59 ∧ t.nr 59 ≤ limit)
    (rootNat : contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView s.nm (s.nr 56) (s.nr 2) 1)
    (rootReal : contextBankView t.rm (s.nr 56) (s.nr 2) 1 = contextBankView s.rm (s.nr 56) (s.nr 2) 1)
    (shadow : let ctx := 2^s.nr 2-1
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (future : ∀ ctx < limit, t.nr 59 ≤ ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i) :
    BernsteinReplayMemory initial limit origin t := by
  refine ⟨width.trans mem.width,offset.trans mem.offset,by rw [width]; exact mem.limitFits,
    ⟨mem.allocation.1.trans allocation.1,allocation.2⟩,?_,?_⟩
  · cases initial
    · have prior := mem.root
      simp only [Bool.false_eq_true,if_false] at prior ⊢
      rw [mem.width,mem.offset] at rootNat rootReal
      exact ⟨rootNat.trans prior.1,rootReal.trans prior.2⟩
    · exact mem.root.preserve width offset rootNat rootReal shadow
  · intro ctx fit unused i
    have before := mem.fresh ctx fit (allocation.1.trans unused) i
    have after := future ctx fit unused i
    simpa only [width,offset] using And.intro (after.1.trans before.1) (after.2.trans before.2)

private theorem BernsteinReplayMemory.administrative {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerAdministrativeFrame s t) :
    BernsteinReplayMemory initial limit origin t := by
  have large : 2 ≤ 2^s.nr 2-1 := mem.allocation.1.trans (mem.allocation.2.trans mem.limitFits)
  apply mem.advance frame.width frame.offset (by rw [frame.allocation]; exact ⟨le_rfl,mem.allocation.2⟩)
  · exact funext fun i => (frame.banks 1 (by omega) (by decide) i).1
  · exact funext fun i => (frame.banks 1 (by omega) (by decide) i).2
  · exact funext fun i => (frame.banks _ (by omega) (by omega) i).1
  · intro ctx room fresh i
    have high := mem.limitFits
    rw [frame.allocation] at fresh
    exact frame.banks ctx (by omega) (by have := mem.allocation.1; omega) i

private theorem BernsteinReplayMemory.private_activation {initial : Bool} {limit selected : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerPrivateTransition s t selected)
    (active : 2 ≤ selected) (allocated : selected < t.nr 59)
    (allocation : s.nr 59 ≤ t.nr 59 ∧ t.nr 59 ≤ limit) :
    BernsteinReplayMemory initial limit origin t := by
  have high := mem.limitFits
  have large : 2 ≤ 2^s.nr 2-1 := mem.allocation.1.trans (mem.allocation.2.trans high)
  apply mem.advance frame.width frame.offset allocation
  · exact funext fun i => (frame.others 1 (by omega) (by decide) (by omega) i).1
  · exact funext fun i => (frame.others 1 (by omega) (by decide) (by omega) i).2
  · exact funext fun i => (frame.others _ (by omega) (by omega) (by omega) i).1
  · intro ctx fit fresh i
    exact frame.others ctx (by omega) (by omega) (by omega) i

private theorem BernsteinReplayMemory.after_restoration {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerRootRestoreFrame s t) :
    BernsteinReplayMemory false limit t t := by
  refine ⟨rfl,rfl,by rw [frame.width]; exact mem.limitFits,by rw [frame.allocation]; exact mem.allocation,
    ⟨rfl,rfl⟩,?_⟩
  intro ctx room vacant i
  rw [frame.allocation] at vacant
  rw [frame.width,frame.floor]
  have minimum := mem.allocation.1.trans vacant
  have capacity := mem.limitFits
  obtain ⟨nat,real⟩ := frame.banks ctx (by omega) (by omega) i
  obtain ⟨nzero,rzero⟩ := mem.fresh ctx room vacant i
  exact ⟨nat.trans nzero,real.trans rzero⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_replay_invariant_specifications :
  (∀ {scan : FrameScanState} {edit : PieceEdit}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (edit::rest) final),
    ∃ advanced : BernsteinReplayEdits (advanceFrameReplay scan edit) rest final,
      advanced.logical = advancePieceBatches ready.logical edit) ∧
  (∀ {scan : FrameScanState} {key id : ℕ} {rest : List PieceEdit}
    {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (kept : .remove key ∉ rest),
    ∃ b ∈ scan.batches, b.start.key = key ∧ ∃ e ∈ b.checkpoint.live, e.id = id) ∧
  (∀ {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final),
    ∀ b ∈ scan.batches, b.start.key ≠ key) ∧
  (∀ {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch} (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (kept : .remove key ∉ rest),
    ∃ b ∈ final, b.start = newPiece key parents edges) ∧
  (∀ {scan : FrameScanState} {key maxBirth : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {final : List PieceBatch}
    (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final) (kept : .remove key ∉ rest)
    (valid : ∀ b ∈ final, ValidGraph b.start.parent.length b.start.live ∧
      UnweightedInput b.start.live ∧ b.start.live.length ≤ maxBirth),
    ValidGraph parents.length edges ∧ UnweightedInput edges ∧ edges.length ≤ maxBirth) ∧
  (∀ {scan : FrameScanState} {key : ℕ} {parents : List ℕ} {edges : Graph}
    {rest : List PieceEdit} {pieces final : List PieceBatch} {C φ : ℝ} {n m : ℕ} {G : Graph}
    (ready : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (kept : .remove key ∉ rest) (related : List.Forall₂ SamplerMatchesPiece pieces final)
    (valid : ValidDecomposition C φ n m G (pieces.map PieceBatch.checkpoint)),
    ValidGraph parents.length edges ∧ UnweightedInput edges) ∧
  (∀ {entry childPC bits floor key : ℕ} {parents : List ℕ} {rows edges : Graph} {rest : List PieceEdit}
    {s : InteractionState}
    (cursor : SchedulerFrameCursor entry childPC bits 1 floor rows (.create key parents edges::rest) s),
    edges.length ≤ rows.length) ∧
  (∀ {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit} {final : List PieceBatch}
    (ready : BernsteinReplayEdits scan (edit::rest) final)
    (liveEdit : match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest),
    (advanceFrameReplay scan edit).batches = advancePieceBatches scan.batches edit) ∧
  (∀ {scan : FrameScanState} {edit : PieceEdit} {rest : List PieceEdit}
    (ranks : scan.ranks = fun key => lastRemovalRank key (edit::rest))
    (skip : match edit with | .remove _ => True | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest),
    (advanceFrameReplay scan edit).batches = scan.batches) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch)
    (births : ∀ e ∈ edits, e.isBirth)
    (unique : ((edits.foldl advancePieceBatches batches).map fun b => b.start.key).Nodup),
    applyPieceEdits (batches.map PieceBatch.checkpoint) edits =
      some ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint)) ∧
  (∀ {lower upper «protected» selected allocation : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateArrays lower upper selected s t allocation) (range : «protected» ≤ upper),
    SchedulerPrivateArrays lower «protected» selected s t allocation) ∧
  (∀ {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s)
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56)
    (allocation : s.nr 59 ≤ t.nr 59 ∧ t.nr 59 ≤ limit)
    (rootNat : contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView s.nm (s.nr 56) (s.nr 2) 1)
    (rootReal : contextBankView t.rm (s.nr 56) (s.nr 2) 1 = contextBankView s.rm (s.nr 56) (s.nr 2) 1)
    (shadow : let ctx := 2^s.nr 2-1
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (future : ∀ ctx < limit, t.nr 59 ≤ ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i),
    BernsteinReplayMemory initial limit origin t) ∧
  (∀ {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerAdministrativeFrame s t),
    BernsteinReplayMemory initial limit origin t) ∧
  (∀ {initial : Bool} {limit selected : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerPrivateTransition s t selected)
    (active : 2 ≤ selected) (allocated : selected < t.nr 59)
    (allocation : s.nr 59 ≤ t.nr 59 ∧ t.nr 59 ≤ limit),
    BernsteinReplayMemory initial limit origin t) ∧
  (∀ {initial : Bool} {limit : ℕ} {origin s t : ArithmeticState}
    (mem : BernsteinReplayMemory initial limit origin s) (frame : SchedulerRootRestoreFrame s t),
    BernsteinReplayMemory false limit t t) :=
  ⟨@BernsteinReplayEdits.advance_witness,
    @BernsteinReplayEdits.erase_present,
    @BernsteinReplayEdits.create_fresh,
    @BernsteinReplayEdits.create_survives,
    @BernsteinReplayEdits.create_input,
    @BernsteinReplayEdits.create_valid,
    @schedulerBirth_edges_within_report,
    @BernsteinReplayEdits.next_batch,
    @BernsteinReplayEdits.skip_batches,
    @apply_initial_births,
    @SchedulerPrivateArrays.restrict,
    @BernsteinReplayMemory.advance,
    @BernsteinReplayMemory.administrative,
    @BernsteinReplayMemory.private_activation,
    @BernsteinReplayMemory.after_restoration⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1

private theorem BernsteinCheckpointTime.extend : (∀ {P : OnlineProgram} {slots n m T atTime ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {s next : BernsteinRoutedState slots}
    (prior : BernsteinCheckpointTime P slots n m T ε G S full atTime s)
    (steps : (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s = next),
    BernsteinCheckpointTime P slots n m T ε G S full (ticks+atTime) next) :=
  scheduler_quiet_control_specifications.2.2.2.2.2.2.1

private theorem BernsteinQuiet.no_draw : (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden),
    ∀ i < ticks, ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 ∉ schedulerDrawStates P) :=
  scheduler_quiet_control_specifications.2.2.2.1

private theorem schedulerMonitor_routed_state : (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    let q := monitor^[ticks] ((s,yields),seen)
    routed^[ticks] (s,unreadActivationTapes tapes seen) = (q.1.1,unreadActivationTapes tapes q.2)) :=
  scheduler_delivery_monitor_specifications.{0}.2.2.1

private theorem schedulerMonitor_quiet_phase : (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) full
    (∀ i < ticks, let q := (routed^[i] (s,unreadActivationTapes full seen)).1
      q.machine.pc ≠ decomposition ∧ q.machine.pc ≠ piece) →
    (monitor^[ticks] ((s,yields),seen)).1.2 = yields) :=
  scheduler_delivery_monitor_specifications.{0}.2.2.2.2.2.1

private theorem bernsteinMonitor_reached
    {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread)) :
    let monitored := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    monitored.1.1 = s ∧ unreadActivationTapes full monitored.2 = unread := by
  have view := schedulerMonitor_routed_state slots decomposition piece P n m T ε G S full
    ({G := G} : InteractionState) (fun _ => 0) (fun _ => 0) time
  have initial : unreadActivationTapes full (fun _ => 0) = full := by
    funext slot i
    exact congrArg (full slot) (Nat.zero_add i)
  rw [initial] at view
  have fixed : (s,unread) =
      let monitored := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
      (monitored.1.1,unreadActivationTapes full monitored.2) := by
    rw [← reached]
    simpa [bernsteinMonitorAt,bernsteinRoutedStep,unreadActivationTapes] using view
  exact ⟨(congrArg Prod.fst fixed).symm,(congrArg Prod.snd fixed).symm⟩

private theorem BernsteinQuiet.monitor_ordinal
    {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    (rootProtected : decomposition ∈ forbidden) (childProtected : piece ∈ forbidden) :
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).1.2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 := by
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
    (monitorScheduler slots decomposition piece advance) full
  let initial := ((({G := G} : InteractionState),fun _ : Fin (slots+1) => 0),fun _ : Fin (slots+1) => 0)
  let start := monitor^[time] initial
  obtain ⟨state,tape⟩ := bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) position.reached
  change start.1.1 = s at state
  change unreadActivationTapes full start.2 = unread at tape
  have view : start = ((s,start.1.2),start.2) := Prod.ext (Prod.ext state rfl) rfl
  have same := schedulerMonitor_quiet_phase slots decomposition piece P n m T ε G S full s start.1.2 start.2 ticks
    (by
      intro i before
      change let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i]
        (s,unreadActivationTapes full start.2)).1
        q.machine.pc ≠ decomposition ∧ q.machine.pc ≠ piece
      rw [tape]
      exact ⟨fun h => quiet.avoid i before (h.symm ▸ rootProtected),
        fun h => quiet.avoid i before (h.symm ▸ childProtected)⟩)
  change (monitor^[ticks+time] initial).1.2 = start.1.2
  rw [Function.iterate_add_apply]
  change (monitor^[ticks] start).1.2 = start.1.2
  conv_lhs => rw [view]
  exact same

private theorem BernsteinQuiet.monitor_draw_counts
    {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden) :
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
    (monitorScheduler slots decomposition piece advance) full
  let initial := ((({G := G} : InteractionState),fun _ : Fin (slots+1) => 0),fun _ : Fin (slots+1) => 0)
  have exactPrefix (i : ℕ) (bound : i ≤ ticks) :
      (monitor^[i+time] initial).2 = (monitor^[time] initial).2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have through := position.extend (ticks := i) (next := step^[i] (s,unread)) rfl
      have observed := (bernsteinMonitor_reached (decomposition := decomposition)
        (piece := piece) through.reached).1
      change (monitor^[i+time] initial).1.1 = (step^[i] (s,unread)).1 at observed
      let current := monitor^[i+time] initial
      have noDraw : current.1 ∉ Prod.fst ⁻¹' schedulerDrawStates P := by
        change (monitor^[i+time] initial).1.1 ∉ schedulerDrawStates P
        rw [observed]
        exact quiet.no_draw i (by omega)
      rw [show i+1+time = i+time+1 by omega,Function.iterate_succ_apply']
      change (monitor current).2 = _
      simpa only [monitor,routedReadStep,if_neg noDraw,Prod.snd] using ih (by omega)
  exact exactPrefix ticks le_rfl

private theorem BernsteinSlotObservation.administrative
    {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {history : History}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]) :
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history (ticks+time) := by
  have ordinals := quiet.monitor_ordinal (decomposition := decomposition) (piece := piece)
    position (by simp) (by simp)
  have draws := quiet.monitor_draw_counts (decomposition := decomposition) (piece := piece) position
  refine ⟨(congrFun ordinals slot).trans observed.ordinal,(congrFun draws slot).trans observed.draws,
    observed.transcript,?_⟩
  intro i before arrived
  by_cases earlier : i < time
  · exact observed.available i earlier arrived
  · let j := i-time
    have index : i = j+time := by dsimp [j]; omega
    have within : j < ticks := by dsimp [j]; omega
    let step := bernsteinRoutedStep slots P n m T ε G S
    have actual := position.extend (ticks := j) (next := step^[j] (s,unread)) rfl
    have physical := (bernsteinMonitor_reached (decomposition := decomposition)
      (piece := piece) actual.reached).1
    rw [index,physical] at arrived
    have atResume : (step^[j] (s,unread)).1.machine.pc = resume := arrived.2.2.1
    exact (quiet.avoid j within (by
      change (step^[j] (s,unread)).1.machine.pc ∈ [decomposition,piece,resume]
      simp [atResume])).elim

private theorem bernsteinMonitor_slot_inactive
    {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} (slot : Fin (slots+1))
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (inactive : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P) →
        schedulerActiveSlot slots q ≠ slot) :
    let before := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    let after := bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)
    after.1.2 slot = before.1.2 slot ∧ after.2 slot = before.2 slot := by
  classical
  let step := bernsteinRoutedStep slots P n m T ε G S
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
    (monitorScheduler slots decomposition piece advance) full
  let initial := ((({G := G} : InteractionState),fun _ : Fin (slots+1) => 0),fun _ : Fin (slots+1) => 0)
  have preserve (i : ℕ) (fits : i ≤ ticks) :
      (monitor^[i+time] initial).1.2 slot = (monitor^[time] initial).1.2 slot ∧
      (monitor^[i+time] initial).2 slot = (monitor^[time] initial).2 slot := by
    induction i with
    | zero => simp only [Nat.zero_add, and_self]
    | succ i ih =>
      have earlier := ih (by omega)
      have physical := position.extend (ticks := i) (next := step^[i] (s,unread)) rfl
      have state := (bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) physical.reached).1
      change (monitor^[i+time] initial).1.1 = _ at state
      have otherPause (event : (monitor^[i+time] initial).1.1 ∈ schedulerPauseEvent decomposition piece) :
          schedulerActiveSlot slots (monitor^[i+time] initial).1.1 ≠ slot := by
        rw [state] at event ⊢
        exact inactive i (by omega) (Or.inl event)
      have otherDraw (event : (monitor^[i+time] initial).1.1 ∈ schedulerDrawStates P) :
          schedulerActiveSlot slots (monitor^[i+time] initial).1.1 ≠ slot := by
        rw [state] at event ⊢
        exact inactive i (by omega) (Or.inr event)
      let current := monitor^[i+time] initial
      rw [show i.succ+time = (i+time).succ by omega,Function.iterate_succ_apply']
      change (monitor current).1.2 slot = _ ∧ (monitor current).2 slot = _
      change current.1.2 slot = _ ∧ current.2 slot = _ at earlier
      by_cases draw : current.1.1 ∈ schedulerDrawStates P
      · have separate := otherDraw draw
        change schedulerActiveSlot slots current.1.1 ≠ slot at separate
        by_cases pause : current.1.1 ∈ schedulerPauseEvent decomposition piece
        · have ownPause : schedulerActiveSlot slots current.1.1 ≠ slot := otherPause pause
          simpa [monitor,routedReadStep,routedTapeStep,monitorScheduler,draw,pause,
            Function.update_apply,Ne.symm separate,Ne.symm ownPause] using earlier
        · simpa [monitor,routedReadStep,routedTapeStep,monitorScheduler,draw,pause,
            Function.update_apply,Ne.symm separate] using earlier
      · by_cases pause : current.1.1 ∈ schedulerPauseEvent decomposition piece
        · have ownPause : schedulerActiveSlot slots current.1.1 ≠ slot := otherPause pause
          simpa [monitor,routedReadStep,monitorScheduler,draw,pause,
            Function.update_apply,Ne.symm ownPause] using earlier
        · simpa [monitor,routedReadStep,monitorScheduler,draw,pause] using earlier
  exact preserve ticks le_rfl

private theorem BernsteinSlotObservation.advance_other
    {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)} {history : History}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (inactive : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P) →
        schedulerActiveSlot slots q ≠ slot)
    (noDelivery : ∀ i < ticks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉ schedulerLiveEntry slots resume slot) :
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history (ticks+time) := by
  have unchanged := bernsteinMonitor_slot_inactive slot position inactive
  dsimp only at unchanged
  refine ⟨unchanged.1.trans observed.ordinal,unchanged.2.trans observed.draws,observed.transcript,?_⟩
  intro i earlier delivered
  by_cases old : i < time
  · exact observed.available i old delivered
  · let j := i-time
    have index : i = j+time := by dsimp [j]; omega
    have within : j < ticks := by dsimp [j]; omega
    let step := bernsteinRoutedStep slots P n m T ε G S
    have physical := position.extend (ticks := j) (next := step^[j] (s,unread)) rfl
    rw [index,(bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) physical.reached).1] at delivered
    exact (noDelivery j within delivered).elim

private theorem BernsteinSlotObservation.at_start
    (P : OnlineProgram) (slots decomposition piece resume n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)) :
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot ([],[],[]) 0 := by
  constructor
  · simp [bernsteinMonitorAt,childYieldCount,countRecordedYields]
  · simp [bernsteinMonitorAt]
  · simp
  · simp

private theorem bernsteinMonitor_callback_step
    {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (callback : s.machine.pc = decomposition ∨ s.machine.pc = piece)
    (selected : s.machine.nr 1 = slot.val) :
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (time+1)).1.2 slot =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot+1 := by
  classical
  have physical := (bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) position.reached).1
  let current := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
  have pause : current.1.1 ∈ schedulerPauseEvent decomposition piece := by
    change _ = decomposition ∨ _ = piece
    simpa only [current,physical] using callback
  have active : schedulerActiveSlot slots current.1.1 = slot := by
    apply Fin.ext
    simp [current,physical,schedulerActiveSlot,selected,slot.isLt]
  unfold bernsteinMonitorAt
  rw [Function.iterate_succ_apply']
  change (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
    (monitorScheduler slots decomposition piece (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q))
    full current).1.2 slot = current.1.2 slot+1
  by_cases draw : current.1.1 ∈ schedulerDrawStates P <;>
    simp [routedReadStep,routedTapeStep,monitorScheduler,pause,active,draw]

private theorem bernsteinMonitor_no_callbacks
    {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (window : ∀ i < ticks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉
        schedulerPauseEvent decomposition piece) :
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).1.2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 := by
  classical
  let step := bernsteinRoutedStep slots P n m T ε G S
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
    (monitorScheduler slots decomposition piece advance) full
  let initial := ((({G := G} : InteractionState),fun _ : Fin (slots+1) => 0),fun _ : Fin (slots+1) => 0)
  have still (i : ℕ) (within : i ≤ ticks) :
      (monitor^[i+time] initial).1.2 = (monitor^[time] initial).1.2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have reached := position.extend (ticks := i) (next := step^[i] (s,unread)) rfl
      have agrees := (bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) reached.reached).1
      change (monitor^[i+time] initial).1.1 = _ at agrees
      have away : (monitor^[i+time] initial).1.1 ∉ schedulerPauseEvent decomposition piece := by
        rw [agrees]
        exact window i (by omega)
      rw [show i.succ+time = (i+time).succ by omega,Function.iterate_succ_apply']
      let current := monitor^[i+time] initial
      change (monitor current).1.2 = _
      have earlier : current.1.2 = (monitor^[time] initial).1.2 := ih (by omega)
      change current.1.1 ∉ schedulerPauseEvent decomposition piece at away
      by_cases draw : current.1.1 ∈ schedulerDrawStates P <;>
        simpa [monitor,routedReadStep,routedTapeStep,monitorScheduler,draw,away] using earlier
  exact still ticks le_rfl

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_slot_observation_specifications :
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread)),
    let monitored := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    monitored.1.1 = s ∧ unreadActivationTapes full monitored.2 = unread) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    (rootProtected : decomposition ∈ forbidden) (childProtected : piece ∈ forbidden),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).1.2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {history : History}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} (slot : Fin (slots+1))
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (inactive : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P) →
        schedulerActiveSlot slots q ≠ slot),
    let before := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    let after := bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)
    after.1.2 slot = before.1.2 slot ∧ after.2 slot = before.2 slot) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)} {history : History}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (inactive : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P) →
        schedulerActiveSlot slots q ≠ slot)
    (noDelivery : ∀ i < ticks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉ schedulerLiveEntry slots resume slot),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history (ticks+time)) ∧
  (∀ (P : OnlineProgram) (slots decomposition piece resume n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape) (slot : Fin (slots+1)),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot ([],[],[]) 0) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (callback : s.machine.pc = decomposition ∨ s.machine.pc = piece)
    (selected : s.machine.nr 1 = slot.val),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (time+1)).1.2 slot =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot+1) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (window : ∀ i < ticks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉
        schedulerPauseEvent decomposition piece),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).1.2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2) :=
  ⟨@bernsteinMonitor_reached,
    @BernsteinQuiet.monitor_ordinal,
    @BernsteinQuiet.monitor_draw_counts,
    @BernsteinSlotObservation.administrative,
    @bernsteinMonitor_slot_inactive,
    @BernsteinSlotObservation.advance_other,
    @BernsteinSlotObservation.at_start,
    @bernsteinMonitor_callback_step,
    @bernsteinMonitor_no_callbacks⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem BernsteinLiveSampler.current_snapshot : (∀ {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused),
    let P := RAMImplementation.sampledRefreshProgram strength
    let n := batch.start.parent.length
    let m := batch.start.live.length
    ∃ snapshot, snapshot.work = paused.work ∧
      (interaction P n m 0 m η batch.start.live true actual.strategy actual.tape (actual.saved.tick+1)).outputs[
        paused.outputs.length-1]? = some snapshot) :=
  scheduler_sampler_lifetime_specifications.2.1

private theorem BernsteinSamplerWork.bounds : (∀ {strength maxBirth callbackRate : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    {actual : BernsteinLiveSampler strength maxBirth B η batch paused}
    (work : BernsteinSamplerWork actual callbackRate),
    (work.birth.work : ℝ) ≤ initBudget B batch.start.parent.length batch.start.live.length η ∧
      (work.updates.virtual : ℝ) ≤ updateBudget B batch.start.live.length work.updates.deletions η) :=
  scheduler_sampler_lifetime_specifications.2.2.2.2.2.2.1

private theorem ChildDeletionCharge.toWorkAccount_bounds : (∀ {callbackRate virtualRate loadRate : ℕ}
    (account : ChildDeletionCharge callbackRate) (creationRecords startupWork : ℕ)
    (startup : startupWork ≤ loadRate*creationRecords)
    (samplerBudget : account.virtual ≤ virtualRate*(account.deletions+1)),
    let a := account.toWorkAccount creationRecords startupWork
    a.startupWork ≤ loadRate*a.creationRecords ∧ (a.deletions = 0 → a.deletionWork = 0) ∧
      a.deletionWork ≤ (callbackRate*(3*virtualRate+1))*(a.deletions+1)) :=
  scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem BernsteinDeletionReceipt.to_account
    {strength maxBirth callbackRate virtualRate loadRate ticks id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {old next : InteractionState}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks) (prior : BernsteinSamplerWork before callbackRate)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (records startup : ℕ) (startupBound : startup ≤ loadRate*records)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)) :
    ∃ charge : BernsteinSamplerWork after callbackRate,
      charge.updates.deletions = prior.updates.deletions+1 ∧ charge.updates.physical = prior.updates.physical+ticks ∧
      let account := charge.updates.toWorkAccount records startup
      account.startupWork ≤ loadRate*account.creationRecords ∧ (account.deletions = 0 → account.deletionWork = 0) ∧
        account.deletionWork ≤ callbackRate*(3*virtualRate+1)*(account.deletions+1) := by
  let delta := next.work-old.work
  have elapsed : next.work = old.work+delta := by
    have lower := receipt.native
    dsimp [delta]
    omega
  let charge := prior.erase sameStrategy sameTape delta ticks elapsed receipt.ordinal receipt.growth receipt.shrink
    (by simpa [delta,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using receipt.physical)
  have native := charge.bounds.2.trans (rate charge.updates.deletions)
  have nativeBound : charge.updates.virtual ≤ virtualRate*(charge.updates.deletions+1) := by exact_mod_cast native
  exact ⟨charge,rfl,rfl,charge.updates.toWorkAccount_bounds records startup startupBound nativeBound⟩

private theorem BernsteinLifetimeCost.erase
    {strength maxBirth callbackRate virtualRate birthRate ticks id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {old next : InteractionState} {entry : ChildWorkAccount}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (prior : BernsteinLifetimeCost before callbackRate entry)
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (startup : entry.startupWork ≤ birthRate*entry.creationRecords)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)) :
    entry.deletionWork+ticks ≤ callbackRate*(3*virtualRate+1)*(entry.deletions+2) ∧
    Nonempty (BernsteinLifetimeCost after callbackRate
      {entry with deletions := entry.deletions+1,deletionWork := entry.deletionWork+ticks}) := by
  obtain ⟨charge,count,elapsed,budget⟩ := receipt.to_account prior.total sameStrategy sameTape
    entry.creationRecords entry.startupWork startup rate
  have oldCount : prior.total.updates.deletions = entry.deletions := congrArg ChildWorkAccount.deletions prior.records
  have oldWork : prior.total.updates.physical = entry.deletionWork := congrArg ChildWorkAccount.deletionWork prior.records
  have newCost : charge.updates.toWorkAccount entry.creationRecords entry.startupWork =
      {entry with deletions := entry.deletions+1,deletionWork := entry.deletionWork+ticks} := by
    cases entry
    simp only [ChildDeletionCharge.toWorkAccount,ChildWorkAccount.mk.injEq,true_and]
    exact ⟨count.trans (by rw [oldCount]),elapsed.trans (by rw [oldWork])⟩
  rw [newCost] at budget
  exact ⟨by simpa only [Nat.add_assoc] using budget.2.2,⟨⟨charge,newCost⟩⟩⟩

private theorem bernsteinErase_accounted
    {strength maxBirth callbackRate virtualRate birthRate ticks id baseRecords baseWork records work slot nextSlot : ℕ}
    {B : ResourceBounds} {η : ℝ} {batch : PieceBatch} {old next : InteractionState}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (accounts : SchedulerFrameAccounts birthRate (callbackRate*(3*virtualRate+1)) baseRecords baseWork records work nextSlot)
    (child : 2 ≤ slot) (allocated : slot < nextSlot)
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (childRate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)) :
    let index := nextSlot-1-slot
    let entry := accounts.charge.accounts[index]'(accounts.allocated_index child allocated)
    BernsteinLifetimeCost before callbackRate entry →
    ∃ nextAccounts : SchedulerFrameAccounts birthRate (callbackRate*(3*virtualRate+1)) baseRecords baseWork
        (records+1) (work+ticks) nextSlot,
      Nonempty (BernsteinLifetimeCost after callbackRate
        {entry with deletions := entry.deletions+1,deletionWork := entry.deletionWork+ticks}) := by
  dsimp only
  intro cost
  let index := nextSlot-1-slot
  let entry := accounts.charge.accounts[index]'(accounts.allocated_index child allocated)
  have member : entry ∈ accounts.charge.accounts := List.getElem_mem _
  obtain ⟨allowed,account⟩ := cost.erase receipt sameStrategy sameTape (accounts.charge.samplers entry member).1 childRate
  exact ⟨accounts.erase_at child allocated allowed,account⟩

private theorem BernsteinLifetimeAccounts.transport
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    {accounts nextAccounts : List ChildWorkAccount}
    {strength maxBirth callbackRate : ℕ} {B : ResourceBounds} {η : ℝ}
    {Authorized : ℕ → Strategy → BucketTape → Prop}
    (prior : BernsteinLifetimeAccounts old accounts strength maxBirth callbackRate B η Authorized)
    (keep : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (entries : ∀ b ∈ after,
      nextAccounts[t.nr 59-1-next.slot b.start.key]? = accounts[s.nr 59-1-old.slot b.start.key]?) :
    BernsteinLifetimeAccounts next nextAccounts strength maxBirth callbackRate B η Authorized := by
  intro b hb actual accepted
  obtain ⟨previous,slot,paused⟩ := keep b hb
  rw [entries b hb]
  revert actual accepted
  rw [slot,paused]
  exact prior b previous

private theorem BernsteinLifetimeCost.at_birth
    {strength maxBirth callbackRate records startup : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (first : paused.outputs.length = 1) :
    Nonempty (BernsteinLifetimeCost actual callbackRate ⟨records,0,startup,0⟩) := by
  obtain ⟨frame,same,seen⟩ := actual.current_snapshot
  let total : BernsteinSamplerWork actual callbackRate :=
    ⟨frame,actual.saved.tick+1,by simpa only [first,Nat.sub_self] using seen,
      ChildDeletionCharge.empty _,by simpa [ChildDeletionCharge.empty] using same.symm,first⟩
  exact ⟨⟨total,rfl⟩⟩

private theorem SchedulerFrameAccounts.erase_at_entries
    {birthRate eraseRate baseRecords baseWork records work nextSlot ticks slot : ℕ}
    (prior : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot)
    (child : 2 ≤ slot) (allocated : slot < nextSlot)
    (budget : let index := nextSlot-1-slot
      let account := prior.charge.accounts[index]'(prior.allocated_index child allocated)
      account.deletionWork+ticks ≤ eraseRate*(account.deletions+2)) :
    let index := nextSlot-1-slot
    let all := prior.charge.accounts
    let account := all[index]'(prior.allocated_index child allocated)
    let after := (prior.erase_at child allocated budget).charge.accounts
    after[index]? = some {account with deletions := account.deletions+1, deletionWork := account.deletionWork+ticks} ∧
      ∀ i, i ≠ index → after[i]? = all[i]? := by
  let index := nextSlot-1-slot
  let all := prior.charge.accounts
  have room : index < all.length := prior.allocated_index child allocated
  let account := all[index]'room
  let fresh := {account with deletions := account.deletions+1, deletionWork := account.deletionWork+ticks}
  change (all.take index ++ fresh::all.drop (index+1))[index]? = some fresh ∧ _
  have len : (all.take index).length = index := by
    rw [List.length_take, Nat.min_eq_left room.le]
  have before : all = all.take index ++ all[index]'room :: all.drop (index+1) := by
    rw [← List.drop_eq_getElem_cons room,List.take_append_drop]
  refine ⟨?_,?_⟩
  · rw [List.getElem?_append_right len.le,len,Nat.sub_self]
    rfl
  · intro i different
    change (all.take index ++ fresh::all.drop (index+1))[i]? = all[i]?
    by_cases early : i < index
    · rw [List.getElem?_append_left (by rwa [len]),List.getElem?_take_of_lt early]
    · have late : index < i := by omega
      conv_rhs => rw [before]
      rw [List.getElem?_append_right (by rw [len]; omega),List.getElem?_append_right (by rw [len]; omega),len]
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i-index ≠ 0 by omega)
      rw [hj]
      rfl

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_lifetime_accounting_specifications :
  (∀ {strength maxBirth callbackRate virtualRate loadRate ticks id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {old next : InteractionState}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks) (prior : BernsteinSamplerWork before callbackRate)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (records startup : ℕ) (startupBound : startup ≤ loadRate*records)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)),
    ∃ charge : BernsteinSamplerWork after callbackRate,
      charge.updates.deletions = prior.updates.deletions+1 ∧ charge.updates.physical = prior.updates.physical+ticks ∧
      let account := charge.updates.toWorkAccount records startup
      account.startupWork ≤ loadRate*account.creationRecords ∧ (account.deletions = 0 → account.deletionWork = 0) ∧
        account.deletionWork ≤ callbackRate*(3*virtualRate+1)*(account.deletions+1)) ∧
  (∀ {strength maxBirth callbackRate virtualRate birthRate ticks id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {old next : InteractionState} {entry : ChildWorkAccount}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (prior : BernsteinLifetimeCost before callbackRate entry)
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (startup : entry.startupWork ≤ birthRate*entry.creationRecords)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)),
    entry.deletionWork+ticks ≤ callbackRate*(3*virtualRate+1)*(entry.deletions+2) ∧
    Nonempty (BernsteinLifetimeCost after callbackRate
      {entry with deletions := entry.deletions+1,deletionWork := entry.deletionWork+ticks})) ∧
  (∀ {strength maxBirth callbackRate virtualRate birthRate ticks id baseRecords baseWork records work slot nextSlot : ℕ}
    {B : ResourceBounds} {η : ℝ} {batch : PieceBatch} {old next : InteractionState}
    {before : BernsteinLiveSampler strength maxBirth B η batch old}
    {after : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (accounts : SchedulerFrameAccounts birthRate (callbackRate*(3*virtualRate+1)) baseRecords baseWork records work nextSlot)
    (child : 2 ≤ slot) (allocated : slot < nextSlot)
    (receipt : BernsteinDeletionReceipt old next callbackRate ticks)
    (sameStrategy : after.strategy = before.strategy) (sameTape : after.tape = before.tape)
    (childRate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)),
    let index := nextSlot-1-slot
    let entry := accounts.charge.accounts[index]'(accounts.allocated_index child allocated)
    BernsteinLifetimeCost before callbackRate entry →
    ∃ nextAccounts : SchedulerFrameAccounts birthRate (callbackRate*(3*virtualRate+1)) baseRecords baseWork
        (records+1) (work+ticks) nextSlot,
      Nonempty (BernsteinLifetimeCost after callbackRate
        {entry with deletions := entry.deletions+1,deletionWork := entry.deletionWork+ticks})) ∧
  (∀ {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    {accounts nextAccounts : List ChildWorkAccount}
    {strength maxBirth callbackRate : ℕ} {B : ResourceBounds} {η : ℝ}
    {Authorized : ℕ → Strategy → BucketTape → Prop}
    (prior : BernsteinLifetimeAccounts old accounts strength maxBirth callbackRate B η Authorized)
    (keep : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (entries : ∀ b ∈ after,
      nextAccounts[t.nr 59-1-next.slot b.start.key]? = accounts[s.nr 59-1-old.slot b.start.key]?),
    BernsteinLifetimeAccounts next nextAccounts strength maxBirth callbackRate B η Authorized) ∧
  (∀ {strength maxBirth callbackRate records startup : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (first : paused.outputs.length = 1),
    Nonempty (BernsteinLifetimeCost actual callbackRate ⟨records,0,startup,0⟩)) ∧
  (∀ {birthRate eraseRate baseRecords baseWork records work nextSlot ticks slot : ℕ}
    (prior : SchedulerFrameAccounts birthRate eraseRate baseRecords baseWork records work nextSlot)
    (child : 2 ≤ slot) (allocated : slot < nextSlot)
    (budget : let index := nextSlot-1-slot
      let account := prior.charge.accounts[index]'(prior.allocated_index child allocated)
      account.deletionWork+ticks ≤ eraseRate*(account.deletions+2)),
    let index := nextSlot-1-slot
    let all := prior.charge.accounts
    let account := all[index]'(prior.allocated_index child allocated)
    let after := (prior.erase_at child allocated budget).charge.accounts
    after[index]? = some {account with deletions := account.deletions+1, deletionWork := account.deletionWork+ticks} ∧
      ∀ i, i ≠ index → after[i]? = all[i]?) :=
  ⟨@BernsteinDeletionReceipt.to_account,
    @BernsteinLifetimeCost.erase,
    @bernsteinErase_accounted,
    @BernsteinLifetimeAccounts.transport,
    @BernsteinLifetimeCost.at_birth,
    @SchedulerFrameAccounts.erase_at_entries⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private theorem schedulerReturnTargets_complete : (∀ (front : ℕ) (decomp child : OnlineProgram)
    (slot : Bool) (pc : ℕ)
    (inside : pc ≤ (if slot then child else decomp).length),
    let start := if slot then front+schedulerBodyLength decomp else front
    let target := schedulerChildEntry start (if slot then child else decomp) pc
    ∃ pre post, schedulerReturnTargets front decomp child = pre ++ target :: post ∧
      ∀ j ∈ pre, j < target) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ChildInputArrays.preserve_cells : (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → t.nm i = s.nm i)
    (real : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.1

private theorem schedulerRootGate_memory {before middle after buffer : ArithmeticState}
    (floor : middle.nr 56 = before.nr 56)
    (rootAboveOutput : 3*before.nm 0 < metadataHead (atContext before 1))
    (rootNatural : 0 < buffer.nr 19) (rootReal : 0 < buffer.nr 20)
    (rootCells : ∀ i < before.nr 56,
      (i < metadataHead (atContext before 1) ∨ metadataHead (atContext before 1)+9 ≤ i) →
      (i < buffer.nr 19 ∨ buffer.nr 19+4 ≤ i) → i ≠ buffer.nr 20 →
      middle.nm i = before.nm i ∧ middle.rm i = before.rm i)
    (gateCells : ∀ i, 3*middle.nm 0 < i → i < middle.nr 56 →
      after.nm i = middle.nm i ∧ after.rm i = middle.rm i)
    (i : ℕ) (below : i < before.nr 56) (above : 3*before.nm 0 < i)
    (descriptor : i < metadataHead (atContext before 1) ∨ metadataHead (atContext before 1)+9 ≤ i)
    (natural : i < buffer.nr 19 ∨ buffer.nr 19+4 ≤ i)
    (real : i ≠ buffer.nr 20) :
    after.nm i = before.nm i ∧ after.rm i = before.rm i := by
  have count : middle.nm 0 = before.nm 0 :=
    (rootCells 0 (by omega) (Or.inl (by omega)) (Or.inl rootNatural) (by omega)).1
  have gate := gateCells i (by rwa [count]) (by rwa [floor])
  have root := rootCells i below descriptor natural real
  exact ⟨gate.1.trans root.1,gate.2.trans root.2⟩

private theorem BernsteinSamplerArena.outside_other_update
    {physicalFloor : ℕ} {rootBuffer : ArithmeticState} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (arena : BernsteinSamplerArena physicalFloor rootBuffer ledger)
    (a b : PieceBatch) (ha : a ∈ batches) (hb : b ∈ batches)
    (different : ledger.slot a.start.key ≠ ledger.slot b.start.key)
    {address : ℕ} (lo : arena.lower a.start.key ≤ address) (hi : address < arena.upper a.start.key) :
    address < (ledger.buffers b.start.key).nr 19 ∨ (ledger.buffers b.start.key).nr 19+2 ≤ address := by
  obtain ⟨updateStart,updateEnd⟩ := (arena.inside b hb).1 19 (by decide) (by decide)
  rcases lt_or_gt_of_ne different with earlier|later
  · have separated := arena.disjoint a ha b hb earlier
    exact Or.inl (by omega)
  · have separated := arena.disjoint b hb a ha later
    have room := arena.labelRoom b hb
    exact Or.inr ((show (ledger.buffers b.start.key).nr 19+2 ≤ arena.upper b.start.key by omega).trans
      (separated.trans lo))

private theorem BernsteinSamplerGeometry.empty
    {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {s : ArithmeticState} (ledger : SchedulerLiveLedger regs [] s) :
    BernsteinSamplerGeometry child entry bits floor limit maxBirth η ledger :=
  fun b member => (List.not_mem_nil member).elim

private theorem BernsteinSamplerGeometry.erase_inputs
    {P resumePre resumePost decomposer child : OnlineProgram}
    {entry childEntry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s}
    (geometry : BernsteinSamplerGeometry child childEntry bits floor limit maxBirth η ledger)
    (b : PieceBatch) (member : b ∈ batches)
    (childLocation : childEntry = entry+schedulerBodyLength decomposer)
    (layout : P = resumePre++(resumeDispatchCode resumePre.length
      (schedulerReturnTargets entry decomposer child)).map .core++resumePost)
    (width : s.nr 2 = bits) (descriptor : s.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits) :
    let data := ledger.buffers b.start.key
    let target := schedulerChildEntry childEntry child (ledger.paused b.start.key).machine.pc
    (∃ before after : List ℕ, P = resumePre++(resumeDispatchCode resumePre.length (before++target::after)).map .core++resumePost ∧
      (∀ addr ∈ before, addr < target) ∧ before.length ≤ (schedulerReturnTargets entry decomposer child).length) ∧
    (∃ old, ChildInputArrays data b.start.parent.length b.start.live.length η b.start.live old) ∧
    data.nr 54 = target ∧ data.nr 17+data.nr 21 ≤ data.nr 19 ∧
    ChildArray data.nm (data.nr 19+4) b.start.parent.length b.start.parent ∧
    data.nr 19+4+b.start.parent.length ≤ floor ∧ 3*(limit*maxBirth+1) < data.nr 19 ∧
    (∀ a ∈ batches, 3*(limit*maxBirth+1) < metadataHead (atContext s (ledger.slot a.start.key)) ∧
      metadataHead (atContext s (ledger.slot a.start.key))+9 ≤ data.nr 19) := by
  have input := geometry b member
  obtain ⟨before,after,order,targets⟩ := schedulerReturnTargets_complete entry decomposer child true
    (ledger.paused b.start.key).machine.pc input.nativeFits
  simp only [if_true] at order targets
  have fit : before.length ≤ (schedulerReturnTargets entry decomposer child).length := by
    rw [order]
    simp only [List.length_append,List.length_cons]
    omega
  refine ⟨⟨before,after,?_,?_,fit⟩,input.input,input.resumePC,input.inputsBeforeUpdate,input.labels,
    input.labelEnd,?_,?_⟩
  · rw [childLocation,← order]
    exact layout
  · simpa only [childLocation] using targets
  · have base := input.updateBase
    omega
  · intro a live
    have allocated := (ledger.allocated a live).2.trans_le ledger.nextFits
    rw [width] at allocated
    have base := input.updateBase
    simp only [metadataHead,atContext,Function.update_self,Function.update_of_ne (by decide : 57 ≠ 1),descriptor]
    omega

private theorem BernsteinSamplerInput.transport
    {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (buffer : next.buffers b.start.key = old.buffers b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key) (cursor : s.nr 58 ≤ t.nr 58) :
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b := by
  exact ⟨by rw [buffer]; exact stable.input,
    by rw [buffer,paused]; exact stable.resumePC,
    by rw [paused]; exact stable.nativeFits,
    by rw [buffer]; exact stable.inputsBeforeUpdate,
    by rw [buffer]; exact stable.labels,
    by rw [buffer]; exact stable.labelEnd,
    by rw [buffer]; exact stable.updateBase,
    by rw [buffer]; exact stable.labelAllocated.trans cursor⟩

private theorem BernsteinSamplerInput.transport_region
    {child : OnlineProgram} {entry bits floor limit maxBirth lower upper : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
        s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (ends : ∀ j, 17 ≤ j → j ≤ 20 →
      (old.buffers b.start.key).nr j+(old.buffers b.start.key).nr (j+4) ≤ upper)
    (labelsEnd : (old.buffers b.start.key).nr 19+4+b.start.parent.length ≤ upper)
    (arrays : ∀ i, lower ≤ i → i < upper → t.nm i = s.nm i ∧ t.rm i = s.rm i) :
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b := by
  let u := old.buffers b.start.key
  let v := next.buffers b.start.key
  have oldBank := old.bufferBanks b prior
  have newBank := next.bufferBanks b member
  have sameBase : metadataHead (atContext t (next.slot b.start.key)) =
      metadataHead (atContext s (old.slot b.start.key)) := by
    simp [metadataHead,atContext,slot,sameDescriptor]
  have words (i : Fin 9) :
      v.nr (childMetadataRegisters[i.val]'i.isLt) = u.nr (childMetadataRegisters[i.val]'i.isLt) := by
    have before := old.metadata b prior i
    have after := next.metadata b member i
    rw [sameBase] at after
    exact after.symm.trans ((descriptor i.val i.isLt).trans before)
  have inputRegisters (r : ℕ) (lo : 17 ≤ r) (hi : r ≤ 24) : v.nr r = u.nr r := by
    interval_cases r
    all_goals
      first
      | exact words 0 | exact words 1 | exact words 2 | exact words 3
      | exact words 4 | exact words 5 | exact words 6 | exact words 7
  have targetRegister : v.nr 54 = u.nr 54 := words 8
  have bufferFloor : v.nr 56 = u.nr 56 := newBank.2.2.trans (sameFloor.trans oldBank.2.2.symm)
  have unchanged (i : ℕ) (start : lower ≤ i) (inside : i < upper) :
      v.nm i = u.nm i ∧ v.rm i = u.rm i := by
    obtain ⟨nat,real⟩ := arrays i start inside
    exact ⟨(congrFun newBank.1 i).trans (nat.trans (congrFun oldBank.1 i).symm),
      (congrFun newBank.2.1 i).trans (real.trans (congrFun oldBank.2.1 i).symm)⟩
  have preservedLabels : ChildArray v.nm (v.nr 19+4) b.start.parent.length b.start.parent := by
    rw [inputRegisters 19 (by decide) (by decide)]
    refine ⟨stable.labels.length_eq,?_⟩
    intro i bound
    have inside : u.nr 19+4+i < upper := (Nat.add_lt_add_left bound (u.nr 19+4)).trans_le labelsEnd
    have startOfLabels : lower ≤ u.nr 19 := starts 19 (by decide) (by decide)
    have start : lower ≤ u.nr 19+4+i := by omega
    rw [(unchanged _ start inside).1]
    exact stable.labels.cells i bound
  refine ⟨?_,?_,?_,?_,preservedLabels,?_,?_,?_⟩
  · obtain ⟨message,input⟩ := stable.input
    exact ⟨message,input.preserve_cells (fun r bounds => inputRegisters r (by omega) (by omega))
      bufferFloor
      (fun r lo hi i start bound => (unchanged i ((starts r lo hi).trans start) (bound.trans_le (ends r lo hi))).1)
      (fun r lo hi i start bound => (unchanged i ((starts r lo hi).trans start) (bound.trans_le (ends r lo hi))).2)⟩
  · rw [show (next.buffers b.start.key).nr 54 = _ from targetRegister,paused]
    exact stable.resumePC
  · rw [paused]
    exact stable.nativeFits
  · change v.nr 17+v.nr 21 ≤ v.nr 19
    rw [inputRegisters 17 (by decide) (by decide),inputRegisters 21 (by decide) (by decide),
      inputRegisters 19 (by decide) (by decide)]
    exact stable.inputsBeforeUpdate
  · change v.nr 19+4+b.start.parent.length ≤ floor
    rw [inputRegisters 19 (by decide) (by decide)]
    exact stable.labelEnd
  · change _ ≤ v.nr 19
    rw [inputRegisters 19 (by decide) (by decide)]
    exact stable.updateBase
  · change v.nr 19+4+b.start.parent.length ≤ t.nr 58
    rw [inputRegisters 19 (by decide) (by decide)]
    exact stable.labelAllocated.trans cursor

private theorem BernsteinSamplerInput.transport_ranges
    {child : OnlineProgram} {entry bits floor limit maxBirth lower : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (arrays : ∀ i, lower ≤ i → i < s.nr 56 → t.nm i = s.nm i ∧ t.rm i = s.rm i) :
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b := by
  obtain ⟨_,input⟩ := stable.input
  exact stable.transport_region prior member slot paused sameFloor sameDescriptor cursor descriptor starts
    (fun j lo hi => (input.reserved j lo hi).trans_eq (old.bufferBanks b prior).2.2)
    (stable.labelEnd.trans_eq floorAt.symm) arrays

private theorem BernsteinSamplerInput.transport_memory
    {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (metadataRoom : metadataHead (atContext s (old.slot b.start.key))+9 ≤ s.nr 56)
    (arrays : ∀ i < s.nr 56, t.nm i = s.nm i ∧ t.rm i = s.rm i) :
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b :=
  stable.transport_ranges (lower := 0) prior member slot paused floorAt sameFloor sameDescriptor cursor
    (fun i hi => (arrays _ (by omega)).1) (fun _ _ _ => Nat.zero_le _) (fun i _ hi => arrays i hi)

private theorem SchedulerLiveLedger.retained_input_registers
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (a b : PieceBatch) (prior : a ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot a.start.key)
    (sameDescriptor : t.nr 57 = s.nr 57)
    (words : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot a.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot a.start.key))+i)) :
    ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers a.start.key).nr j := by
  have sameBase : metadataHead (atContext t (next.slot b.start.key)) =
      metadataHead (atContext s (old.slot a.start.key)) := by
    simp [metadataHead,atContext,slot,sameDescriptor]
  have each (i : Fin 9) :
      (next.buffers b.start.key).nr (childMetadataRegisters[i.val]'i.isLt) =
        (old.buffers a.start.key).nr (childMetadataRegisters[i.val]'i.isLt) := by
    have oldValue := old.metadata a prior i
    have newValue := next.metadata b member i
    rw [sameBase] at newValue
    exact newValue.symm.trans ((words i.val i.isLt).trans oldValue)
  intro j lo hi
  interval_cases j
  all_goals
    first | exact each 0 | exact each 1 | exact each 2 | exact each 3
          | exact each 4 | exact each 5 | exact each 6 | exact each 7

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_sampler_geometry_specifications :
  (∀ {before middle after buffer : ArithmeticState}
    (floor : middle.nr 56 = before.nr 56)
    (rootAboveOutput : 3*before.nm 0 < metadataHead (atContext before 1))
    (rootNatural : 0 < buffer.nr 19) (rootReal : 0 < buffer.nr 20)
    (rootCells : ∀ i < before.nr 56,
      (i < metadataHead (atContext before 1) ∨ metadataHead (atContext before 1)+9 ≤ i) →
      (i < buffer.nr 19 ∨ buffer.nr 19+4 ≤ i) → i ≠ buffer.nr 20 →
      middle.nm i = before.nm i ∧ middle.rm i = before.rm i)
    (gateCells : ∀ i, 3*middle.nm 0 < i → i < middle.nr 56 →
      after.nm i = middle.nm i ∧ after.rm i = middle.rm i)
    (i : ℕ) (below : i < before.nr 56) (above : 3*before.nm 0 < i)
    (descriptor : i < metadataHead (atContext before 1) ∨ metadataHead (atContext before 1)+9 ≤ i)
    (natural : i < buffer.nr 19 ∨ buffer.nr 19+4 ≤ i)
    (real : i ≠ buffer.nr 20),
    after.nm i = before.nm i ∧ after.rm i = before.rm i) ∧
  (∀ {physicalFloor : ℕ} {rootBuffer : ArithmeticState} {regs : List (Bool × ℕ)}
    {batches : List PieceBatch} {s : ArithmeticState} {ledger : SchedulerLiveLedger regs batches s}
    (arena : BernsteinSamplerArena physicalFloor rootBuffer ledger)
    (a b : PieceBatch) (ha : a ∈ batches) (hb : b ∈ batches)
    (different : ledger.slot a.start.key ≠ ledger.slot b.start.key)
    {address : ℕ} (lo : arena.lower a.start.key ≤ address) (hi : address < arena.upper a.start.key),
    address < (ledger.buffers b.start.key).nr 19 ∨ (ledger.buffers b.start.key).nr 19+2 ≤ address) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {s : ArithmeticState} (ledger : SchedulerLiveLedger regs [] s),
    BernsteinSamplerGeometry child entry bits floor limit maxBirth η ledger) ∧
  (∀ {P resumePre resumePost decomposer child : OnlineProgram}
    {entry childEntry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    {ledger : SchedulerLiveLedger regs batches s}
    (geometry : BernsteinSamplerGeometry child childEntry bits floor limit maxBirth η ledger)
    (b : PieceBatch) (member : b ∈ batches)
    (childLocation : childEntry = entry+schedulerBodyLength decomposer)
    (layout : P = resumePre++(resumeDispatchCode resumePre.length
      (schedulerReturnTargets entry decomposer child)).map .core++resumePost)
    (width : s.nr 2 = bits) (descriptor : s.nr 57 = 8*2^bits)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits),
    let data := ledger.buffers b.start.key
    let target := schedulerChildEntry childEntry child (ledger.paused b.start.key).machine.pc
    (∃ before after : List ℕ, P = resumePre++(resumeDispatchCode resumePre.length (before++target::after)).map .core++resumePost ∧
      (∀ addr ∈ before, addr < target) ∧ before.length ≤ (schedulerReturnTargets entry decomposer child).length) ∧
    (∃ old, ChildInputArrays data b.start.parent.length b.start.live.length η b.start.live old) ∧
    data.nr 54 = target ∧ data.nr 17+data.nr 21 ≤ data.nr 19 ∧
    ChildArray data.nm (data.nr 19+4) b.start.parent.length b.start.parent ∧
    data.nr 19+4+b.start.parent.length ≤ floor ∧ 3*(limit*maxBirth+1) < data.nr 19 ∧
    (∀ a ∈ batches, 3*(limit*maxBirth+1) < metadataHead (atContext s (ledger.slot a.start.key)) ∧
      metadataHead (atContext s (ledger.slot a.start.key))+9 ≤ data.nr 19)) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (buffer : next.buffers b.start.key = old.buffers b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key) (cursor : s.nr 58 ≤ t.nr 58),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth lower upper : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
        s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (ends : ∀ j, 17 ≤ j → j ≤ 20 →
      (old.buffers b.start.key).nr j+(old.buffers b.start.key).nr (j+4) ≤ upper)
    (labelsEnd : (old.buffers b.start.key).nr 19+4+b.start.parent.length ≤ upper)
    (arrays : ∀ i, lower ≤ i → i < upper → t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth lower : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (descriptor : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot b.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot b.start.key))+i))
    (starts : ∀ j, 17 ≤ j → j ≤ 20 → lower ≤ (old.buffers b.start.key).nr j)
    (arrays : ∀ i, lower ≤ i → i < s.nr 56 → t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {child : OnlineProgram} {entry bits floor limit maxBirth : ℕ} {η : ℝ}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t} {b : PieceBatch}
    (stable : BernsteinSamplerInput child entry bits floor limit maxBirth η old b)
    (prior : b ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot b.start.key)
    (paused : next.paused b.start.key = old.paused b.start.key)
    (floorAt : s.nr 56 = floor) (sameFloor : t.nr 56 = s.nr 56) (sameDescriptor : t.nr 57 = s.nr 57)
    (cursor : s.nr 58 ≤ t.nr 58)
    (metadataRoom : metadataHead (atContext s (old.slot b.start.key))+9 ≤ s.nr 56)
    (arrays : ∀ i < s.nr 56, t.nm i = s.nm i ∧ t.rm i = s.rm i),
    BernsteinSamplerInput child entry bits floor limit maxBirth η next b) ∧
  (∀ {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s t : ArithmeticState}
    {old : SchedulerLiveLedger regs before s} {next : SchedulerLiveLedger regs after t}
    (a b : PieceBatch) (prior : a ∈ before) (member : b ∈ after)
    (slot : next.slot b.start.key = old.slot a.start.key)
    (sameDescriptor : t.nr 57 = s.nr 57)
    (words : ∀ i < 9, t.nm (metadataHead (atContext s (old.slot a.start.key))+i) =
      s.nm (metadataHead (atContext s (old.slot a.start.key))+i)),
    ∀ j, 17 ≤ j → j ≤ 24 → (next.buffers b.start.key).nr j = (old.buffers a.start.key).nr j) :=
  ⟨@schedulerRootGate_memory,
    @BernsteinSamplerArena.outside_other_update,
    @BernsteinSamplerGeometry.empty,
    @BernsteinSamplerGeometry.erase_inputs,
    @BernsteinSamplerInput.transport,
    @BernsteinSamplerInput.transport_region,
    @BernsteinSamplerInput.transport_ranges,
    @BernsteinSamplerInput.transport_memory,
    @SchedulerLiveLedger.retained_input_registers⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private rememberRemaining replayRemoval replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable

private theorem schedulerCountedDispatch_empty_online : (∀ (pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false)
    (running : s.done = false) (empty : s.machine.nr 60 = 0),
    let code := rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
    let machine := {s.machine with pc := finish, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[4] s = {s with machine := machine,work := s.work+4}) :=
  scheduler_prepass_execution_specifications.2.1

private theorem schedulerInitialGate_online : (∀ (P pre post : OnlineProgram)
    (cutoff first later n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ [.core (.natConst 8 cutoff),.core (.natBranch 63 8 first later)] ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let q := {s.machine with
      pc := if s.machine.nr 63 ≤ cutoff then first else later
      nr := Function.update s.machine.nr 8 cutoff}
    (onlineStep P n m 0 T ε G false S ω)^[2] s = {s with machine := q,work := s.work+2}) :=
  scheduler_initial_restore_specifications.2.2

private theorem schedulerRouted_of_no_draw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1



private theorem SchedulerSavedInitialReport.restoreLedger : (∀ (P pre post : OnlineProgram) (publish slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (origin root : ArithmeticState)
    (regs : List (Bool × ℕ)) (batches : List PieceBatch)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (rootParked : StoredChild regs (atContext origin 1) root)
    (saved : SchedulerSavedInitialReport origin s.machine)
    (layout : P = pre++(schedulerInitialRestoreCode pre.length publish).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56),
    let count := origin.nm (initialReportCell (origin.nr 2) (origin.nr 56) 1 0)
    let ticks := 12*s.machine.nr 2+46+7*(3*count+1)
    let run := onlineStep P n m 0 T ε G false S ω
    let t := run^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = publish ∧ t.machine.halted = false ∧ t.machine.nr 63 = 2 ∧
      (∃ next : SchedulerLiveLedger regs batches t.machine, next.paused = ledger.paused ∧ next.slot = ledger.slot) ∧
      StoredChild regs (atContext t.machine 1) root ∧
      SchedulerRootRestoreFrame s.machine t.machine ∧
      (optionalSchedulerDraw (schedulerDrawStates P) (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
        (fun q => popActivationTape (schedulerActiveSlot slots q)))^[ticks] (s,tapes) = (t,tapes)) :=
  scheduler_root_report_restore_specifications.2





private theorem replayPublication_checkpoint : (∀ {strength maxBirth : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState} {B : ResourceBounds}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (born : b.start.live = b.checkpoint.birth) (labels : b.start.parent = b.checkpoint.parent)
    (current : paused.G = b.checkpoint.live) (capacity : b.start.live.length ≤ maxBirth)
    (success : Successful (sampledRefreshProgram strength) B b.start.parent.length b.start.live.length 0
      b.start.live.length η b.start.live true S
      (fun live H => opNorm (laplacian b.start.parent.length H-laplacian b.start.parent.length live) ≤
        η*initialMaxDegree b.start.parent.length b.start.live) ω),
    Nonempty (ChildCheckpoint (sampledRefreshProgram strength) B maxBirth η b.checkpoint (readOutput paused.machine))) :=
  scheduler_sampler_lifetime_specifications.2.2.2.2.2.2.2.2

private def BernsteinPublishReady.of_parked
    {pre : OnlineProgram} {regs : List (Bool × ℕ)} {C φ ε A : ℝ} {B : ResourceBounds}
    {n m maxBirth strength : ℕ} {s : InteractionState}
    (pieces samplers : List PieceBatch) (ledger : SchedulerLiveLedger regs samplers s.machine)
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (valid : ValidGraph n s.G) (capacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (archive : ∀ b ∈ samplers, Nonempty (BernsteinLiveSampler strength maxBirth B (ε*φ^5/(2*C^2)) b (ledger.paused b.start.key)))
    (uniformSize : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels) :
    BernsteinPublishReady pre (sampledRefreshProgram strength) regs C φ ε A B n m maxBirth s where
  pieces := pieces
  samplers := samplers
  ledger := ledger
  related := related
  pc := pc
  live := live
  running := running
  valid := valid
  capacity := capacity
  unit := unit
  decomposition := decomposition
  checkpoint := fun b member => by
    obtain ⟨actual⟩ := archive b member
    exact replayPublication_checkpoint actual.saved actual.born actual.labels (ledger.graph b member) actual.capacity actual.success
  uniformSize := uniformSize

private theorem schedulerReplay_finish_online (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0) :
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
    let machine := {s.machine with pc := publish,nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[4] s = {s with machine := machine,work := s.work+4} := by
  let base := pre.length
  let parser := rememberRemaining ++ schedulerEditDispatchCode (base+2) publish (base+28) (base+74) (base+98)
  let tail := replayRemoval (base+28) base ++ replayIfSurvives (base+74) base erase ++
    replayIfSurvives (base+98) (base+122) birth ++ skipBirthPayloadCode.map (relocateBranch (base+122)) ++ [.jump base]
  have layout : schedulerFrameReplayCode base publish erase birth = parser ++ tail := by
    simp only [schedulerFrameReplayCode,parser,tail,Nat.add_assoc,List.append_assoc]
  have program : pre ++ (schedulerFrameReplayCode base publish erase birth).map .core ++ post =
      pre ++ parser.map .core ++ (tail.map .core++post) := by
    rw [layout,List.map_append]
    simp only [List.append_assoc]
  dsimp only
  rw [program]
  have executed := schedulerCountedDispatch_empty_online pre (tail.map .core++post) publish (base+28) (base+74) (base+98)
    n m T ε G S ω s pc live running empty
  dsimp only at executed
  exact executed

private theorem schedulerReplay_exitGate (P replayPre replayPost gatePre gatePost : OnlineProgram)
    (erase birth restore publish slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (replay : P = replayPre ++ (schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core ++ replayPost)
    (gate : P = gatePre ++ [.core (.natConst 8 1),.core (.natBranch 63 8 restore publish)] ++ gatePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false)
    (running : s.done = false) (empty : s.machine.nr 60 = 0) :
    let q := {s.machine with
      pc := if s.machine.nr 63 ≤ 1 then restore else publish
      nr := Function.update (Function.update s.machine.nr 50 0) 8 1}
    (bernsteinRoutedStep slots P n m T ε G S)^[6] (s,tapes) =
      ({s with machine := q,work := s.work+6},tapes) := by
  let run := onlineStep P n m 0 T ε G false S ω
  let dispatch := {s.machine with
    pc := gatePre.length
    nr := Function.update (Function.update s.machine.nr 8 0) 50 0}
  let q := {s with machine := dispatch,work := s.work+4}
  have arrived : run^[4] s = q := by
    have execute := schedulerReplay_finish_online replayPre replayPost gatePre.length erase birth n m T ε G S ω
      s pc live running empty
    simpa only [← replay,run,dispatch,q] using execute
  have checked := schedulerInitialGate_online P gatePre gatePost 1 restore publish n m T ε G S ω q gate rfl live running
  have out : run^[6] s = {s with machine := {s.machine with
      pc := if s.machine.nr 63 ≤ 1 then restore else publish
      nr := Function.update (Function.update s.machine.nr 50 0) 8 1},work := s.work+6} := by
    rw [show (6 : ℕ) = 2+4 by decide,Function.iterate_add_apply,arrived]
    simpa [run,q,dispatch,Function.update_apply,Function.update_comm,Nat.add_assoc] using checked
  have noDraw : (run^[6] s).history.2.2 = s.history.2.2 := by rw [out]
  have routed := schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω 6 noDraw
  change (bernsteinRoutedStep slots P n m T ε G S)^[6] (s,tapes) = (run^[6] s,tapes) at routed
  rw [routed,out]

private theorem bernsteinReplay_to_publication
    (P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram)
    (regs : List (Bool × ℕ)) (erase birth slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (batches : List PieceBatch) (root : ArithmeticState)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false)
    (running : s.done = false) (atEnd : s.machine.nr 60 = 0)
    (parked : (s.machine.nr 63 = 2 ∧ StoredChild regs (atContext s.machine 1) root) ∨
      (s.machine.nr 63 = 1 ∧ ∃ origin, StoredChild regs (atContext origin 1) root ∧
        SchedulerSavedInitialReport origin s.machine))
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    ∃ ticks, let t := step^[ticks] (s,tapes)
      t.1.machine.pc = publishPre.length ∧ t.1.machine.halted = false ∧ t.1.machine.nr 63 = 2 ∧
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧
      (∃ next : SchedulerLiveLedger regs batches t.1.machine, next.paused = ledger.paused ∧ next.slot = ledger.slot) ∧
      StoredChild regs (atContext t.1.machine 1) root ∧
      ticks = bernsteinReplayExitTicks s.machine ∧ SchedulerRootRestoreFrame s.machine t.1.machine := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let dispatch : ArithmeticState := {s.machine with
    pc := if s.machine.nr 63 ≤ 1 then restorePre.length else publishPre.length
    nr := Function.update (Function.update s.machine.nr 50 0) 8 1}
  let q : InteractionState := {s with machine := dispatch,work := s.work+6}
  have arrived : step^[6] (s,tapes) = (q,tapes) :=
    schedulerReplay_exitGate P replayPre replayPost gatePre gatePost erase birth
      restorePre.length publishPre.length slots n m T ε G S ω s tapes replay gate pc live running atEnd
  have width : q.machine.nr 2 = s.machine.nr 2 := by simp [q,dispatch]
  have offset : q.machine.nr 56 = s.machine.nr 56 := by simp [q,dispatch]
  obtain ⟨qLedger, qSlots, qPaused, _, _, _⟩ :=
    scheduler_root_ledger_frame_specification.1 ledger width offset (by simp [q,dispatch]) (by simp [q,dispatch]) rfl
      (fun _ _ => rfl) (fun _ _ _ _ => ⟨rfl,rfl⟩) (fun _ _ _ => rfl)
  have unchanged (j : ℕ) (safe : j ∈ ([38,41,58,61] : List ℕ)) : q.machine.nr j = s.machine.nr j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
    rcases safe with rfl|rfl|rfl|rfl <;> rfl
  rcases parked with ⟨tag,held⟩ | ⟨tag,origin,held,saved⟩
  · refine ⟨6,?_⟩
    rw [arrived]
    exact ⟨by simp [q,dispatch,tag],live,by simp [q,dispatch,tag],rfl,rfl,⟨qLedger,qPaused,qSlots⟩,
      held.preserve_bank offset width rfl rfl,by simp [bernsteinReplayExitTicks,tag],
      ⟨width,offset,by simp [q,dispatch],by simp [q,dispatch],fun _ _ _ _ => ⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩,
        unchanged,
        rfl⟩⟩
  · have restored := SchedulerSavedInitialReport.restoreLedger P restorePre restorePost publishPre.length slots n m T
      ε G S ω q tapes origin root regs batches qLedger held (saved.preserve width offset rfl rfl rfl)
      restore (by simp [q,dispatch,tag]) live running (by rwa [width]) (by rwa [offset])
      (by simpa [qSlots,q,dispatch,metadataHead,atContext] using metadataBelowFloor)
    let count := origin.nm (contextAddress (origin.nr 2) 1 (origin.nr 56+childDataCell 0))
    let k := 12*q.machine.nr 2+46+7*(3*count+1)
    obtain ⟨status,publish,alive,nextTag,⟨packed,paused,slotsKept⟩,rootHeld,framed,route⟩ := restored
    let current := (onlineStep P n m 0 T ε G false S ω)^[k] q
    change current = {q with machine := current.machine,work := q.work+k} at status
    have restoredFrame : SchedulerRootRestoreFrame q.machine current.machine := framed
    refine ⟨k+6,?_⟩
    rw [Function.iterate_add_apply,arrived]
    change step^[k] (q,tapes) = (current,tapes) at route
    rw [route]
    have tally : s.machine.nm (contextAddress (s.machine.nr 2) (2^s.machine.nr 2-1)
          (s.machine.nr 56+childDataCell 0)) = count := by
      rw [saved.sameWidth,saved.sameFloor]
      exact saved.saved 0 (by omega)
    refine ⟨publish,alive,nextTag,by rw [status]; simp [q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm],
      rfl,⟨packed,paused.trans qPaused,slotsKept.trans qSlots⟩,rootHeld,by
        rw [bernsteinReplayExitTicks,if_neg (by rw [tag]; decide),tally]
        simp [k,width,Nat.add_comm],?_⟩
    have banks := restoredFrame.banks
    have arrays := restoredFrame.arrays
    rw [width,offset] at banks
    rw [offset] at arrays
    exact ⟨restoredFrame.width.trans width,restoredFrame.floor.trans offset,
      restoredFrame.metadata.trans (by simp [q,dispatch]),restoredFrame.allocation.trans (by simp [q,dispatch]),
      banks,arrays,fun j safe => (restoredFrame.registers j safe).trans (unchanged j safe),
      restoredFrame.strength⟩

private theorem bernsteinReplay_publishReady {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram)
    (regs : List (Bool × ℕ)) (erase birth slots n m T maxBirth strength : ℕ)
    (ε C φ A : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (root : ArithmeticState)
    (pieces samplers : List PieceBatch) (ledger : SchedulerLiveLedger regs samplers s.machine)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (atEnd : s.machine.nr 60 = 0)
    (parked : (s.machine.nr 63 = 2 ∧ StoredChild regs (atContext s.machine 1) root) ∨
      (s.machine.nr 63 = 1 ∧ ∃ origin, StoredChild regs (atContext origin 1) root ∧
        SchedulerSavedInitialReport origin s.machine))
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ samplers, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ledger tapes authority)
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (valid : ValidGraph n s.G) (capacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (size : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels) :
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 2 ∧
        StoredChild regs (atContext t.1.machine 1) root ∧
      ticks = bernsteinReplayExitTicks s.machine ∧
      SchedulerRootRestoreFrame s.machine t.1.machine ∧
        ∃ ready : BernsteinPublishReady publishPre (sampledRefreshProgram strength) regs C φ ε A B n m maxBirth t.1,
          ready.pieces = pieces ∧ ready.samplers = samplers ∧
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.ledger t.2 authority ∧
          ready.ledger.slot = ledger.slot ∧ ready.ledger.paused = ledger.paused := by
  obtain ⟨ticks,arrived,alive,tag,status,sameTape,⟨next,paused,slotsKept⟩,rootHeld,elapsed,framed⟩ :=
    bernsteinReplay_to_publication P replayPre replayPost gatePre gatePost restorePre restorePost publishPre
      regs erase birth slots n m T ε G S ω s tapes samplers root ledger replay gate restore pc live running atEnd parked
      space outputBelowFloor metadataBelowFloor
  let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
  have runningNow : t.1.done = false := (congrArg InteractionState.done status).trans running
  have graph := congrArg InteractionState.G status
  have all : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) next t.2 authority := by
    rw [sameTape]
    exact archive.same_batches rfl slotsKept paused
  let ready := BernsteinPublishReady.of_parked pieces samplers next related arrived alive runningNow
    (graph.symm ▸ valid) (graph.symm ▸ capacity) (graph.symm ▸ unit) (graph.symm ▸ decomposition)
    (fun b member => by
      obtain ⟨_,actual,_⟩ := all b member
      exact ⟨actual⟩) size
  exact ⟨ticks,status,sameTape,tag,rootHeld,elapsed,framed,ready,rfl,rfl,all,slotsKept,paused⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_replay_publication_specifications :
  (∀ (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
    let machine := {s.machine with pc := publish,nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[4] s = {s with machine := machine,work := s.work+4}) ∧
  (∀ (P replayPre replayPost gatePre gatePost : OnlineProgram)
    (erase birth restore publish slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (replay : P = replayPre ++ (schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core ++ replayPost)
    (gate : P = gatePre ++ [.core (.natConst 8 1),.core (.natBranch 63 8 restore publish)] ++ gatePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false)
    (running : s.done = false) (empty : s.machine.nr 60 = 0),
    let q := {s.machine with
      pc := if s.machine.nr 63 ≤ 1 then restore else publish
      nr := Function.update (Function.update s.machine.nr 50 0) 8 1}
    (bernsteinRoutedStep slots P n m T ε G S)^[6] (s,tapes) =
      ({s with machine := q,work := s.work+6},tapes)) ∧
  (∀ (P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram)
    (regs : List (Bool × ℕ)) (erase birth slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (batches : List PieceBatch) (root : ArithmeticState)
    (ledger : SchedulerLiveLedger regs batches s.machine)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false)
    (running : s.done = false) (atEnd : s.machine.nr 60 = 0)
    (parked : (s.machine.nr 63 = 2 ∧ StoredChild regs (atContext s.machine 1) root) ∨
      (s.machine.nr 63 = 1 ∧ ∃ origin, StoredChild regs (atContext origin 1) root ∧
        SchedulerSavedInitialReport origin s.machine))
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ batches, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56),
    let step := bernsteinRoutedStep slots P n m T ε G S
    ∃ ticks, let t := step^[ticks] (s,tapes)
      t.1.machine.pc = publishPre.length ∧ t.1.machine.halted = false ∧ t.1.machine.nr 63 = 2 ∧
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧
      (∃ next : SchedulerLiveLedger regs batches t.1.machine, next.paused = ledger.paused ∧ next.slot = ledger.slot) ∧
      StoredChild regs (atContext t.1.machine 1) root ∧
      ticks = bernsteinReplayExitTicks s.machine ∧ SchedulerRootRestoreFrame s.machine t.1.machine) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram)
    (regs : List (Bool × ℕ)) (erase birth slots n m T maxBirth strength : ℕ)
    (ε C φ A : ℝ) (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (root : ArithmeticState)
    (pieces samplers : List PieceBatch) (ledger : SchedulerLiveLedger regs samplers s.machine)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (pc : s.machine.pc = replayPre.length) (live : s.machine.halted = false) (running : s.done = false)
    (atEnd : s.machine.nr 60 = 0)
    (parked : (s.machine.nr 63 = 2 ∧ StoredChild regs (atContext s.machine 1) root) ∨
      (s.machine.nr 63 = 1 ∧ ∃ origin, StoredChild regs (atContext origin 1) root ∧
        SchedulerSavedInitialReport origin s.machine))
    (space : 3 ≤ 2^s.machine.nr 2)
    (outputBelowFloor : 3*s.machine.nm 0 < s.machine.nr 56)
    (metadataBelowFloor : ∀ b ∈ samplers, metadataHead (atContext s.machine (ledger.slot b.start.key))+9 ≤ s.machine.nr 56)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ledger tapes authority)
    (related : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (valid : ValidGraph n s.G) (capacity : s.G.length ≤ m) (unit : UnweightedInput s.G)
    (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (size : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 2 ∧
        StoredChild regs (atContext t.1.machine 1) root ∧
      ticks = bernsteinReplayExitTicks s.machine ∧
      SchedulerRootRestoreFrame s.machine t.1.machine ∧
        ∃ ready : BernsteinPublishReady publishPre (sampledRefreshProgram strength) regs C φ ε A B n m maxBirth t.1,
          ready.pieces = pieces ∧ ready.samplers = samplers ∧
          BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.ledger t.2 authority ∧
          ready.ledger.slot = ledger.slot ∧ ready.ledger.paused = ledger.paused) :=
  ⟨@schedulerReplay_finish_online, @schedulerReplay_exitGate, @bernsteinReplay_to_publication, @bernsteinReplay_publishReady⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction



private theorem publicCheckpoint_bernsteinPrefixCharge_updateBudget : (∀ (C K sizeRate initRate workRate decompositionRate ε : ℝ) (initLog workLog m frames : ℕ)
    {rootRate administrativeRate loadRate eraseRate rows sourceWork total : ℕ}
    (charge : SchedulerPrefixCharge rootRate administrativeRate loadRate eraseRate rows sourceWork frames total)
    (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+administrativeRate+max loadRate (2*eraseRate) : ℕ) : ℝ) ≤
      workRate*logCapacity m^workLog*ε⁻¹^4)
    (rowsBound : (rows : ℝ) ≤ decompositionRate*(frames+1)*logCapacity m^19)
    (rootBound : (sourceWork : ℝ) ≤ decompositionRate*(frames+1)*logCapacity m^19),
    (total : ℝ) ≤ updateBudget (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog) m frames ε) :=
  scheduler_resource_bound_specifications.2.2.2.2.2.2.1

private theorem publicCheckpoint_scheduler_frame_administrative_charge : (∀ {bits rows edits retired scanWork total : ℕ}
    (editCount : edits ≤ rows) (retiredCount : retired ≤ rows+1)
    (scan : scanWork ≤ (28*bits+158)*edits+(8*bits+75)*retired+(8*bits+25))
    (gates : total ≤ scanWork+9),
    total ≤ (36*bits+267)*(rows+1)) :=
  scheduler_cost_specifications.2.2.2.2.2.1

private theorem publicCheckpoint_creation_count_le_edit_records : (∀ (edits : List PieceEdit),
    edits.countP PieceEdit.creates ≤ (edits.map pieceEditRecords).sum) :=
  scheduler_cost_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem publicCheckpoint_pieceEditRecords_sum_of_decode : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

private theorem publicCheckpoint_interaction_after_inactive : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true),
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem publicCheckpoint_interaction_outputs_prefix : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j),
    (interaction P n m b T ε G dec S ω i).outputs <+:
      (interaction P n m b T ε G dec S ω j).outputs) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem publicCheckpoint_pausedYield_visible_frame : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.1

private theorem publicCheckpoint_deliver_empty_message : (∀ (n m b : ℕ) (dec : Bool) (G : Graph),
    deliver n m b dec G ([], []) = none) :=
  scheduler_yield_guard_specifications.1

private theorem publicCheckpoint_onlineRun_same_outputs_graph : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ} {G : Graph}
    {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).outputs = s.outputs),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).G = s.G) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.1

private theorem schedulerLogCapacity_mono {n m : ℕ} (size : n ≤ m) : logCapacity n ≤ logCapacity m := by
  unfold logCapacity
  have positive : (0 : ℝ) < (max 2 n : ℕ) := by exact_mod_cast (show 0 < max 2 n by omega)
  have ordered : (↑(max 2 n) : ℝ) ≤ (max 2 m : ℕ) := by exact_mod_cast (max_le_max (le_refl 2) size)
  exact add_le_add le_rfl (Real.log_le_log positive ordered)

private theorem BernsteinSourceYield.prefix_bounds
    {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (success : SuccessfulDecomposition P C φ n m T G strategy tape)
    (unit : ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G) :
    ∃ first : Snapshot, root.outputs.head? = some first ∧
      (first.work : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (first.H.length : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (root.work : ℝ)-first.work ≤ C*φ⁻¹^3*((root.outputs.length-1 : ℕ)+1)*logCapacity n^7 ∧
      (((root.outputs.drop 1).map fun frame => frame.H.length).sum : ℝ) ≤
        C*φ⁻¹^3*((root.outputs.length-1 : ℕ)+1)*logCapacity n^7 := by
  let before := interaction P n m 0 T φ G false strategy tape source.tick
  obtain ⟨finish,ended,first,rest,outputs,_,startup,firstRows,budget⟩ := success
  have strict : source.tick < finish := by
    by_contra! early
    rcases ended with done | nonunit
    · have same := publicCheckpoint_interaction_after_inactive P n m 0 T φ G false strategy tape early (Or.inl done)
      have running := source.live.1
      change before.done = false at running
      rw [show before = _ from same,done] at running
      contradiction
    · exact nonunit (unit finish early)
  let frame : Snapshot := ⟨before.G,readOutput before.machine,before.work+1⟩
  have parked := publicCheckpoint_pausedYield_visible_frame (ω := tape) (b := 0) (T := T) (n := n) (m := m)
    (ε := φ) (G := G) (dec := false) source.live.1 source.live.2.1 source.live.2.2
  have own : root.outputs = before.outputs++[frame] := by rw [source.parkedState]; exact parked.1
  have clock : root.work = frame.work := by
    rw [source.parkedState]
    simp [frame,before,pausedYield,onlineStep,source.live.1,source.live.2.1,source.live.2.2,publicCheckpoint_deliver_empty_message]
  have delivered := source.resume (strategy root.history) rfl
  have sameOutput : (interaction P n m 0 T φ G false strategy tape (source.tick+1)).outputs = root.outputs := by
    rw [← delivered]
    simp only [resumeYield]
    split <;> try rfl
    split <;> rfl
  obtain ⟨future,join⟩ := publicCheckpoint_interaction_outputs_prefix P n m 0 T φ G false strategy tape strict
  rw [sameOutput,outputs] at join
  have index : root.outputs.length-1 = before.outputs.length := by rw [own,List.length_append,List.length_singleton]; omega
  have atIndex : (interaction P n m 0 T φ G false strategy tape finish).outputs[root.outputs.length-1]? = some frame := by
    rw [outputs,← join,index,own,List.append_assoc,List.singleton_append]
    simp [List.getElem?_append_right]
  obtain ⟨native,words⟩ := budget (root.outputs.length-1) frame atIndex
  have headAt : root.outputs.head? = some first := by
    cases list : root.outputs with
    | nil => have impossible := congrArg List.length own; simp [list] at impossible
    | cons head tail =>
      have equal : first = head := by simpa [list] using congrArg List.head? join.symm
      simp [equal]
  have reports : rest.take (root.outputs.length-1) = root.outputs.drop 1 := by
    cases list : root.outputs with
    | nil => simp
    | cons head tail =>
      have suffix : rest = tail++future := by simpa [list] using congrArg (List.drop 1) join.symm
      simp [suffix]
  exact ⟨first,headAt,startup,firstRows,by rwa [clock],by rwa [← reports]⟩

private theorem BernsteinSourceYield.first_unit
    {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (base : UnweightedInput G) (first : root.outputs.length = 1) :
    ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G := by
  let start : InteractionState := {G := G}
  have published := publicCheckpoint_pausedYield_visible_frame (ω := tape) (b := 0) (T := T) (n := n) (m := m)
    (ε := φ) (G := G) (dec := false) source.live.1 source.live.2.1 source.live.2.2
  have noEarlier : (interaction P n m 0 T φ G false strategy tape source.tick).outputs = [] := by
    have length := congrArg List.length published.1
    rw [← source.parkedState,first,List.length_append,List.length_singleton] at length
    exact List.length_eq_zero_iff.mp (by omega)
  intro i earlier
  have before := publicCheckpoint_interaction_outputs_prefix P n m 0 T φ G false strategy tape earlier
  have empty : (interaction P n m 0 T φ G false strategy tape i).outputs = [] := by rw [noEarlier] at before; simpa using before
  have graph := publicCheckpoint_onlineRun_same_outputs_graph start i (by simpa [start,interaction] using empty)
  rw [show (interaction P n m 0 T φ G false strategy tape i).G = G from graph]
  exact base

private theorem BernsteinPublicCheckpoint.account_index
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (b : PieceBatch) (member : b ∈ state.publication.samplers) :
    s.machine.nr 59-1-state.publication.ledger.slot b.start.key < state.charge.accounts.length := by
  have low := (state.publication.ledger.allocated b member).1
  have high := (state.publication.ledger.allocated b member).2
  have length := state.accountSlots
  omega

private def BernsteinPublicCheckpoint.first
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first nativeFirst : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (publication : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      first s unread authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape publication.root publication.pieces)
    (nativeOutput : publication.root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G)
    (work : s.work = first.work)
    (reached : ∃ time, (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (memory : BernsteinReplayMemory false limit s.machine s.machine) (initialized : s.machine.nr 63 = 2)
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length) :
    BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first first s unread authority where
  publication := publication
  source := source
  nativeUnit := publication.rootYield.first_unit initialGraphUnit (by simp [nativeOutput])
  nativeFirst := nativeFirst
  nativeHead := by simp [nativeOutput]
  reached := reached
  memory := memory
  initialized := initialized
  firstWork_le := work.symm.le
  allocations := by simpa [nativeOutput] using allocated
  charge := by
    let zero := SchedulerPrefixCharge.after_first_frame rootRate adminRate birthRate eraseRate (s.machine.nr 59-2)
    exact ⟨0,0,zero.accounts,zero.records.trans (Nat.zero_le _),zero.samplers,Nat.zero_le _,Nat.zero_le _,
      by rw [work,Nat.sub_self]; exact Nat.zero_le _⟩
  accountSlots := by
    simp only [List.length_replicate,SchedulerPrefixCharge.after_first_frame]
    have enough := memory.allocation.1
    omega

private theorem BernsteinPublicCheckpoint.first_exists {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first nativeFirst : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (publication : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      first s unread authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape publication.root publication.pieces)
    (nativeOutput : publication.root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G)
    (work : s.work = first.work)
    (reached : ∃ time, (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (memory : BernsteinReplayMemory false limit s.machine s.machine) (initialized : s.machine.nr 63 = 2)
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length) :
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first first s unread authority) := by
  exact ⟨BernsteinPublicCheckpoint.first publication source nativeOutput initialGraphUnit work reached memory initialized allocated⟩

private theorem BernsteinPublicCheckpoint.update_allocation
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth limit strength rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s q : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    {root : InteractionState} {report : Snapshot} {edits : List PieceEdit}
    (reported : root.outputs = state.publication.root.outputs++[report])
    (decoded : decodeEdits report.H.length report.H = some edits)
    (unchanged : q.machine.nr 59 = s.machine.nr 59)
    (room : (root.outputs.map fun frame => frame.H.length).sum+2 ≤ limit) :
    q.machine.nr 59+edits.countP PieceEdit.creates ≤ limit := by
  have creations := publicCheckpoint_creation_count_le_edit_records edits
  have records := publicCheckpoint_pieceEditRecords_sum_of_decode decoded
  change edits.countP PieceEdit.creates ≤ (edits.map pieceEditRecords).sum at creations
  rw [records] at creations
  rw [reported,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at room
  rw [unchanged]
  have prior := state.allocations
  omega

private def bernsteinUpdate_work_charge
    {rootRate birthRate eraseRate bits rawBefore sourceBefore framesBefore workBefore : ℕ}
    {report editCount retired nativeTicks rootTicks scanTicks childTicks spent nextSlot : ℕ}
    (previous : SchedulerPrefixCharge rootRate (256*(bits+1)) birthRate eraseRate rawBefore sourceBefore framesBefore workBefore)
    (samplers : SchedulerFrameAccounts birthRate eraseRate
      (previous.accounts.map ChildWorkAccount.records).sum (previous.accounts.map ChildWorkAccount.work).sum
      report childTicks nextSlot)
    (positiveBits : 0 < bits) (edits : editCount ≤ report) (retirement : retired ≤ report+1)
    (native : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25))
    (work : spent ≤ rootTicks+(scanTicks+9)+childTicks) :
    SchedulerPrefixCharge rootRate (256*(bits+1)) birthRate eraseRate (rawBefore+report)
      (sourceBefore+nativeTicks) (framesBefore+1) (workBefore+spent) := by
  have administrative := publicCheckpoint_scheduler_frame_administrative_charge edits retirement scans
    (total := scanTicks+9) le_rfl
  have rate : 36*bits+267 ≤ 256*(bits+1) := by omega
  exact previous.frame_from_sampler_charge samplers.charge native
    (administrative.trans (Nat.mul_le_mul_right (report+1) rate)) work

private def BernsteinPublicCheckpoint.advance_accounted
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate birthRate eraseRate bits duration : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread future : Fin (slots+1) → BucketTape}
    {first prior current report : Snapshot} {s t : InteractionState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior s unread authority)
    (published : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      current t future authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape published.root published.pieces)
    (unit : ∀ i ≤ published.rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (nativeOutput : published.root.outputs = old.publication.root.outputs++[report])
    (outerOutput : t.outputs = s.outputs++[current])
    (execution : (bernsteinRoutedStep slots P n m T ε G S)^[duration] (s,unread) = (t,future))
    (memory : BernsteinReplayMemory false limit t.machine t.machine) (initialized : t.machine.nr 63 = 2)
    (allocated : t.machine.nr 59 ≤ s.machine.nr 59+report.H.length)
    {editCount retired nativeTicks rootTicks scanTicks childTicks spent : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum report.H.length childTicks (t.machine.nr 59))
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : published.root.work = old.publication.root.work+nativeTicks) (outerWork : t.work = s.work+spent)
    (bitPositive : 0 < bits) (edits : editCount ≤ report.H.length) (retire : retired ≤ report.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25))
    (work : spent ≤ rootTicks+(scanTicks+9)+childTicks) :
    BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first current t future authority := by
  have originOutput : old.publication.root.outputs ≠ [] := by
    intro empty
    have head := old.nativeHead
    simp [empty] at head
  have reports : ((old.publication.root.outputs.drop 1).map fun frame => frame.H.length).sum+report.H.length =
      ((published.root.outputs.drop 1).map fun frame => frame.H.length).sum := by
    rw [nativeOutput]
    cases priorOutputs : old.publication.root.outputs with
    | nil => exact (originOutput priorOutputs).elim
    | cons head tail => simp [List.map_append,List.sum_append]
  have native : old.publication.root.work-old.nativeFirst.work+nativeTicks = published.root.work-old.nativeFirst.work := by
    rw [nativeWork]
    omega
  have publicCount : s.outputs.length-1+1 = t.outputs.length-1 := by
    have nonempty : 0 < s.outputs.length := by
      rw [← old.publication.rootCount]
      exact List.length_pos_iff_ne_nil.mpr originOutput
    rw [outerOutput,List.length_append,List.length_singleton]
    omega
  have total : s.work-first.work+spent = t.work-first.work := by
    rw [outerWork]
    have firstLe := old.firstWork_le
    omega
  let measured := bernsteinUpdate_work_charge old.charge accounts bitPositive edits retire rootCharge scans work
  let charge := measured.reindex reports native publicCount total
  apply old.advance published source unit nativeOutput execution (by rw [outerWork]; omega) memory initialized allocated charge
  exact accounts.slots

private theorem BernsteinPublicCheckpoint.advance_accounted_exists {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate birthRate eraseRate bits duration : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread future : Fin (slots+1) → BucketTape}
    {first prior current report : Snapshot} {s t : InteractionState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior s unread authority)
    (published : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      current t future authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape published.root published.pieces)
    (unit : ∀ i ≤ published.rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (nativeOutput : published.root.outputs = old.publication.root.outputs++[report])
    (outerOutput : t.outputs = s.outputs++[current])
    (execution : (bernsteinRoutedStep slots P n m T ε G S)^[duration] (s,unread) = (t,future))
    (memory : BernsteinReplayMemory false limit t.machine t.machine) (initialized : t.machine.nr 63 = 2)
    (allocated : t.machine.nr 59 ≤ s.machine.nr 59+report.H.length)
    {editCount retired nativeTicks rootTicks scanTicks childTicks spent : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum report.H.length childTicks (t.machine.nr 59))
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : published.root.work = old.publication.root.work+nativeTicks) (outerWork : t.work = s.work+spent)
    (bitPositive : 0 < bits) (edits : editCount ≤ report.H.length) (retire : retired ≤ report.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25))
    (work : spent ≤ rootTicks+(scanTicks+9)+childTicks) :
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first current t future authority) := by
  exact ⟨old.advance_accounted published source unit nativeOutput outerOutput execution memory initialized allocated accounts nativeBefore nativeWork outerWork bitPositive edits retire rootCharge scans work⟩

private theorem BernsteinPublicCheckpoint.update_budget
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (K sizeRate initRate workRate decompositionRate : ℝ) (initLog workLog : ℕ)
    (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ workRate*logCapacity m^workLog*ε⁻¹^4)
    (rows : (((state.publication.root.outputs.drop 1).map fun f => f.H.length).sum : ℝ) ≤
      decompositionRate*((s.outputs.length-1 : ℕ)+1)*logCapacity m^19)
    (native : ((state.publication.root.work-state.nativeFirst.work : ℕ) : ℝ) ≤
      decompositionRate*((s.outputs.length-1 : ℕ)+1)*logCapacity m^19) :
    (s.work : ℝ)-first.work ≤ updateBudget
      (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog)
      m (s.outputs.length-1) ε := by
  rw [← Nat.cast_sub state.firstWork_le]
  exact publicCheckpoint_bernsteinPrefixCharge_updateBudget C K sizeRate initRate workRate decompositionRate ε initLog workLog
    m (s.outputs.length-1) state.charge positive small nonnegative rate
    (by simpa only [Nat.cast_list_sum,List.map_map,Function.comp_def] using rows) native

private theorem BernsteinPublicCheckpoint.source_charges
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (success : SuccessfulDecomposition decomposer C φ n m T G strategy tape)
    (κ : ℝ) (nle : n ≤ m) (sourceConstant : 0 ≤ C) (phi : 0 < φ) (κnonneg : 0 ≤ κ)
    (conductance : φ⁻¹ ≤ κ*logCapacity m^4) :
    let j := s.outputs.length-1
    let bound := C*κ^3*((j : ℝ)+1)*logCapacity m^19
    (((state.publication.root.outputs.drop 1).map fun frame => frame.H.length).sum : ℝ) ≤ bound ∧
    ((state.publication.root.work-state.nativeFirst.work : ℕ) : ℝ) ≤ bound := by
  obtain ⟨nativeFirst,head,_,_,work,reports⟩ := state.publication.rootYield.prefix_bounds success state.nativeUnit
  have firstAt : nativeFirst = state.nativeFirst := Option.some.inj (head.symm.trans state.nativeHead)
  have localLog := schedulerLogCapacity_mono nle
  have nonnegative : 0 ≤ logCapacity n := by
    unfold logCapacity
    have base : (1 : ℝ) ≤ max 2 n := by exact_mod_cast (show 1 ≤ max 2 n by omega)
    linarith [Real.log_nonneg base]
  let j := s.outputs.length-1
  let budget := C*κ^3*((j : ℝ)+1)*logCapacity m^19
  have enlarged : C*φ⁻¹^3*((j : ℝ)+1)*logCapacity n^7 ≤ budget := by
    calc
      _ ≤ C*(κ*logCapacity m^4)^3*((j : ℝ)+1)*logCapacity m^7 := by gcongr
      _ = budget := by dsimp [budget]; ring
  rw [state.publication.rootCount] at work reports
  refine ⟨reports.trans enlarged,?_⟩
  rw [firstAt] at work
  by_cases order : state.nativeFirst.work ≤ state.publication.root.work
  · rw [Nat.cast_sub order]
    exact work.trans enlarged
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    rw [Nat.cast_zero]
    change 0 ≤ C*κ^3*((j : ℝ)+1)*logCapacity m^19
    exact mul_nonneg (mul_nonneg (mul_nonneg sourceConstant (pow_nonneg κnonneg _)) (by positivity))
      (pow_nonneg (nonnegative.trans localLog) _)

private theorem BernsteinPublicCheckpoint.update_budget_of_source
    {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (success : SuccessfulDecomposition decomposer C φ n m T G strategy tape)
    (K κ sizeRate initRate workRate : ℝ) (initLog workLog : ℕ)
    (nle : n ≤ m) (sourceConstant : 0 ≤ C) (phi : 0 < φ) (κnonneg : 0 ≤ κ)
    (conductance : φ⁻¹ ≤ κ*logCapacity m^4) (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ workRate*logCapacity m^workLog*ε⁻¹^4) :
    (s.work : ℝ)-first.work ≤ updateBudget
      (bernsteinResourceBounds C K sizeRate initRate workRate (C*κ^3) initLog workLog) m (s.outputs.length-1) ε := by
  obtain ⟨records,work⟩ := state.source_charges success κ nle sourceConstant phi κnonneg conductance
  exact state.update_budget K sizeRate initRate workRate (C*κ^3) initLog workLog positive small nonnegative rate records work

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_public_checkpoint_specifications :
  (∀ {P : OnlineProgram} {C φ : ℝ} {n m T : ℕ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (success : SuccessfulDecomposition P C φ n m T G strategy tape)
    (unit : ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G),
    ∃ first : Snapshot, root.outputs.head? = some first ∧
      (first.work : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (first.H.length : ℝ) ≤ C*φ⁻¹*(n+m+1)*logCapacity n^5 ∧
      (root.work : ℝ)-first.work ≤ C*φ⁻¹^3*((root.outputs.length-1 : ℕ)+1)*logCapacity n^7 ∧
      (((root.outputs.drop 1).map fun frame => frame.H.length).sum : ℝ) ≤
        C*φ⁻¹^3*((root.outputs.length-1 : ℕ)+1)*logCapacity n^7) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {φ : ℝ} {G : Graph} {strategy : Strategy} {tape : BucketTape}
    {root : InteractionState} (source : BernsteinSourceYield P n m T φ G strategy tape root)
    (base : UnweightedInput G) (first : root.outputs.length = 1),
    ∀ i ≤ source.tick, UnweightedInput (interaction P n m 0 T φ G false strategy tape i).G) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (b : PieceBatch) (member : b ∈ state.publication.samplers),
    s.machine.nr 59-1-state.publication.ledger.slot b.start.key < state.charge.accounts.length) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first nativeFirst : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (publication : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      first s unread authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape publication.root publication.pieces)
    (nativeOutput : publication.root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G)
    (work : s.work = first.work)
    (reached : ∃ time, (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (memory : BernsteinReplayMemory false limit s.machine s.machine) (initialized : s.machine.nr 63 = 2)
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length),
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first first s unread authority)) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth limit strength rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s q : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    {root : InteractionState} {report : Snapshot} {edits : List PieceEdit}
    (reported : root.outputs = state.publication.root.outputs++[report])
    (decoded : decodeEdits report.H.length report.H = some edits)
    (unchanged : q.machine.nr 59 = s.machine.nr 59)
    (room : (root.outputs.map fun frame => frame.H.length).sum+2 ≤ limit),
    q.machine.nr 59+edits.countP PieceEdit.creates ≤ limit) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate birthRate eraseRate bits duration : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread future : Fin (slots+1) → BucketTape}
    {first prior current report : Snapshot} {s t : InteractionState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior s unread authority)
    (published : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      current t future authority)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape published.root published.pieces)
    (unit : ∀ i ≤ published.rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (nativeOutput : published.root.outputs = old.publication.root.outputs++[report])
    (outerOutput : t.outputs = s.outputs++[current])
    (execution : (bernsteinRoutedStep slots P n m T ε G S)^[duration] (s,unread) = (t,future))
    (memory : BernsteinReplayMemory false limit t.machine t.machine) (initialized : t.machine.nr 63 = 2)
    (allocated : t.machine.nr 59 ≤ s.machine.nr 59+report.H.length)
    {editCount retired nativeTicks rootTicks scanTicks childTicks spent : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum report.H.length childTicks (t.machine.nr 59))
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : published.root.work = old.publication.root.work+nativeTicks) (outerWork : t.work = s.work+spent)
    (bitPositive : 0 < bits) (edits : editCount ≤ report.H.length) (retire : retired ≤ report.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25))
    (work : spent ≤ rootTicks+(scanTicks+9)+childTicks),
    Nonempty (BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first current t future authority)) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (K sizeRate initRate workRate decompositionRate : ℝ) (initLog workLog : ℕ)
    (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ workRate*logCapacity m^workLog*ε⁻¹^4)
    (rows : (((state.publication.root.outputs.drop 1).map fun f => f.H.length).sum : ℝ) ≤
      decompositionRate*((s.outputs.length-1 : ℕ)+1)*logCapacity m^19)
    (native : ((state.publication.root.work-state.nativeFirst.work : ℕ) : ℝ) ≤
      decompositionRate*((s.outputs.length-1 : ℕ)+1)*logCapacity m^19),
    (s.work : ℝ)-first.work ≤ updateBudget
      (bernsteinResourceBounds C K sizeRate initRate workRate decompositionRate initLog workLog)
      m (s.outputs.length-1) ε) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (success : SuccessfulDecomposition decomposer C φ n m T G strategy tape)
    (κ : ℝ) (nle : n ≤ m) (sourceConstant : 0 ≤ C) (phi : 0 < φ) (κnonneg : 0 ≤ κ)
    (conductance : φ⁻¹ ≤ κ*logCapacity m^4),
    let j := s.outputs.length-1
    let bound := C*κ^3*((j : ℝ)+1)*logCapacity m^19
    (((state.publication.root.outputs.drop 1).map fun frame => frame.H.length).sum : ℝ) ≤ bound ∧
    ((state.publication.root.work-state.nativeFirst.work : ℕ) : ℝ) ≤ bound) ∧
  (∀ {P decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {C φ ε : ℝ} {B : ResourceBounds}
    {slots n m T maxBirth strength limit rootRate adminRate birthRate eraseRate : ℕ}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {full unread : Fin (slots+1) → BucketTape}
    {first prior : Snapshot} {s : InteractionState} {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (state : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate adminRate birthRate eraseRate G S strategy tape full first prior s unread authority)
    (success : SuccessfulDecomposition decomposer C φ n m T G strategy tape)
    (K κ sizeRate initRate workRate : ℝ) (initLog workLog : ℕ)
    (nle : n ≤ m) (sourceConstant : 0 ≤ C) (phi : 0 < φ) (κnonneg : 0 ≤ κ)
    (conductance : φ⁻¹ ≤ κ*logCapacity m^4) (positive : 0 < ε) (small : ε ≤ 1) (nonnegative : 0 ≤ workRate)
    (rate : ((rootRate+adminRate+max birthRate (2*eraseRate) : ℕ) : ℝ) ≤ workRate*logCapacity m^workLog*ε⁻¹^4),
    (s.work : ℝ)-first.work ≤ updateBudget
      (bernsteinResourceBounds C K sizeRate initRate workRate (C*κ^3) initLog workLog) m (s.outputs.length-1) ε) :=
  ⟨@BernsteinSourceYield.prefix_bounds,
    @BernsteinSourceYield.first_unit,
    @BernsteinPublicCheckpoint.account_index,
    @BernsteinPublicCheckpoint.first_exists,
    @BernsteinPublicCheckpoint.update_allocation,
    @BernsteinPublicCheckpoint.advance_accounted_exists,
    @BernsteinPublicCheckpoint.update_budget,
    @BernsteinPublicCheckpoint.source_charges,
    @BernsteinPublicCheckpoint.update_budget_of_source⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

open private frameFields from Definitions.hex_8a.hex_03.Def_AdaptiveRefresh_Main_Reduction_TapeReplay

universe bundle_u1

private theorem deliveryCertificate_bernsteinMonitor_reached : (∀ {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread)),
    let monitored := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    monitored.1.1 = s ∧ unreadActivationTapes full monitored.2 = unread) :=
  scheduler_slot_observation_specifications.1

private theorem deliveryCertificate_bernsteinMonitor_callback_step : (∀ {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (callback : s.machine.pc = decomposition ∨ s.machine.pc = piece)
    (selected : s.machine.nr 1 = slot.val),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (time+1)).1.2 slot =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot+1) :=
  scheduler_slot_observation_specifications.2.2.2.2.2.2.2.1

private theorem deliveryCertificate_bernsteinMonitor_no_callbacks : (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (window : ∀ i < ticks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉
        schedulerPauseEvent decomposition piece),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).1.2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2) :=
  scheduler_slot_observation_specifications.2.2.2.2.2.2.2.2

private theorem deliveryCertificate_schedulerMonitor_prefix_ordinal_mono : (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (initial : InteractionState) (yields seen : Fin (slots+1) → ℕ) (slot : Fin (slots+1)),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    Monotone (fun time => ((monitor^[time]) ((initial,yields),seen)).1.2 slot)) :=
  scheduler_delivery_monitor_specifications.{0}.2.2.2.2.2.2.1

private theorem deliveryCertificate_schedulerMonitor_physical : (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let actual := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let u := monitor^[ticks] ((s,yields),seen)
    (u.1.1,u.2) = actual^[ticks] (s,seen)) :=
  scheduler_delivery_monitor_specifications.{0}.2.1





private theorem deliveryCertificate_pausedYield_visible_frame : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.1

private theorem deliveryCertificate_deliver_empty_message : (∀ (n m b : ℕ) (dec : Bool) (G : Graph),
    deliver n m b dec G ([], []) = none) :=
  scheduler_yield_guard_specifications.1

private theorem deliveryCertificate_replayTape_visible : (∀ (hist : History) (i : ℕ) (hi : i < hist.2.2.length),
    replayTape hist i = hist.2.2[i]) :=
  tape_replay_specifications.2.1

private theorem deliveryCertificate_interaction_draws : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ),
    let l := (interaction P n m b T ε G dec S ω k).history.2.2
    ∀ i < l.length, l[i]? = some (ω i)) :=
  tape_replay_specifications.2.2.2.2.1

private theorem RecordedUpdatePrefix.deliveryCertificates_append : (∀ {k l : ℕ} {xs ys : List ℕ}
    (hx : RecordedUpdatePrefix k xs) (hy : RecordedUpdatePrefix l ys),
    RecordedUpdatePrefix (k+l) (xs++ys)) :=
  tape_replay_specifications.2.2.2.2.2.2.2.1

private theorem deliveryCertificate_onlineStep_liveYield : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield)
    (horizon : s.outputs.length+1 < T+1) (G' : Graph)
    (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G'),
    let h := preYieldHistory s
    let msg := S h
    onlineStep P n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with pc := s.machine.pc+1}
        work := s.work+1
        outputs := s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩]
        G := G'
        message := msg
        history := (h.1 ++ msg.1,h.2.1 ++ msg.2,h.2.2)}) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.1

private theorem deliveryCertificate_childYieldCount_preYieldHistory : (∀ {s : InteractionState}
    (h : RecordedUpdatePrefix s.outputs.length s.history.1),
    childYieldCount (preYieldHistory s) = s.outputs.length+1) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.1

private theorem deliveryCertificate_onlineStep_nonYield_fields : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    {op : OnlineInstruction} (hfetch : P[s.machine.pc]? = some op) (hny : op ≠ .yield),
    let u := onlineStep P n m b T ε G dec S ω s
    u.G = s.G ∧ u.work = s.work+1 ∧ u.outputs = s.outputs ∧
      u.message = s.message ∧ u.history.1 = s.history.1) :=
  tape_replay_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem RecordedUpdatePrefix.deliveryCertificates_snocInsert {k : ℕ} {xs : List ℕ} (hx : RecordedUpdatePrefix k xs)
    (work : ℕ) (G : Graph) (id u v : ℕ) :
    RecordedUpdatePrefix (k+1) (xs ++ frameFields work G ++ [0,id,u,v]) := by
  simpa only [List.append_nil,List.append_assoc] using
    hx.deliveryCertificates_append (RecordedUpdatePrefix.insert work G id u v RecordedUpdatePrefix.empty)

private theorem RecordedUpdatePrefix.deliveryCertificates_snocDelete {k : ℕ} {xs : List ℕ} (hx : RecordedUpdatePrefix k xs)
    (work : ℕ) (G : Graph) (id : ℕ) :
    RecordedUpdatePrefix (k+1) (xs ++ frameFields work G ++ [1,id]) := by
  simpa only [List.append_nil,List.append_assoc] using
    hx.deliveryCertificates_append (RecordedUpdatePrefix.delete work G id RecordedUpdatePrefix.empty)

private theorem RecordedUpdatePrefix.deliveryCertificates_after_liveYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (h : RecordedUpdatePrefix s.outputs.length s.history.1)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some .yield) (horizon : s.outputs.length+1 < T+1)
    (G' : Graph) (hdelivered : deliver n m b dec s.G (S (preYieldHistory s)) = some G')
    (hshape : (∃ i u v, (S (preYieldHistory s)).1 = [0,i,u,v]) ∨
      ∃ i, (S (preYieldHistory s)).1 = [1,i]) :
    let t := onlineStep P n m b T ε G dec S ω s
    RecordedUpdatePrefix t.outputs.length t.history.1 := by
  dsimp only
  rw [deliveryCertificate_onlineStep_liveYield P n m b T ε G dec S ω s hd hh hf horizon G' hdelivered]
  have hFrame : (preYieldHistory s).1 = s.history.1 ++ frameFields (s.work+1) (readOutput s.machine) := by
    simp [preYieldHistory,frameFields,List.append_assoc]
  change RecordedUpdatePrefix (s.outputs ++ [_]).length ((preYieldHistory s).1 ++ (S (preYieldHistory s)).1)
  rw [hFrame,List.length_append]
  rcases hshape with ⟨i,u,v,hm⟩ | ⟨i,hm⟩
  · rw [hm]
    exact h.deliveryCertificates_snocInsert (s.work+1) (readOutput s.machine) i u v
  · rw [hm]
    exact h.deliveryCertificates_snocDelete (s.work+1) (readOutput s.machine) i

private theorem BernsteinSlotObservation.renew
    {P : OnlineProgram} {slots decomposition piece resume n m T callback parked : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)} {history : History}
    (position : BernsteinCheckpointTime P slots n m T ε G S full (callback+1) (s,unread))
    (increase : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      childYieldCount history)
    (count : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (parked+(callback+1))).1.2 slot =
      childYieldCount history)
    (draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (parked+(callback+1))).2 slot =
      history.2.2.length)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i)
    (noDelivery : ∀ i < parked,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉ schedulerLiveEntry slots resume slot) :
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full
      slot history (parked+(callback+1)) := by
  refine ⟨count,draws,transcript,?_⟩
  intro i earlier delivered
  by_cases old : i ≤ callback
  · have mono := deliveryCertificate_schedulerMonitor_prefix_ordinal_mono slots decomposition piece P n m T ε G S full
      ({G := G} : InteractionState) (fun _ => 0) (fun _ => 0) slot
    exact ne_of_lt ((mono old).trans_lt increase)
  · let j := i-(callback+1)
    have index : i = j+(callback+1) := by dsimp [j]; omega
    have within : j < parked := by dsimp [j]; omega
    let step := bernsteinRoutedStep slots P n m T ε G S
    have physical := position.extend (ticks := j) (next := step^[j] (s,unread)) rfl
    rw [index,(deliveryCertificate_bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) physical.reached).1] at delivered
    exact (noDelivery j within delivered).elim

private theorem bernsteinObserve_first_callback
    {P : OnlineProgram} {slots decomposition piece resume n m T callback elapsed : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History}
    (before : ∀ i < callback,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1 ∉
        schedulerPauseEvent decomposition piece)
    (whereAt : let q := ((bernsteinRoutedStep slots P n m T ε G S)^[callback]
      (({G := G} : InteractionState),full)).1
      q.machine.pc = decomposition ∨ q.machine.pc = piece)
    (who : (((bernsteinRoutedStep slots P n m T ε G S)^[callback]
      (({G := G} : InteractionState),full)).1.machine.nr 1) = slot.val)
    (first : childYieldCount history = 1)
    (after : let step := bernsteinRoutedStep slots P n m T ε G S
      let start := step^[callback+1] (({G := G} : InteractionState),full)
      ∀ i < elapsed, (step^[i] start).1 ∉ schedulerPauseEvent decomposition piece)
    (noDelivery : let step := bernsteinRoutedStep slots P n m T ε G S
      let start := step^[callback+1] (({G := G} : InteractionState),full)
      ∀ i < elapsed, (step^[i] start).1 ∉ schedulerLiveEntry slots resume slot)
    (draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (elapsed+(callback+1))).2 slot =
      history.2.2.length)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i) :
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history
      (elapsed+(callback+1)) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let initial : BernsteinRoutedState slots := (({G := G} : InteractionState),full)
  let monitor := bernsteinMonitorAt P slots decomposition piece n m T ε G S full
  have origin : BernsteinCheckpointTime P slots n m T ε G S full 0 initial := ⟨rfl⟩
  have atCallback : BernsteinCheckpointTime P slots n m T ε G S full callback (step^[callback] initial) := ⟨rfl⟩
  have committed : BernsteinCheckpointTime P slots n m T ε G S full (callback+1) (step^[callback+1] initial) :=
    ⟨rfl⟩
  have zeroCount := congrFun (deliveryCertificate_bernsteinMonitor_no_callbacks (decomposition := decomposition) (piece := piece)
    origin before) slot
  have zero : (monitor callback).1.2 slot = 0 := by simpa [monitor,bernsteinMonitorAt] using zeroCount
  have count := deliveryCertificate_bernsteinMonitor_callback_step (decomposition := decomposition) (piece := piece) atCallback whereAt who
  have final := congrFun (deliveryCertificate_bernsteinMonitor_no_callbacks committed after) slot
  refine BernsteinSlotObservation.renew committed ?_ ?_ draws transcript noDelivery
  · simpa only [monitor,first,zero] using (Nat.zero_lt_succ 0)
  · exact final.trans (count.trans (by rw [show (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot = 0 from zero,first]))

private theorem bernsteinScopedVisit
    {P : OnlineProgram} {slots decomposition piece resume n m T mount returnAt ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (selected : Fin (slots+1))
    (setup : BernsteinQuiet P slots n m T ε G S start mount [decomposition,piece,resume])
    (ordered : mount ≤ returnAt) (within : returnAt ≤ ticks)
    (native : ∀ i, mount ≤ i → i < returnAt →
      schedulerActiveSlot slots ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 = selected)
    (tail : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[returnAt] start) (ticks-returnAt)
      [decomposition,piece,resume]) :
    ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) →
        schedulerActiveSlot slots q = selected := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  have quietScope {q : BernsteinRoutedState slots} {length : ℕ}
      (quiet : BernsteinQuiet P slots n m T ε G S q length [decomposition,piece,resume])
      (i : ℕ) (bound : i < length) :
      let s := (step^[i] q).1
      ¬ (s ∈ schedulerPauseEvent decomposition piece ∨ s ∈ schedulerDrawStates P ∨
        s ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots s)) := by
    intro s event
    have avoided := quiet.avoid i bound
    rcases event with pause | draw | delivered
    · change s.machine.pc = decomposition ∨ s.machine.pc = piece at pause
      exact avoided (by simp only [List.mem_cons,List.mem_singleton]; tauto)
    · exact quiet.no_draw i bound draw
    · have atResume : s.machine.pc = resume := delivered.2.2.1
      exact avoided (by change s.machine.pc ∈ [decomposition,piece,resume]; simp [atResume])
  intro i before q event
  by_cases early : i < mount
  · exact (quietScope setup i early event).elim
  · by_cases inside : i < returnAt
    · exact native i (by omega) inside
    · let j := i-returnAt
      have split : i = j+returnAt := by dsimp [j]; omega
      have range : j < ticks-returnAt := by dsimp [j]; omega
      have same : step^[i] start = step^[j] (step^[returnAt] start) := by
        conv_lhs => rw [split,Function.iterate_add_apply]
      change (step^[i] start).1 ∈ schedulerPauseEvent decomposition piece ∨
        (step^[i] start).1 ∈ schedulerDrawStates P ∨
        (step^[i] start).1 ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots (step^[i] start).1) at event
      rw [same] at event
      exact (quietScope tail j range event).elim

private theorem bernsteinMonitor_advance_counter
    {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {after : InteractionState} {counts : Fin (slots+1) → ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (receipt : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2
      counter^[ticks] (s,seen) = (after,counts)) :
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).2 = counts := by
  let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
  let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
    (monitorScheduler slots decomposition piece advance) full
  let current := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
  have physical := (deliveryCertificate_bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) position.reached).1
  have currentState : current = ((s,current.1.2),current.2) := Prod.ext (Prod.ext physical rfl) rfl
  have projected := deliveryCertificate_schedulerMonitor_physical slots decomposition piece P n m T ε G S full
    s current.1.2 current.2 ticks
  dsimp only at projected receipt
  rw [receipt] at projected
  have result := congrArg Prod.snd projected
  change (monitor^[ticks] ((s,current.1.2),current.2)).2 = counts at result
  rw [← currentState] at result
  simpa only [current,bernsteinMonitorAt,Function.iterate_add_apply] using result

private theorem bernsteinParkedTape
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield) :
    let current := interaction P n m 0 T ε G decremental strategy tape tick
    let paused := pausedYield P n m 0 T ε G decremental tape current
    ∀ i < paused.history.2.2.length, tape i = replayTape paused.history i := by
  dsimp only
  intro i bound
  let current := interaction P n m 0 T ε G decremental strategy tape tick
  have recorded :
      (pausedYield P n m 0 T ε G decremental tape current).history.2.2 = current.history.2.2 := by
    exact (deliveryCertificate_pausedYield_visible_frame (ω := tape) active live atYield).2.2.2.2
  have inside : i < current.history.2.2.length := by rwa [recorded] at bound
  have value := deliveryCertificate_interaction_draws P n m 0 T ε G decremental strategy tape tick i inside
  rw [deliveryCertificate_replayTape_visible _ i bound]
  have equiv : (pausedYield P n m 0 T ε G decremental tape current).history.2.2[i]? = some (tape i) := by
    rw [recorded]
    exact value
  rwa [List.getElem?_eq_getElem bound,Option.some.injEq,eq_comm] at equiv

private theorem bernsteinLiveRecordedPrefix
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (ticks : ℕ) :
    let s := interaction P n m 0 T ε G decremental strategy tape ticks
    s.done = false → s.machine.halted = false → RecordedUpdatePrefix s.outputs.length s.history.1 := by
  dsimp only
  induction ticks with
  | zero =>
    intro _ _
    exact RecordedUpdatePrefix.empty
  | succ ticks ih =>
    let prior := interaction P n m 0 T ε G decremental strategy tape ticks
    let advance := onlineStep P n m 0 T ε G decremental strategy tape
    rw [show interaction P n m 0 T ε G decremental strategy tape (ticks+1) =
        advance prior by simp only [interaction,Function.iterate_succ_apply',advance,prior]]
    intro running live
    have enabled : prior.done = false ∧ prior.machine.halted = false := by
      by_cases stopped : prior.done = true ∨ prior.machine.halted = true
      · have same : advance prior = prior := by simp [advance,onlineStep,stopped]
        rw [same] at running live
        simp [running,live] at stopped
      · exact ⟨Bool.eq_false_of_not_eq_true (fun h => stopped (Or.inl h)),
          Bool.eq_false_of_not_eq_true (fun h => stopped (Or.inr h))⟩
    have previous := ih enabled.1 enabled.2
    cases fetch : P[prior.machine.pc]? with
    | none => simpa [advance,onlineStep,enabled.1,enabled.2,fetch] using previous
    | some instruction =>
      by_cases isYield : instruction = .yield
      · subst instruction
        have within : prior.outputs.length+1 < T+1 := by
          by_contra! ended
          simp [advance,onlineStep,enabled.1,enabled.2,fetch,ended] at running
        have accepted : ∃ newGraph,
            deliver n m 0 decremental prior.G (strategy (preYieldHistory prior)) = some newGraph := by
          cases reply : deliver n m 0 decremental prior.G (strategy (preYieldHistory prior)) with
          | none =>
            have rawReply := reply
            unfold preYieldHistory at rawReply
            have bad : (onlineStep P n m 0 T ε G decremental strategy tape prior).done = true := by
              simp only [onlineStep,enabled.1,enabled.2,Bool.false_eq_true,or_self,if_false,fetch,
                List.length_append,List.length_singleton,if_neg (not_le.mpr within),rawReply]
            change (advance prior).done = true at bad
            rw [running] at bad
            contradiction
          | some graph => exact ⟨graph,rfl⟩
        obtain ⟨newGraph,reply⟩ := accepted
        have shape : (∃ i u v, (strategy (preYieldHistory prior)).1 = [0,i,u,v]) ∨
            ∃ i, (strategy (preYieldHistory prior)).1 = [1,i] := by
          generalize message : strategy (preYieldHistory prior) = msg at reply ⊢
          unfold deliver at reply
          split at reply
          · exact Or.inl ⟨_,_,_,rfl⟩
          · exact Or.inr ⟨_,rfl⟩
          · contradiction
        exact RecordedUpdatePrefix.deliveryCertificates_after_liveYield P n m 0 T ε G decremental strategy tape prior previous
          enabled.1 enabled.2 fetch within newGraph reply shape
      · have unchanged := deliveryCertificate_onlineStep_nonYield_fields P n m 0 T ε G decremental strategy tape prior
          enabled.1 enabled.2 fetch isYield
        have outputs : (advance prior).outputs = prior.outputs := unchanged.2.2.1
        have history : (advance prior).history.1 = prior.history.1 := unchanged.2.2.2.2
        rw [outputs,history]
        exact previous

private theorem bernsteinParked_ordinal
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield) :
    let native := interaction P n m 0 T ε G decremental strategy tape tick
    let parked := pausedYield P n m 0 T ε G decremental tape native
    childYieldCount parked.history = parked.outputs.length := by
  have wellFormed := bernsteinLiveRecordedPrefix P n m T ε G decremental strategy tape tick active live
  have counted := deliveryCertificate_childYieldCount_preYieldHistory wellFormed
  let native := interaction P n m 0 T ε G decremental strategy tape tick
  let parked := pausedYield P n m 0 T ε G decremental tape native
  change childYieldCount parked.history = parked.outputs.length
  have history : parked.history = preYieldHistory native := by
    simp [parked,native,pausedYield,onlineStep,active,live,atYield,deliveryCertificate_deliver_empty_message,preYieldHistory]
  have outputs := (deliveryCertificate_pausedYield_visible_frame (ω := tape) (n := n) (m := m) (b := 0)
    (T := T) (ε := ε) (G := G) (dec := decremental) active live atYield).1
  rw [history,show parked.outputs = _ from outputs,List.length_append,List.length_singleton]
  exact counted

private theorem bernsteinFirstParked_ordinal
    (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield)
    (one : (pausedYield P n m 0 T ε G decremental tape
      (interaction P n m 0 T ε G decremental strategy tape tick)).outputs.length = 1) :
    childYieldCount (pausedYield P n m 0 T ε G decremental tape
      (interaction P n m 0 T ε G decremental strategy tape tick)).history = 1 :=
  (bernsteinParked_ordinal P n m T ε G decremental strategy tape tick active live atYield).trans one

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_delivery_certificate_specifications :
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T callback parked : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)} {history : History}
    (position : BernsteinCheckpointTime P slots n m T ε G S full (callback+1) (s,unread))
    (increase : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      childYieldCount history)
    (count : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (parked+(callback+1))).1.2 slot =
      childYieldCount history)
    (draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (parked+(callback+1))).2 slot =
      history.2.2.length)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i)
    (noDelivery : ∀ i < parked,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉ schedulerLiveEntry slots resume slot),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full
      slot history (parked+(callback+1))) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T callback elapsed : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History}
    (before : ∀ i < callback,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1 ∉
        schedulerPauseEvent decomposition piece)
    (whereAt : let q := ((bernsteinRoutedStep slots P n m T ε G S)^[callback]
      (({G := G} : InteractionState),full)).1
      q.machine.pc = decomposition ∨ q.machine.pc = piece)
    (who : (((bernsteinRoutedStep slots P n m T ε G S)^[callback]
      (({G := G} : InteractionState),full)).1.machine.nr 1) = slot.val)
    (first : childYieldCount history = 1)
    (after : let step := bernsteinRoutedStep slots P n m T ε G S
      let start := step^[callback+1] (({G := G} : InteractionState),full)
      ∀ i < elapsed, (step^[i] start).1 ∉ schedulerPauseEvent decomposition piece)
    (noDelivery : let step := bernsteinRoutedStep slots P n m T ε G S
      let start := step^[callback+1] (({G := G} : InteractionState),full)
      ∀ i < elapsed, (step^[i] start).1 ∉ schedulerLiveEntry slots resume slot)
    (draws : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (elapsed+(callback+1))).2 slot =
      history.2.2.length)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i),
    BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history
      (elapsed+(callback+1))) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T mount returnAt ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (selected : Fin (slots+1))
    (setup : BernsteinQuiet P slots n m T ε G S start mount [decomposition,piece,resume])
    (ordered : mount ≤ returnAt) (within : returnAt ≤ ticks)
    (native : ∀ i, mount ≤ i → i < returnAt →
      schedulerActiveSlot slots ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1 = selected)
    (tail : BernsteinQuiet P slots n m T ε G S
      ((bernsteinRoutedStep slots P n m T ε G S)^[returnAt] start) (ticks-returnAt)
      [decomposition,piece,resume]),
    ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) →
        schedulerActiveSlot slots q = selected) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {after : InteractionState} {counts : Fin (slots+1) → ℕ}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (receipt : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2
      counter^[ticks] (s,seen) = (after,counts)),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).2 = counts) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let current := interaction P n m 0 T ε G decremental strategy tape tick
    let paused := pausedYield P n m 0 T ε G decremental tape current
    ∀ i < paused.history.2.2.length, tape i = replayTape paused.history i) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (ticks : ℕ),
    let s := interaction P n m 0 T ε G decremental strategy tape ticks
    s.done = false → s.machine.halted = false → RecordedUpdatePrefix s.outputs.length s.history.1) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let native := interaction P n m 0 T ε G decremental strategy tape tick
    let parked := pausedYield P n m 0 T ε G decremental tape native
    childYieldCount parked.history = parked.outputs.length) ∧
  (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield)
    (one : (pausedYield P n m 0 T ε G decremental tape
      (interaction P n m 0 T ε G decremental strategy tape tick)).outputs.length = 1),
    childYieldCount (pausedYield P n m 0 T ε G decremental tape
      (interaction P n m 0 T ε G decremental strategy tape tick)).history = 1) :=
  ⟨@BernsteinSlotObservation.renew,
    @bernsteinObserve_first_callback,
    @bernsteinScopedVisit,
    @bernsteinMonitor_advance_counter,
    @bernsteinParkedTape,
    @bernsteinLiveRecordedPrefix,
    @bernsteinParked_ordinal,
    @bernsteinFirstParked_ordinal⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1 bundle_u2 bundle_u3 bundle_u4









private theorem ledgerObservation_bernstein_no_draw_prefix : (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {ticks : ℕ}
    (closed : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ledgerObservation_schedulerRouted_of_no_draw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem BernsteinQuiet.of_raw
    {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {q : InteractionState} {unread : Fin (slots+1) → BucketTape} {forbidden : List ℕ}
    (ω : BucketTape)
    (draws : ((onlineStep P n m 0 T ε G false S ω)^[ticks] q).history.2.2 = q.history.2.2)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉ forbidden) :
    BernsteinQuiet P slots n m T ε G S (q,unread) ticks forbidden := by
  have «prefix» := ledgerObservation_bernstein_no_draw_prefix P n m T ε G S ω q draws
  have physical (i : ℕ) (bound : i ≤ ticks) :
      (bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread) =
        ((onlineStep P n m 0 T ε G false S ω)^[i] q,unread) :=
    ledgerObservation_schedulerRouted_of_no_draw slots P n m T ε G S q unread ω i («prefix» i bound)
  constructor
  · intro i bound
    rw [physical i bound]
    exact ⟨rfl,«prefix» i bound⟩
  · intro i bound
    rw [physical i bound.le]
    exact window i bound

private theorem BernsteinLedgerObservation.administrative_at
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    {next : SchedulerLiveLedger regs after r.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survivors : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]) :
    ∃ later : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r next unread,
      later.time = ticks+observed.time := by
  have raw : ((onlineStep P n m 0 T ε G false S ω)^[ticks] q).history.2.2 = q.history.2.2 :=
    (congrArg (fun u : InteractionState => u.history.2.2) run).symm.trans draws
  have quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume] :=
    BernsteinQuiet.of_raw ω raw window
  have routed : (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread) = (r,unread) := by
    rw [run]
    exact ledgerObservation_schedulerRouted_of_no_draw slots P n m T ε G S q unread ω ticks raw
  refine ⟨⟨ticks+observed.time,observed.position.extend routed,?_,?_⟩,rfl⟩
  · intro b member
    obtain ⟨prior,slotEq,pauseEq⟩ := survivors b member
    obtain ⟨slot,slotIs,certificate⟩ := observed.live b prior
    exact ⟨slot,slotIs.trans slotEq.symm,by
      rw [pauseEq]
      exact certificate.administrative observed.position quiet⟩
  · intro slot available
    exact (observed.fresh slot (allocation.trans available)).administrative observed.position quiet

private theorem BernsteinLedgerObservation.administrative
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    {next : SchedulerLiveLedger regs after r.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survivors : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]) :
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r next unread) := by
  obtain ⟨continued,_⟩ := observed.administrative_at ω run draws allocation survivors window
  exact ⟨continued⟩

private theorem BernsteinPublicObservations.administrative
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine} {next : SchedulerLiveLedger regs after r.machine}
    {root : Fin (slots+1)} {history : History}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full q old unread root history)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survive : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]) :
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full r next unread root history := by
  obtain ⟨children,parked⟩ := observed
  obtain ⟨carried,time⟩ := children.administrative_at ω run draws allocation survive window
  have quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume] := by
    apply BernsteinQuiet.of_raw ω _ window
    rwa [← run]
  exact ⟨carried,time.symm ▸ parked.administrative children.position quiet⟩

private theorem BernsteinLedgerObservation.empty
    {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {q : InteractionState}
    {ledger : SchedulerLiveLedger regs [] q.machine}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (q,unread))
    (fresh : ∀ slot : Fin (slots+1), q.machine.nr 59 ≤ slot.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot ([],[],[]) time) :
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q ledger unread) :=
  ⟨⟨time,position,fun _ member => (List.not_mem_nil member).elim,fresh⟩⟩

private theorem BernsteinLedgerObservation.boot_at
    {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)}
    (ledger : SchedulerLiveLedger regs []
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine)
    (allocated : 2 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine.nr 59)
    (rootOnly : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → q.machine.nr 1 ≤ 1) :
    let state := (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)
    ∃ initial : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full state.1 ledger state.2,
      initial.time = time := by
  dsimp only
  refine ⟨⟨time,⟨rfl⟩,fun _ member => (List.not_mem_nil member).elim,?_⟩,rfl⟩
  intro slot unused
  have slotLower : 2 ≤ slot.val := allocated.trans unused
  have different (q : InteractionState) (root : q.machine.nr 1 ≤ 1) :
      schedulerActiveSlot slots q ≠ slot := by
    intro same
    have value := congrArg Fin.val same
    unfold schedulerActiveSlot at value
    split at value <;> simp_all only [Fin.val_zero] <;> omega
  have begin : BernsteinCheckpointTime P slots n m T ε G S full 0 (({G := G} : InteractionState),full) :=
    ⟨rfl⟩
  have empty := BernsteinSlotObservation.at_start P slots decomposition piece resume n m T ε G S full slot
  simpa only [Nat.add_zero] using empty.advance_other begin (ticks := time)
    (fun i bound event => different _ (rootOnly i bound (event.elim Or.inl (fun draw => Or.inr (Or.inl draw)))))
    (by
      intro i bound delivered
      exact different _ (rootOnly i bound (Or.inr (Or.inr
        ⟨delivered.1,delivered.2.1,delivered.2.2.1,rfl⟩))) delivered.2.2.2)

private theorem BernsteinLedgerObservation.boot
    {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)}
    (ledger : SchedulerLiveLedger regs []
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine)
    (allocated : 2 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine.nr 59)
    (rootOnly : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → q.machine.nr 1 ≤ 1) :
    let state := (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full state.1 ledger state.2) := by
  obtain ⟨initial,_⟩ := BernsteinLedgerObservation.boot_at ledger allocated rootOnly
  exact ⟨initial⟩

private theorem BernsteinLedgerObservation.private_step_at
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (selected : Fin (slots+1))
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ selected.val →
      ∃ a ∈ before, next.slot b.start.key = old.slot a.start.key ∧
        (next.paused b.start.key).history = (old.paused a.start.key).history)
    (updated : ∀ b ∈ after, next.slot b.start.key = selected.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full selected
        (next.paused b.start.key).history (ticks+observed.time))
    (allocation : q.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (allocated : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (onlySelected : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = selected) :
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    ∃ later : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2,
      later.time = ticks+observed.time := by
  dsimp only
  have forward (slot : Fin (slots+1)) (different : slot ≠ selected) (history : History)
      (known : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history observed.time) :
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history
        (ticks+observed.time) := by
    apply known.advance_other observed.position
    · intro i bound
      dsimp only
      intro event same
      exact different (same.symm.trans (onlySelected i bound (event.elim Or.inl (fun draw => Or.inr (Or.inl draw)))))
    · intro i bound entry
      have active := entry.2.2.2
      apply different
      exact active.symm.trans (onlySelected i bound (Or.inr (Or.inr
        ⟨entry.1,entry.2.1,entry.2.2.1,rfl⟩)))
  refine ⟨⟨ticks+observed.time,observed.position.extend rfl,?_,?_⟩,rfl⟩
  · intro b member
    by_cases same : next.slot b.start.key = selected.val
    · exact ⟨selected,same.symm,updated b member same⟩
    · obtain ⟨a,was,slotEq,historyEq⟩ := survivors b member same
      obtain ⟨slot,value,prior⟩ := observed.live a was
      have different : slot ≠ selected := by
        intro eq
        apply same
        rw [slotEq,← value,eq]
      exact ⟨slot,value.trans slotEq.symm,by rw [historyEq]; exact forward slot different _ prior⟩
  · intro slot unused
    have different : slot ≠ selected := by
      intro eq
      rw [eq] at unused
      omega
    exact forward slot different _ (observed.fresh slot (allocation.trans unused))

private theorem BernsteinLedgerObservation.private_step
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (selected : Fin (slots+1))
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ selected.val →
      ∃ a ∈ before, next.slot b.start.key = old.slot a.start.key ∧
        (next.paused b.start.key).history = (old.paused a.start.key).history)
    (updated : ∀ b ∈ after, next.slot b.start.key = selected.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full selected
        (next.paused b.start.key).history (ticks+observed.time))
    (allocation : q.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (allocated : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (onlySelected : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = selected) :
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2) := by
  obtain ⟨continued,_⟩ := observed.private_step_at selected next survivors updated allocation allocated onlySelected
  exact ⟨continued⟩

private theorem BernsteinLedgerObservation.root_step
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (root : Fin (slots+1)) (rootSlot : root.val = 1)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      (next.paused b.start.key).history = (old.paused b.start.key).history)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (rootAllocated : 1 < q.machine.nr 59)
    (onlyRoot : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = root) :
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2) := by
  apply observed.private_step root next _ _ allocation.symm.le
    (by rw [allocation,rootSlot]; exact rootAllocated) onlyRoot
  · intro b member _
    exact ⟨b,member,(survive b member).1,(survive b member).2⟩
  · intro b member equal
    have slots := (next.allocated b member).1
    rw [equal,rootSlot] at slots
    omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_ledger_observation_specifications :
  (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {q : InteractionState} {unread : Fin (slots+1) → BucketTape} {forbidden : List ℕ}
    (ω : BucketTape)
    (draws : ((onlineStep P n m 0 T ε G false S ω)^[ticks] q).history.2.2 = q.history.2.2)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉ forbidden),
    BernsteinQuiet P slots n m T ε G S (q,unread) ticks forbidden) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    {next : SchedulerLiveLedger regs after r.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survivors : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]),
    ∃ later : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r next unread,
      later.time = ticks+observed.time) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    {next : SchedulerLiveLedger regs after r.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survivors : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]),
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r next unread)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q r : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine} {next : SchedulerLiveLedger regs after r.machine}
    {root : Fin (slots+1)} {history : History}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full q old unread root history)
    (ω : BucketTape)
    (run : r = (onlineStep P n m 0 T ε G false S ω)^[ticks] q)
    (draws : r.history.2.2 = q.history.2.2)
    (allocation : q.machine.nr 59 ≤ r.machine.nr 59)
    (survive : ∀ b ∈ after, b ∈ before ∧ next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (window : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc ∉
      [decomposition,piece,resume]),
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full r next unread root history) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {q : InteractionState}
    {ledger : SchedulerLiveLedger regs [] q.machine}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (q,unread))
    (fresh : ∀ slot : Fin (slots+1), q.machine.nr 59 ≤ slot.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot ([],[],[]) time),
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q ledger unread)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)}
    (ledger : SchedulerLiveLedger regs []
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine)
    (allocated : 2 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine.nr 59)
    (rootOnly : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → q.machine.nr 1 ≤ 1),
    let state := (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)
    ∃ initial : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full state.1 ledger state.2,
      initial.time = time) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)}
    (ledger : SchedulerLiveLedger regs []
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine)
    (allocated : 2 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine.nr 59)
    (rootOnly : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      (q ∈ schedulerPauseEvent decomposition piece ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → q.machine.nr 1 ≤ 1),
    let state := (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full state.1 ledger state.2)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (selected : Fin (slots+1))
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ selected.val →
      ∃ a ∈ before, next.slot b.start.key = old.slot a.start.key ∧
        (next.paused b.start.key).history = (old.paused a.start.key).history)
    (updated : ∀ b ∈ after, next.slot b.start.key = selected.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full selected
        (next.paused b.start.key).history (ticks+observed.time))
    (allocation : q.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (allocated : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (onlySelected : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = selected),
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    ∃ later : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2,
      later.time = ticks+observed.time) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (selected : Fin (slots+1))
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ selected.val →
      ∃ a ∈ before, next.slot b.start.key = old.slot a.start.key ∧
        (next.paused b.start.key).history = (old.paused a.start.key).history)
    (updated : ∀ b ∈ after, next.slot b.start.key = selected.val →
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full selected
        (next.paused b.start.key).history (ticks+observed.time))
    (allocation : q.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (allocated : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59)
    (onlySelected : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = selected),
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2)) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (root : Fin (slots+1)) (rootSlot : root.val = 1)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      (next.paused b.start.key).history = (old.paused b.start.key).history)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (rootAllocated : 1 < q.machine.nr 59)
    (onlyRoot : ∀ i < ticks,
      let q' := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (q,unread)).1
      (q' ∈ schedulerPauseEvent decomposition piece ∨ q' ∈ schedulerDrawStates P ∨
        q' ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q')) →
        schedulerActiveSlot slots q' = root),
    let r := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    Nonempty (BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full r.1 next r.2)) :=
  ⟨@BernsteinQuiet.of_raw,
    @BernsteinLedgerObservation.administrative_at,
    @BernsteinLedgerObservation.administrative,
    @BernsteinPublicObservations.administrative,
    @BernsteinLedgerObservation.empty,
    @BernsteinLedgerObservation.boot_at,
    @BernsteinLedgerObservation.boot,
    @BernsteinLedgerObservation.private_step_at,
    @BernsteinLedgerObservation.private_step,
    @BernsteinLedgerObservation.root_step⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

private theorem SchedulerLiveLedger.visible : (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s),
    (readOutput s).Perm
      (batches.flatMap fun b => contractPiece b.checkpoint (readOutput (live.paused b.start.key).machine))) :=
  scheduler_ledger_invariant_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ChildCheckpoint.guarantees_of_size : (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η A : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (hSize : sizeBudget B p.parent.length v.capacity η ≤ A*p.parent.length),
    ReweightedSubgraph p.parent.length p.live H ∧
    opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤
      η*initialMaxDegree p.parent.length p.birth ∧
      (H.length : ℝ) ≤ A*p.parent.length) :=
  scheduler_child_checkpoint_specifications.2.2.2.2.2.2.1



private theorem schedulerPublishCode_snapshot : (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (resume n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false),
    let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
    let t := onlineStep P n m 0 T ε G false S ω s
    t.outputs = s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] ∧
    t.work = s.work+1 ∧ t.history.2.2 = s.history.2.2) :=
  scheduler_public_update_specifications.2.1

private theorem schedulerPublishCode_postState : (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (resume n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (running : s.done = false) (live : s.machine.halted = false),
    let P := pre ++ schedulerPublishCode pre.length resume regs ++ post
    let t := onlineStep P n m 0 T ε G false S ω s
    let reply := S (pausedYield P n m 0 T ε G false ω s).history
    t.machine = {s.machine with pc := pre.length+1} ∧
      (t.done = false → t.message = reply ∧ deliver n m 0 false s.G reply = some t.G)) :=
  scheduler_public_update_specifications.2.2.1

private theorem publication_sum_sublist {X Y : Graph} (h : X.Sublist Y)
    (f : Edge → ℝ) (positive : ∀ e ∈ Y, 0 ≤ f e) :
    (X.map f).sum ≤ (Y.map f).sum := by
  induction h with
  | slnil => exact le_rfl
  | cons e _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (ih fun x hx => positive x (List.mem_cons_of_mem _ hx)).trans
      (le_add_of_nonneg_left (positive e (by simp)))
  | cons_cons e _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (le_refl (f e)) (ih fun x hx => positive x (List.mem_cons_of_mem _ hx))

private theorem publication_degree_le {n : ℕ} {G H : Graph} (unit : UnweightedInput G)
    (sublist : H.Sublist G) (v : Fin n) : degree n H v ≤ initialMaxDegree n G := by
  have pointwise : degree n H v ≤ degree n G v := by
    unfold degree SpectralSparsify.Sampling.wDegree
    apply Finset.sum_le_sum
    intro u _
    unfold pairWeights
    apply publication_sum_sublist sublist
    intro e he
    split <;> simp [unit e he]
  have member : degree n G v ∈ List.ofFn (degree n G) := List.mem_ofFn.mpr ⟨v,rfl⟩
  have seed_le (xs : List ℝ) (a : ℝ) : a ≤ xs.foldl max a := by
    induction xs generalizing a with
    | nil => exact le_rfl
    | cons x xs ih => exact (le_max_left a x).trans (ih _)
  have member_le (xs : List ℝ) (a x : ℝ) (hx : x ∈ xs) : x ≤ xs.foldl max a := by
    induction xs generalizing a with
    | nil => simp at hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with equal | tail
      · subst x
        exact (le_max_right a y).trans (seed_le ys _)
      · exact ih _ tail
  exact pointwise.trans (member_le _ 0 _ member)

private theorem initialMaxDegree_mono_unweighted {n : ℕ} {G H : Graph}
    (_valid : ValidGraph n G) (unit : UnweightedInput G) (sublist : H.Sublist G) :
    initialMaxDegree n H ≤ initialMaxDegree n G := by
  have zero : 0 ≤ initialMaxDegree n G := by
    unfold initialMaxDegree
    generalize List.ofFn (degree n G) = degrees
    have bound (xs : List ℝ) (a : ℝ) (ha : 0 ≤ a) : 0 ≤ xs.foldl max a := by
      induction xs generalizing a with
      | nil => exact ha
      | cons x rest ih => exact ih _ (ha.trans (le_max_left _ _))
    exact bound degrees 0 le_rfl
  have fold (xs : List ℝ) (a : ℝ) (bound : a ≤ initialMaxDegree n G)
      (degrees : ∀ x ∈ xs, x ≤ initialMaxDegree n G) : xs.foldl max a ≤ initialMaxDegree n G := by
    induction xs generalizing a with
    | nil => exact bound
    | cons x rest ih =>
      exact ih _ (max_le bound (degrees x (by simp))) (fun y hy => degrees y (List.mem_cons_of_mem _ hy))
  change (List.ofFn (degree n H)).foldl max 0 ≤ initialMaxDegree n G
  apply fold _ 0 zero
  intro d member
  obtain ⟨v,rfl⟩ := List.mem_ofFn.mp member
  exact publication_degree_le unit sublist v

private theorem SamplerMatchesPiece.checkpoint_guarantees {P : OnlineProgram} {B : ResourceBounds} {maxBirth : ℕ}
    {η A : ℝ} {p q : PieceBatch} {H : Graph} (relation : SamplerMatchesPiece p q)
    (certificate : ChildCheckpoint P B maxBirth η q.checkpoint H) (nonnegative : 0 ≤ η)
    (valid : ValidGraph p.checkpoint.parent.length p.checkpoint.birth) (unit : UnweightedInput p.checkpoint.birth)
    (bound : sizeBudget B q.checkpoint.parent.length certificate.capacity η ≤ A*q.checkpoint.parent.length) :
    ReweightedSubgraph p.checkpoint.parent.length p.checkpoint.live H ∧
    opNorm (laplacian p.checkpoint.parent.length H-laplacian p.checkpoint.parent.length p.checkpoint.live) ≤
      η*initialMaxDegree p.checkpoint.parent.length p.checkpoint.birth ∧
    (H.length : ℝ) ≤ A*p.checkpoint.parent.length := by
  obtain ⟨sub,accuracy,size⟩ := certificate.guarantees_of_size bound
  rw [relation.parent,relation.live] at sub accuracy
  rw [relation.parent] at size
  exact ⟨sub,accuracy.trans (mul_le_mul_of_nonneg_left (initialMaxDegree_mono_unweighted valid unit relation.birth) nonnegative),size⟩

private theorem SamplerMatchesPiece.find_sampler {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) {b : PieceBatch} (member : b ∈ pieces) :
    ∃ q ∈ samplers, SamplerMatchesPiece b q := by
  induction matched with
  | nil => simp at member
  | @cons p q ps qs hpq ht ih =>
    rcases List.mem_cons.mp member with rfl | inside
    · exact ⟨q,by simp,hpq⟩
    · obtain ⟨a,ha,map⟩ := ih inside
      exact ⟨a,List.mem_cons_of_mem _ ha,map⟩

private theorem SamplerMatchesPiece.contract_outputs {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (output : ℕ → Graph) :
    (samplers.flatMap fun b => contractPiece b.checkpoint (output b.start.key)) =
      (pieces.flatMap fun b => contractPiece b.checkpoint (output b.start.key)) := by
  induction matched with
  | nil => rfl
  | @cons p q ps qs both tail ih =>
    rw [List.flatMap_cons,List.flatMap_cons,ih,both.key]
    congr 1
    unfold contractPiece
    rw [both.parent]

private def DenseFrameAssembly.ofRebasedCheckpoints (P : OnlineProgram) (B : ResourceBounds)
    (C φ ε A : ℝ) (n m maxBirth : ℕ) (frame : Snapshot)
    (pieces samplers : List PieceBatch) (output : ℕ → Graph)
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (ηnonneg : 0 ≤ ε*φ^5/(2*C^2)) (valid : ValidGraph n frame.G)
    (decomp : ValidDecomposition C φ n m frame.G (pieces.map PieceBatch.checkpoint))
    (packed : frame.H.Perm (samplers.flatMap fun b => contractPiece b.checkpoint (output b.start.key)))
    (child : ∀ b ∈ samplers, Nonempty (ChildCheckpoint P B maxBirth (ε*φ^5/(2*C^2))
      b.checkpoint (output b.start.key)))
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels) :
    DenseFrameAssembly C φ ε A n m frame := by
  refine ⟨pieces,(fun b => output b.start.key),valid,decomp,?_,?_⟩
  · rwa [← (SamplerMatchesPiece.contract_outputs matched output)]
  · intro b member
    obtain ⟨q,hq,relation⟩ := SamplerMatchesPiece.find_sampler matched member
    rcases child q hq with ⟨checkpoint⟩
    have agrees := decomp.2.2.2.2 b.checkpoint (List.mem_map.mpr ⟨b,member,rfl⟩)
    have guarantee := relation.checkpoint_guarantees checkpoint ηnonneg agrees.2.2.1 agrees.2.2.2.2.1
      (uniform _ _ checkpoint.capacity_le)
    simpa only [relation.key] using guarantee

private theorem schedulerPublish_rebased_assembly (P pre post child : OnlineProgram)
    (regs : List (Bool × ℕ)) (resume slots n m T maxBirth : ℕ) (C φ ε A : ℝ)
    (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (pieces samplers : List PieceBatch)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (ledger : SchedulerLiveLedger regs samplers s.machine)
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (ηnonneg : 0 ≤ ε*φ^5/(2*C^2))
    (valid : ValidGraph n s.G) (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (latest : ∀ b ∈ samplers, Nonempty (ChildCheckpoint child B maxBirth (ε*φ^5/(2*C^2)) b.checkpoint
      (readOutput (ledger.paused b.start.key).machine)))
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels) :
    let frame : Snapshot := ⟨s.G,readOutput s.machine,s.work+1⟩
    let x := bernsteinRoutedStep slots P n m T ε G S (s,tapes)
    x.1.outputs = s.outputs ++ [frame] ∧ x.1.work = s.work+1 ∧ x.2 = tapes ∧
      Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      x.1.machine = {s.machine with pc := pre.length+1} ∧
      (x.1.done = false → deliver n m 0 false s.G x.1.message = some x.1.G) := by
  let frame : Snapshot := ⟨s.G,readOutput s.machine,s.work+1⟩
  have snapshot := schedulerPublishCode_snapshot pre post regs resume n m T ε G S ω s pc running live
  have delivery := schedulerPublishCode_postState pre post regs resume n m T ε G S ω s pc running live
  dsimp only at snapshot delivery
  rw [← layout] at snapshot delivery
  have routed := schedulerRouted_of_no_draw slots P n m T ε G S s tapes ω 1
    (by simpa only [Function.iterate_one] using snapshot.2.2)
  simp only [Function.iterate_one] at routed
  change bernsteinRoutedStep slots P n m T ε G S (s,tapes) = _ at routed
  dsimp only
  rw [routed]
  have assembly : DenseFrameAssembly C φ ε A n m frame :=
    DenseFrameAssembly.ofRebasedCheckpoints child B C φ ε A n m maxBirth frame pieces samplers
      (fun key => readOutput (ledger.paused key).machine) matched ηnonneg valid decomposition ledger.visible latest uniform
  refine ⟨snapshot.1,snapshot.2.1,rfl,⟨assembly⟩,delivery.1,?_⟩
  intro h
  obtain ⟨message,valid⟩ := delivery.2 h
  rwa [message]

private theorem BernsteinPublishReady.publish {P pre post child : OnlineProgram} {regs : List (Bool × ℕ)}
    {C φ ε A : ℝ} {B : ResourceBounds} {n m resume maxBirth slots T : ℕ}
    {G : Graph} {S : Strategy} {s : InteractionState} {tapes : Fin (slots+1) → BucketTape}
    (ω : BucketTape) (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (ready : BernsteinPublishReady pre child regs C φ ε A B n m maxBirth s) :
    let frame := publicationSnapshot s
    let next := bernsteinRoutedStep slots P n m T ε G S (s,tapes)
    next.1.outputs = s.outputs++[frame] ∧ next.2 = tapes ∧
      BernsteinAfterPublication pre n m frame next.1 ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      next.1.machine = {s.machine with pc := pre.length+1} ∧ next.1.work = s.work+1 := by
  obtain ⟨outputs,work,streams,assembly,machine,delivery⟩ :=
    schedulerPublish_rebased_assembly P pre post child regs resume slots n m T maxBirth C φ ε A B G S ω
      s tapes ready.pieces ready.samplers layout ready.pc ready.live ready.running ready.ledger ready.related
      nonnegative ready.valid ready.decomposition ready.checkpoint ready.uniformSize
  exact ⟨outputs,streams,⟨by rw [machine]; exact ready.live,by rw [machine],ready.valid,
    ready.capacity,ready.unit,delivery⟩,assembly,machine,work⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

private theorem AdaptiveRefresh.Main.Reduction.scheduler_certified_publication_specifications :
  (∀ (P pre post child : OnlineProgram)
    (regs : List (Bool × ℕ)) (resume slots n m T maxBirth : ℕ) (C φ ε A : ℝ)
    (B : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape) (pieces samplers : List PieceBatch)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (ledger : SchedulerLiveLedger regs samplers s.machine)
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers)
    (ηnonneg : 0 ≤ ε*φ^5/(2*C^2))
    (valid : ValidGraph n s.G) (decomposition : ValidDecomposition C φ n m s.G (pieces.map PieceBatch.checkpoint))
    (latest : ∀ b ∈ samplers, Nonempty (ChildCheckpoint child B maxBirth (ε*φ^5/(2*C^2)) b.checkpoint
      (readOutput (ledger.paused b.start.key).machine)))
    (uniform : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels),
    let frame : Snapshot := ⟨s.G,readOutput s.machine,s.work+1⟩
    let x := bernsteinRoutedStep slots P n m T ε G S (s,tapes)
    x.1.outputs = s.outputs ++ [frame] ∧ x.1.work = s.work+1 ∧ x.2 = tapes ∧
      Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      x.1.machine = {s.machine with pc := pre.length+1} ∧
      (x.1.done = false → deliver n m 0 false s.G x.1.message = some x.1.G)) ∧
  (∀ {P pre post child : OnlineProgram} {regs : List (Bool × ℕ)}
    {C φ ε A : ℝ} {B : ResourceBounds} {n m resume maxBirth slots T : ℕ}
    {G : Graph} {S : Strategy} {s : InteractionState} {tapes : Fin (slots+1) → BucketTape}
    (ω : BucketTape) (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (ready : BernsteinPublishReady pre child regs C φ ε A B n m maxBirth s),
    let frame := publicationSnapshot s
    let next := bernsteinRoutedStep slots P n m T ε G S (s,tapes)
    next.1.outputs = s.outputs++[frame] ∧ next.2 = tapes ∧
      BernsteinAfterPublication pre n m frame next.1 ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      next.1.machine = {s.machine with pc := pre.length+1} ∧ next.1.work = s.work+1) :=
  ⟨@schedulerPublish_rebased_assembly,@BernsteinPublishReady.publish⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1 bundle_u2 bundle_u3 bundle_u4





private theorem replayReach_bernsteinRouted_preserves_other_slot : (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (slot : Fin (slots+1))
    (unused : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,tapes)).1
      q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot),
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)).2 slot = tapes slot) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem replayReach_schedulerRouted_of_no_draw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem replayReach_bernstein_no_draw_prefix : (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : (ℕ → ℝ))
    (s : InteractionState) {ticks : ℕ}
    (closed : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    ∀ i ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem replayReach_arithmeticRun_live_prefix : (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false) :=
  instruction_block_specifications.2.2.2.2.2.1

private theorem replayReach_schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem replayReach_schedulerAbsoluteCore_pc_interval : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false) (i : ℕ) (hi : i < ticks),
    let t := (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[i] s
    leading.length ≤ t.machine.pc ∧ t.machine.pc < leading.length+block.length) :=
  scheduler_online_block_specifications.2.1

private theorem BernsteinUnusedSlot.extend
    {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time ticks : ℕ}
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (phase : ∀ i < ticks,
      let step := bernsteinRoutedStep slots P n m T ε G S
      let q := (step^[i] (step^[time] (({G := G} : InteractionState),full))).1
      q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot)) :
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time) := by
  intro i inside
  by_cases old : i < time
  · exact prior i old
  · have split : i = (i-time)+time := by omega
    rw [split,Function.iterate_add_apply]
    exact phase (i-time) (by omega)

private theorem BernsteinUnusedSlot.extend_administrative
    {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time ticks : ℕ}
    {s : InteractionState} (ω : BucketTape)
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (noDraw : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (coordinator : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc ≠ entry) :
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time) := by
  have quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [entry] :=
    BernsteinQuiet.of_raw ω noDraw (fun i inside atEntry => coordinator i inside (List.mem_singleton.mp atEntry))
  apply prior.extend
  intro i inside
  dsimp only
  rw [position]
  exact ⟨fun entered => quiet.avoid i inside (List.mem_singleton.mpr entered.2.2.1),
    fun drew => (quiet.no_draw i inside drew).elim⟩

private theorem bernsteinRouted_core_window (pre post : OnlineProgram) (code : List ArithmeticInstruction)
    (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate pre.length .halt++code))^[ticks] s.machine).halted = false) :
    let P := pre++code.map .core++post
    let step := bernsteinRoutedStep slots P n m T ε G S
    (step^[ticks] (s,unread)).2 = unread ∧
      (∀ i < ticks, let q := (step^[i] (s,unread)).1
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length) := by
  let P := pre++code.map .core++post
  let step := bernsteinRoutedStep slots P n m T ε G S
  have same (i : ℕ) (hi : i ≤ ticks) : step^[i] (s,unread) =
      ((onlineStep P n m 0 T ε G false S ω)^[i] s,unread) := by
    have alive := replayReach_arithmeticRun_live_prefix (List.replicate pre.length .halt++code) s.machine ticks live i hi
    apply replayReach_schedulerRouted_of_no_draw slots P n m T ε G S s unread ω i
    have stepAt := replayReach_schedulerAbsoluteCore_run pre post code n m T ε G S ω s i running alive
    have observed := congrArg (fun q : InteractionState => q.history.2.2) stepAt
    exact observed
  refine ⟨congrArg Prod.snd (same ticks le_rfl),?_⟩
  intro i hi
  rw [same i hi.le]
  exact replayReach_schedulerAbsoluteCore_pc_interval pre post code n m T ε G S ω s ticks running live i hi

private theorem BernsteinUnusedSlot.extend_core_block
    {P pre post : OnlineProgram} {code : List ArithmeticInstruction}
    {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {s : InteractionState}
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (layout : P = pre++code.map .core++post)
    (window : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length)
    (outside : entry < pre.length ∨ pre.length+code.length ≤ entry) :
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time) := by
  apply prior.extend
  intro i hi
  dsimp only
  rw [position]
  let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
  have range : pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length := window i hi
  obtain ⟨lo,hi⟩ := range
  constructor
  · intro mounted
    have equal : q.machine.pc = entry := mounted.2.2.1
    omega
  · have index : q.machine.pc-pre.length < code.length := by omega
    have fetch : P[q.machine.pc]? = some (.core code[q.machine.pc-pre.length]) := by
      rw [layout,List.append_assoc,List.getElem?_append_right lo,List.getElem?_append_left (by simpa using index),
        List.getElem?_map,List.getElem?_eq_getElem index]
      rfl
    intro drew
    obtain ⟨r,drawn⟩ := drew.2.2
    have contradiction := fetch.symm.trans drawn
    cases contradiction

private theorem BernsteinUnusedSlot.extend_core
    {pre post : OnlineProgram} {code : List ArithmeticInstruction}
    {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {s : InteractionState}
    (ω : BucketTape)
    (prior : BernsteinUnusedSlot (pre++code.map .core++post) slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots (pre++code.map .core++post) n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate pre.length .halt++code))^[ticks] s.machine).halted = false)
    (outside : entry < pre.length ∨ pre.length+code.length ≤ entry) :
    BernsteinUnusedSlot (pre++code.map .core++post) slots entry n m T ε G S full slot (ticks+time) := by
  exact prior.extend_core_block position rfl (bernsteinRouted_core_window pre post code slots n m T ε G S ω s unread ticks running live).2 outside

private theorem BernsteinUnusedSlot.of_allocation
    {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time : ℕ}
    (before : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 < slot.val) :
    BernsteinUnusedSlot P slots entry n m T ε G S full slot time := by
  intro i early
  let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
  have inactive (position : q.machine.pc = entry ∨ q ∈ schedulerDrawStates P) : schedulerActiveSlot slots q ≠ slot := by
    have earlier := before i early position
    have fits : q.machine.nr 1 < slots+1 := earlier.trans slot.isLt
    intro same
    have indices := congrArg Fin.val same
    simp only [schedulerActiveSlot,dif_pos fits] at indices
    exact (Nat.ne_of_lt earlier) indices
  exact ⟨fun entry => inactive (.inl entry.2.2.1) entry.2.2.2,fun draw => inactive (.inr draw)⟩

private theorem BernsteinUnusedSlot.unread_eq
    {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)}
    (unused : BernsteinUnusedSlot P slots entry n m T ε G S full slot time) :
    ((bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full)).2 slot = full slot := by
  exact replayReach_bernsteinRouted_preserves_other_slot slot (fun i earlier => (unused i earlier).2)

private theorem BernsteinReplayReach.start
    {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} :
    BernsteinReplayReach P slots entry n m T ε G S full 0 {G := G} full := by
  refine ⟨rfl,?_⟩
  intro slot fresh i early
  omega

private theorem BernsteinReplayReach.advance
    {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let next := step^[ticks] (s,unread)
    s.machine.nr 59 ≤ next.1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 < next.1.machine.nr 59) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next.1 next.2 := by
  intro step next monotone phase
  refine ⟨?_,?_⟩
  · change step^[ticks+time] (({G := G} : InteractionState),full) = (next.1,next.2)
    rw [Function.iterate_add_apply,prior.position] <;> rfl
  · intro slot fresh
    apply (prior.unused slot (monotone.trans fresh)).extend
    intro i hi
    dsimp only
    rw [prior.position]
    let q := (step^[i] (s,unread)).1
    have different (event : q.machine.pc = entry ∨ q ∈ schedulerDrawStates P) :
        schedulerActiveSlot slots q ≠ slot := by
      have earlier : q.machine.nr 1 < slot.val := (phase i hi event).trans_le fresh
      have fits : q.machine.nr 1 < slots+1 := earlier.trans slot.isLt
      intro same
      have equal := congrArg Fin.val same
      simp only [schedulerActiveSlot,dif_pos fits] at equal
      exact (Nat.ne_of_lt earlier) equal
    exact ⟨fun entered => different (.inl entered.2.2.1) entered.2.2.2,
      fun draws => different (.inr draws)⟩

private theorem BernsteinReplayReach.fresh_tape
    {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {slot : Fin (slots+1)}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (fresh : s.machine.nr 59 ≤ slot.val) : unread slot = full slot := by
  have tape := (prior.unused slot fresh).unread_eq
  rw [prior.position] at tape
  exact tape

private theorem BernsteinReplayReach.advance_core
    {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let next := step^[ticks] (s,unread)
    s.machine.nr 59 ≤ next.1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc ≠ entry ∧ ∃ instruction : ArithmeticInstruction,
        P[q.machine.pc]? = some (.core instruction)) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next.1 next.2 := by
  intro step next monotone core
  apply prior.advance monotone
  intro i early
  dsimp only
  intro event
  obtain ⟨outside,instruction,fetch⟩ := core i early
  rcases event with entered | draws
  · exact (outside entered).elim
  · obtain ⟨r,drawn⟩ := draws.2.2
    have contradiction := fetch.symm.trans drawn
    cases contradiction

private theorem BernsteinReplayReach.advance_of_allocated_visits
    {P : OnlineProgram} {slots entry n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (allocation : s.machine.nr 59 ≤ ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59)
    (visits : ∀ i < ticks, let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.machine.pc = entry →
        q.machine.nr 1 < ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59) :
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time)
      ((onlineStep P n m 0 T ε G false S ω)^[ticks] s) unread := by
  let run := onlineStep P n m 0 T ε G false S ω
  let step := bernsteinRoutedStep slots P n m T ε G S
  have routed (i : ℕ) (bound : i ≤ ticks) :
      step^[i] (s,unread) = (run^[i] s,unread) :=
    replayReach_schedulerRouted_of_no_draw slots P n m T ε G S s unread ω i
      (replayReach_bernstein_no_draw_prefix P n m T ε G S ω s history i bound)
  have lifted := prior.advance (ticks := ticks)
  dsimp only at lifted
  change s.machine.nr 59 ≤ (step^[ticks] (s,unread)).1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P →
        q.machine.nr 1 < (step^[ticks] (s,unread)).1.machine.nr 59) → _ at lifted
  rw [show step^[ticks] (s,unread) = (run^[ticks] s,unread) from routed ticks le_rfl] at lifted
  refine lifted allocation ?_
  intro i earlier
  change ((step^[i] (s,unread)).1.machine.pc = entry ∨
    (step^[i] (s,unread)).1 ∈ schedulerDrawStates P) →
      (step^[i] (s,unread)).1.machine.nr 1 < (run^[ticks] s).machine.nr 59
  rw [routed i earlier.le]
  rintro (atEntry | drawing)
  · exact visits i earlier atEntry
  · have quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [] :=
      BernsteinQuiet.of_raw ω history (by simp)
    have excluded : (step^[i] (s,unread)).1 ∉ schedulerDrawStates P := quiet.no_draw i earlier
    rw [routed i earlier.le] at excluded
    exact (excluded drawing).elim

private theorem BernsteinReplayReach.advance_no_draw
    {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {ω : BucketTape}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread) :
    let run := onlineStep P n m 0 T ε G false S ω
    let next := run^[ticks] s
    next.history.2.2 = s.history.2.2 → s.machine.nr 59 ≤ next.machine.nr 59 →
    (∀ i < ticks, ((run^[i] s).machine.pc) ≠ entry) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next unread := by
  intro run next transcript allocated outside
  exact prior.advance_of_allocated_visits (ω := ω) transcript allocated
    (fun i before entered => (outside i before entered).elim)

private theorem BernsteinQuiet.advance_routed
    {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : entry ∈ forbidden)
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) t.1 t.2 := by
  refine prior.advance (ticks := ticks) allocation ?_
  intro i within
  dsimp only
  intro hit
  rcases hit with arrived | drawing
  · exact (quiet.avoid i within (arrived ▸ «protected»)).elim
  · exact (quiet.no_draw i within drawing).elim

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_replay_reach_specifications :
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time ticks : ℕ}
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (phase : ∀ i < ticks,
      let step := bernsteinRoutedStep slots P n m T ε G S
      let q := (step^[i] (step^[time] (({G := G} : InteractionState),full))).1
      q ∉ schedulerLiveEntry slots entry slot ∧ (q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot)),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time ticks : ℕ}
    {s : InteractionState} (ω : BucketTape)
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full) = (s,unread))
    (noDraw : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (coordinator : ∀ i < ticks, ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc ≠ entry),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ (pre post : OnlineProgram) (code : List ArithmeticInstruction)
    (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate pre.length .halt++code))^[ticks] s.machine).halted = false),
    let P := pre++code.map .core++post
    let step := bernsteinRoutedStep slots P n m T ε G S
    (step^[ticks] (s,unread)).2 = unread ∧
      (∀ i < ticks, let q := (step^[i] (s,unread)).1
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length)) ∧
  (∀ {P pre post : OnlineProgram} {code : List ArithmeticInstruction}
    {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {s : InteractionState}
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (layout : P = pre++code.map .core++post)
    (window : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length)
    (outside : entry < pre.length ∨ pre.length+code.length ≤ entry),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {pre post : OnlineProgram} {code : List ArithmeticInstruction}
    {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {s : InteractionState}
    (ω : BucketTape)
    (prior : BernsteinUnusedSlot (pre++code.map .core++post) slots entry n m T ε G S full slot time)
    (position : (bernsteinRoutedStep slots (pre++code.map .core++post) n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate pre.length .halt++code))^[ticks] s.machine).halted = false)
    (outside : entry < pre.length ∨ pre.length+code.length ≤ entry),
    BernsteinUnusedSlot (pre++code.map .core++post) slots entry n m T ε G S full slot (ticks+time)) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {time : ℕ}
    (before : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 < slot.val),
    BernsteinUnusedSlot P slots entry n m T ε G S full slot time) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)}
    (unused : BernsteinUnusedSlot P slots entry n m T ε G S full slot time),
    ((bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full)).2 slot = full slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full : Fin (slots+1) → BucketTape},
    BernsteinReplayReach P slots entry n m T ε G S full 0 {G := G} full) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let next := step^[ticks] (s,unread)
    s.machine.nr 59 ≤ next.1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc = entry ∨ q ∈ schedulerDrawStates P → q.machine.nr 1 < next.1.machine.nr 59) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next.1 next.2) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {slot : Fin (slots+1)}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (fresh : s.machine.nr 59 ≤ slot.val),
    unread slot = full slot) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let next := step^[ticks] (s,unread)
    s.machine.nr 59 ≤ next.1.machine.nr 59 →
    (∀ i < ticks, let q := (step^[i] (s,unread)).1
      q.machine.pc ≠ entry ∧ ∃ instruction : ArithmeticInstruction,
        P[q.machine.pc]? = some (.core instruction)) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next.1 next.2) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (allocation : s.machine.nr 59 ≤ ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59)
    (visits : ∀ i < ticks, let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      q.machine.pc = entry →
        q.machine.nr 1 < ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.nr 59),
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time)
      ((onlineStep P n m 0 T ε G false S ω)^[ticks] s) unread) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {ω : BucketTape}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread),
    let run := onlineStep P n m 0 T ε G false S ω
    let next := run^[ticks] s
    next.history.2.2 = s.history.2.2 → s.machine.nr 59 ≤ next.machine.nr 59 →
    (∀ i < ticks, ((run^[i] s).machine.pc) ≠ entry) →
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) next unread) ∧
  (∀ {P : OnlineProgram} {slots entry n m T time ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState} {forbidden : List ℕ}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : entry ∈ forbidden)
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinReplayReach P slots entry n m T ε G S full (ticks+time) t.1 t.2) :=
  ⟨@BernsteinUnusedSlot.extend,
    @BernsteinUnusedSlot.extend_administrative,
    @bernsteinRouted_core_window,
    @BernsteinUnusedSlot.extend_core_block,
    @BernsteinUnusedSlot.extend_core,
    @BernsteinUnusedSlot.of_allocation,
    @BernsteinUnusedSlot.unread_eq,
    @BernsteinReplayReach.start,
    @BernsteinReplayReach.advance,
    @BernsteinReplayReach.fresh_tape,
    @BernsteinReplayReach.advance_core,
    @BernsteinReplayReach.advance_of_allocated_visits,
    @BernsteinReplayReach.advance_no_draw,
    @BernsteinQuiet.advance_routed⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1


private theorem resumeDelivery_schedulerInducedStrategy_agrees_through : (∀ (slots decomposition piece resume : ℕ)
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
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S tapes slot history = msg) :=
  scheduler_induced_strategy_specifications.{0}.2.2.2.2.2.1

private theorem resumeDelivery_schedulerEncodedMessage_of_arrays : (∀ {s : InteractionState} {n m : ℕ} {η : ℝ}
    {G : Graph} {msg : EncodedUpdate} (arrays : ChildInputArrays s.machine n m η G msg)
    (shape : msg.1.length = 2 ∧ msg.2 = [] ∨ msg.1.length = 4 ∧ msg.2.length = 1),
    schedulerEncodedMessage s = msg) :=
  scheduler_induced_strategy_specifications.{0}.2.2.2.1



private theorem BernsteinQuiet.raw_history : (∀ {P : OnlineProgram} {slots n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy}
    {start : BernsteinRoutedState slots} {forbidden : List ℕ}
    (quiet : BernsteinQuiet P slots n m T ε G S start ticks forbidden) (ω : BucketTape),
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] start.1).history.2.2 = start.1.history.2.2) :=
  scheduler_quiet_control_specifications.2.2.2.2.2.1

private theorem resumeDelivery_bernsteinMonitor_reached : (∀ {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread)),
    let monitored := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    monitored.1.1 = s ∧ unreadActivationTapes full monitored.2 = unread) :=
  scheduler_slot_observation_specifications.1





private theorem resumeDelivery_schedulerMonitor_routed_state : (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks : ℕ),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) tapes
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance (fun q => popActivationTape (schedulerActiveSlot slots q))
    let q := monitor^[ticks] ((s,yields),seen)
    routed^[ticks] (s,unreadActivationTapes tapes seen) = (q.1.1,unreadActivationTapes tapes q.2)) :=
  scheduler_delivery_monitor_specifications.{0}.2.2.1

private theorem resumeDelivery_schedulerMonitor_new_ordinal_has_no_old_reply : (∀ (slots decomposition piece resume : ℕ) (P : OnlineProgram)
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
  scheduler_delivery_monitor_specifications.{0}.2.2.2.2.2.2.2



private theorem BernsteinQuiet.resume_message
    {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {full : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {message : EncodedUpdate}
    (observed : ∀ i < history.2.2.length, full slot i = replayTape history i) :
    let state i := bernsteinMonitorAt P slots decomposition piece n m T ε G S full i
    let start := (state time).1.1
    let unread := unreadActivationTapes full (state time).2
    let localEnd := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (start,unread)).1
    BernsteinQuiet P slots n m T ε G S (start,unread) ticks [decomposition,piece,resume] →
    (∀ k < time, (state k).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state k).1.2 slot ≠ childYieldCount history) →
    (state time).1.2 slot = childYieldCount history →
    (state time).2 slot ≤ history.2.2.length →
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] start).history.2.2 = start.history.2.2 →
    localEnd ∈ schedulerLiveEntry slots resume slot →
    schedulerEncodedMessage localEnd = message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full slot history = message := by
  dsimp only
  intro quiet unique ordinal seen _ ready encoded
  let state i := bernsteinMonitorAt P slots decomposition piece n m T ε G S full i
  let start := (state time).1.1
  let unread := unreadActivationTapes full (state time).2
  let step := bernsteinRoutedStep slots P n m T ε G S
  have position : BernsteinCheckpointTime P slots n m T ε G S full time (start,unread) := by
    refine ⟨?_⟩
    have projected := resumeDelivery_schedulerMonitor_routed_state slots decomposition piece P n m T ε G S full
      ({G := G} : InteractionState) (fun _ => 0) (fun _ => 0) time
    have initial : unreadActivationTapes full (fun _ => 0) = full := by
      funext j i
      exact congrArg (full j) (Nat.zero_add i)
    rw [initial] at projected
    exact projected
  have physical (i : ℕ) : (state (i+time)).1.1 = (step^[i] (start,unread)).1 :=
    (resumeDelivery_bernsteinMonitor_reached (decomposition := decomposition) (piece := piece)
      (position.extend (ticks := i) rfl).reached).1
  have ordinals := quiet.monitor_ordinal (decomposition := decomposition) (piece := piece)
    position (by simp) (by simp)
  have reads := quiet.monitor_draw_counts (decomposition := decomposition) (piece := piece) position
  apply resumeDelivery_schedulerInducedStrategy_agrees_through slots decomposition piece resume P n m T ε G S full
    slot history message (ticks+time) observed
  · change (state (ticks+time)).1.1 ∈ schedulerLiveEntry slots resume slot
    rw [physical]
    exact ready
  · change (state (ticks+time)).1.2 slot = childYieldCount history
    exact (congrFun ordinals slot).trans ordinal
  · change (state (ticks+time)).2 slot ≤ history.2.2.length
    exact (congrFun reads slot).trans_le seen
  · intro k before arrived count
    change (state k).1.1 ∈ schedulerLiveEntry slots resume slot at arrived
    change (state k).1.2 slot = childYieldCount history at count
    change schedulerEncodedMessage (state k).1.1 = message
    by_cases earlier : k < time
    · exact (unique k earlier arrived count).elim
    by_cases equal : k = ticks+time
    · rw [equal,physical]
      exact encoded
    let i := k-time
    have index : k = i+time := by dsimp [i]; omega
    have inside : i < ticks := by dsimp [i]; omega
    rw [index,physical i] at arrived
    exact (quiet.avoid i inside (by
      change (step^[i] (start,unread)).1.machine.pc ∈ [decomposition, piece, resume]
      rw [arrived.2.2.1]
      simp)).elim

private theorem BernsteinQuiet.resume_message_of_arrays
    {P : OnlineProgram} {slots decomposition piece resume n m T time ticks childN childM : ℕ}
    {ε η : ℝ} {G childGraph : Graph} {S : Strategy} {ω : BucketTape}
    {full : Fin (slots+1) → BucketTape} {slot : Fin (slots+1)} {history : History} {message : EncodedUpdate}
    (observed : ∀ i < history.2.2.length, full slot i = replayTape history i)
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1) :
    let state i := bernsteinMonitorAt P slots decomposition piece n m T ε G S full i
    let start := (state time).1.1
    let unread := unreadActivationTapes full (state time).2
    let localEnd := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (start,unread)).1
    BernsteinQuiet P slots n m T ε G S (start,unread) ticks [decomposition,piece,resume] →
    (∀ k < time, (state k).1.1 ∈ schedulerLiveEntry slots resume slot →
      (state k).1.2 slot ≠ childYieldCount history) →
    (state time).1.2 slot = childYieldCount history →
    (state time).2 slot ≤ history.2.2.length →
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] start).history.2.2 = start.history.2.2 →
    localEnd ∈ schedulerLiveEntry slots resume slot →
    ChildInputArrays localEnd.machine childN childM η childGraph message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full slot history = message := by
  dsimp only
  intro quiet earliest ordinal seen historyFixed atResume arrays
  refine quiet.resume_message (ω := ω) observed earliest ordinal seen historyFixed atResume ?_
  exact resumeDelivery_schedulerEncodedMessage_of_arrays arrays shape

private theorem Bernstein59ResumeAnchor.delivers
    {P : OnlineProgram} {slots decomposition piece resume n m T time ticks childN childM : ℕ}
    {ε η : ℝ} {G childGraph : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {history : History} {message : EncodedUpdate}
    (anchor : Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full
      slot history time ticks s unread) (ω : BucketTape)
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1) :
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    t.machine.pc = resume → t.done = false → t.machine.halted = false →
    t.machine.nr 1 = slot.val → ChildInputArrays t.machine childN childM η childGraph message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full slot history = message := by
  let monitor := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
  let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
  dsimp only
  intro pc running live selected arrays
  have active : schedulerActiveSlot slots t = slot := by
    apply Fin.ext
    change t.machine.nr 1 = slot.val at selected
    simp only [schedulerActiveSlot,selected,dif_pos slot.isLt]
  have resumeEntry : t ∈ schedulerLiveEntry slots resume slot := ⟨running,live,pc,active⟩
  have quiet : BernsteinQuiet P slots n m T ε G S
      (monitor.1.1,unreadActivationTapes full monitor.2) ticks [decomposition,piece,resume] := by
    rw [show monitor.1.1 = s from anchor.physical, show unreadActivationTapes full monitor.2 = unread from anchor.tapes]
    exact anchor.quiet
  apply quiet.resume_message_of_arrays (ω := ω) anchor.transcript shape anchor.earlier anchor.ordinal anchor.consumed
  · exact quiet.raw_history ω
  · simpa only [anchor.physical,anchor.tapes] using resumeEntry
  · simpa only [anchor.physical,anchor.tapes] using arrays

private theorem Bernstein59ResumeAnchor.of_new_ordinal
    {P : OnlineProgram} {slots decomposition piece resume n m T time ticks callback : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i)
    (increase : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot)
    (earlier : ∀ i, callback < i → i < time →
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full i).1.1 ∉ schedulerLiveEntry slots resume slot)
    (ordinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot =
      childYieldCount history)
    (consumed : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 slot ≤
      history.2.2.length)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]) :
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full slot history time ticks s unread := by
  obtain ⟨state,tape⟩ := resumeDelivery_bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) position.reached
  refine ⟨state,tape,transcript,?_,ordinal,consumed,quiet⟩
  have noEarlier := resumeDelivery_schedulerMonitor_new_ordinal_has_no_old_reply slots decomposition piece resume P n m T ε G S
    full slot callback time time increase earlier
  intro i before delivered
  rw [← ordinal]
  exact noEarlier i before delivered

private theorem Bernstein59ResumeAnchor.after_callback
    {P : OnlineProgram} {slots decomposition piece resume n m T callback parkedTicks deliveryTicks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {start : InteractionState}
    (atCallback : BernsteinCheckpointTime P slots n m T ε G S full (callback+1) (start,unread))
    (parked : ∀ j < parkedTicks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[j] (start,unread)).1 ∉ schedulerLiveEntry slots resume slot)
    (increment : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot)
    (ordinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot =
      childYieldCount history)
    (sameOrdinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full
        (parkedTicks+(callback+1))).1.2 slot =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i) :
    let step := bernsteinRoutedStep slots P n m T ε G S
    let beforeDelivery := step^[parkedTicks] (start,unread)
    let time := parkedTicks+(callback+1)
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 slot ≤ history.2.2.length →
    BernsteinQuiet P slots n m T ε G S beforeDelivery deliveryTicks [decomposition,piece,resume] →
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full
      slot history time deliveryTicks beforeDelivery.1 beforeDelivery.2 := by
  dsimp only
  intro consumed delivery
  let step := bernsteinRoutedStep slots P n m T ε G S
  let state := bernsteinMonitorAt P slots decomposition piece n m T ε G S full
  have position := atCallback.extend (ticks := parkedTicks) rfl
  have increase : (state callback).1.2 slot < (state (parkedTicks+(callback+1))).1.2 slot := by
    rw [show (state (parkedTicks+(callback+1))).1.2 slot = (state (callback+1)).1.2 slot from sameOrdinal]
    exact increment
  have currentOrdinal : (state (parkedTicks+(callback+1))).1.2 slot = childYieldCount history := by
    rw [show (state (parkedTicks+(callback+1))).1.2 slot = (state (callback+1)).1.2 slot from sameOrdinal]
    exact ordinal
  apply Bernstein59ResumeAnchor.of_new_ordinal position transcript increase _ currentOrdinal consumed delivery
  intro i after before arrived
  let j := i-(callback+1)
  have index : i = j+(callback+1) := by dsimp [j]; omega
  have offset : j < parkedTicks := by dsimp [j]; omega
  have reached := (atCallback.extend (ticks := j) (next := step^[j] (start,unread)) rfl).reached
  have physical := (resumeDelivery_bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) reached).1
  change (state (j+(callback+1))).1.1 = (step^[j] (start,unread)).1 at physical
  rw [index,physical] at arrived
  exact parked j offset arrived

private theorem BernsteinSlotObservation.resume_anchor
    {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {s : InteractionState}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]) :
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full slot history time ticks s unread := by
  obtain ⟨physical,tapes⟩ := resumeDelivery_bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) position.reached
  constructor <;> first
    | exact physical
    | exact tapes
    | exact observed.transcript
    | exact observed.available
    | exact observed.ordinal
    | exact observed.draws.le
    | exact delivery

private theorem BernsteinPublicObservations.root_reply
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε φ : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {history : History} {s : InteractionState}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s.machine} {message : EncodedUpdate}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      s ledger unread root history)
    (ω : BucketTape)
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume])
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1) :
    let arrived := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    arrived.machine.pc = resume → arrived.done = false → arrived.machine.halted = false →
    arrived.machine.nr 1 = root.val → ChildInputArrays arrived.machine n m φ G message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full root history = message := by
  obtain ⟨children,parked⟩ := observed
  exact (parked.resume_anchor children.position delivery).delivers ω shape

private theorem BernsteinLedgerObservation.sampler_reply
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε η : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s.machine} {message : EncodedUpdate}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full s ledger unread)
    (b : PieceBatch) (member : b ∈ batches)
    (slot : Fin (slots+1)) (chosen : slot.val = ledger.slot b.start.key)
    (ω : BucketTape)
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume])
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1) :
    let arrived := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    arrived.machine.pc = resume → arrived.done = false → arrived.machine.halted = false →
    arrived.machine.nr 1 = slot.val →
    ChildInputArrays arrived.machine b.start.parent.length b.start.live.length η b.start.live message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full
      slot (ledger.paused b.start.key).history = message := by
  obtain ⟨saved,same,parked⟩ := observed.live b member
  have sameSlot : saved = slot := Fin.ext (same.trans chosen.symm)
  subst saved
  exact (parked.resume_anchor observed.position delivery).delivers ω shape

private theorem bernsteinSamplerAuthority_delivery
    {P : OnlineProgram} {slots decomposition piece resume n m T : ℕ}
    {ε : ℝ} {G : Graph} {S strategy : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : ℕ} {tape : BucketTape} {history : History} {message : EncodedUpdate}
    (authorized : bernsteinSamplerAuthority P slots decomposition piece resume n m T ε G S full slot strategy tape)
    (observed : ∀ fit : slot < slots+1,
      schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full ⟨slot,fit⟩ history = message) :
    strategy history = message := by
  obtain ⟨fit,strategyAt,_⟩ := authorized
  rw [strategyAt]
  exact observed fit

private theorem BernsteinQuiet.of_block_window
    {P : OnlineProgram} {slots n m T ticks lower upper : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState}
    {unread : Fin (slots+1) → BucketTape} {«protected» : List ℕ}
    (ω : BucketTape)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (inside : ∀ i < ticks,
      let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
      lower ≤ pc ∧ pc < upper)
    (outside : ∀ pc ∈ «protected», pc < lower ∨ upper ≤ pc) :
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks «protected» := by
  refine BernsteinQuiet.of_raw ω history ?_
  intro i bound member
  obtain ⟨first,last⟩ := inside i bound
  rcases outside _ member with earlier|later <;> omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_resume_delivery_specifications :
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks childN childM : ℕ}
    {ε η : ℝ} {G childGraph : Graph} {S : Strategy}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {history : History} {message : EncodedUpdate}
    (anchor : Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full
      slot history time ticks s unread) (ω : BucketTape)
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1),
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    t.machine.pc = resume → t.done = false → t.machine.halted = false →
    t.machine.nr 1 = slot.val → ChildInputArrays t.machine childN childM η childGraph message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full slot history = message) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks callback : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i)
    (increase : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot)
    (earlier : ∀ i, callback < i → i < time →
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full i).1.1 ∉ schedulerLiveEntry slots resume slot)
    (ordinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2 slot =
      childYieldCount history)
    (consumed : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 slot ≤
      history.2.2.length)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]),
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full slot history time ticks s unread) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T callback parkedTicks deliveryTicks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {start : InteractionState}
    (atCallback : BernsteinCheckpointTime P slots n m T ε G S full (callback+1) (start,unread))
    (parked : ∀ j < parkedTicks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[j] (start,unread)).1 ∉ schedulerLiveEntry slots resume slot)
    (increment : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full callback).1.2 slot <
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot)
    (ordinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot =
      childYieldCount history)
    (sameOrdinal : (bernsteinMonitorAt P slots decomposition piece n m T ε G S full
        (parkedTicks+(callback+1))).1.2 slot =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (callback+1)).1.2 slot)
    (transcript : ∀ i < history.2.2.length, full slot i = replayTape history i),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let beforeDelivery := step^[parkedTicks] (start,unread)
    let time := parkedTicks+(callback+1)
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).2 slot ≤ history.2.2.length →
    BernsteinQuiet P slots n m T ε G S beforeDelivery deliveryTicks [decomposition,piece,resume] →
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full
      slot history time deliveryTicks beforeDelivery.1 beforeDelivery.2) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {history : History} {s : InteractionState}
    (observed : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full slot history time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume]),
    Bernstein59ResumeAnchor P slots decomposition piece resume n m T ε G S full slot history time ticks s unread) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε φ : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {root : Fin (slots+1)} {history : History} {s : InteractionState}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s.machine} {message : EncodedUpdate}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      s ledger unread root history)
    (ω : BucketTape)
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume])
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1),
    let arrived := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    arrived.machine.pc = resume → arrived.done = false → arrived.machine.halted = false →
    arrived.machine.nr 1 = root.val → ChildInputArrays arrived.machine n m φ G message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full root history = message) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε η : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s.machine} {message : EncodedUpdate}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full s ledger unread)
    (b : PieceBatch) (member : b ∈ batches)
    (slot : Fin (slots+1)) (chosen : slot.val = ledger.slot b.start.key)
    (ω : BucketTape)
    (delivery : BernsteinQuiet P slots n m T ε G S (s,unread) ticks [decomposition,piece,resume])
    (shape : message.1.length = 2 ∧ message.2 = [] ∨ message.1.length = 4 ∧ message.2.length = 1),
    let arrived := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    arrived.machine.pc = resume → arrived.done = false → arrived.machine.halted = false →
    arrived.machine.nr 1 = slot.val →
    ChildInputArrays arrived.machine b.start.parent.length b.start.live.length η b.start.live message →
    schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full
      slot (ledger.paused b.start.key).history = message) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T : ℕ}
    {ε : ℝ} {G : Graph} {S strategy : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : ℕ} {tape : BucketTape} {history : History} {message : EncodedUpdate}
    (authorized : bernsteinSamplerAuthority P slots decomposition piece resume n m T ε G S full slot strategy tape)
    (observed : ∀ fit : slot < slots+1,
      schedulerInducedStrategy slots decomposition piece resume P n m T ε G S full ⟨slot,fit⟩ history = message),
    strategy history = message) ∧
  (∀ {P : OnlineProgram} {slots n m T ticks lower upper : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState}
    {unread : Fin (slots+1) → BucketTape} {«protected» : List ℕ}
    (ω : BucketTape)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (inside : ∀ i < ticks,
      let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] s).machine.pc
      lower ≤ pc ∧ pc < upper)
    (outside : ∀ pc ∈ «protected», pc < lower ∨ upper ≤ pc),
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks «protected») :=
  ⟨@Bernstein59ResumeAnchor.delivers,
    @Bernstein59ResumeAnchor.of_new_ordinal,
    @Bernstein59ResumeAnchor.after_callback,
    @BernsteinSlotObservation.resume_anchor,
    @BernsteinPublicObservations.root_reply,
    @BernsteinLedgerObservation.sampler_reply,
    @bernsteinSamplerAuthority_delivery,
    @BernsteinQuiet.of_block_window⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch



private theorem publishCheckpoint_sourceCheckpoint_movePC : (∀ {decomposer : OnlineProgram} {entry : ℕ} {regs : List (Bool × ℕ)} {n m : ℕ}
    {φ : ℝ} {G : Graph} {s q : ArithmeticState} {root : ArithmeticState}
    (saved : BernsteinRootBuffers decomposer entry regs n m φ G s root)
    (move : q = {s with pc := q.pc}),
    ∃ next : BernsteinRootBuffers decomposer entry regs n m φ G q root, next.buffer = saved.buffer ∧ next.oldMessage = saved.oldMessage) :=
  scheduler_source_checkpoint_specifications.2.2.2.2.2.2.2.1







private theorem BernsteinLedgerObservation.publish
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (root : Fin (slots+1)) (history : History)
    (parkedRoot : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full
      root history observed.time)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    ∃ handoff : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full t.1 next t.2,
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full root history handoff.time := by
  dsimp only
  refine ⟨⟨ticks+observed.time,observed.position.extend rfl,?_,?_⟩,?_⟩
  · intro b member
    obtain ⟨slot,identity,certificate⟩ := observed.live b member
    refine ⟨slot,identity.trans (survive b member).1.symm,?_⟩
    rw [(survive b member).2]
    exact certificate.administrative observed.position quiet
  · intro slot unused
    rw [allocation] at unused
    exact (observed.fresh slot unused).administrative observed.position quiet
  · exact parkedRoot.administrative observed.position quiet

private theorem BernsteinPublicObservations.advance_bookkeeping
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine} {root : Fin (slots+1)} {history : History}
    (before : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      q old unread root history)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full t.1 next t.2 root history := by
  obtain ⟨known,parked⟩ := before
  exact known.publish root history parked next survive allocation quiet

private theorem BernsteinPublicObservations.advance_publication
    {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine} {root : Fin (slots+1)} {history : History}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      q old unread root history)
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (matching : BernsteinLedgerPublicationMatch old next)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full t.1 next t.2 root history := by
  obtain ⟨batches,same⟩ := matching
  subst after
  exact observed.advance_bookkeeping next same allocation quiet

private theorem BernsteinPublishReady.publish_state {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P pre post decomposer : OnlineProgram} {regs : List (Bool × ℕ)}
    {entry resume slots n m T maxBirth strength : ℕ} {ε C φ A : ℝ} {B : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {unread : Fin (slots+1) → BucketTape} (ω : BucketTape)
    (ready : BernsteinPublishReady pre (sampledRefreshProgram strength) regs C φ ε A B n m maxBirth s)
    (layout : P = pre++schedulerPublishCode pre.length resume regs++post)
    (positive : 0 ≤ ε*φ^5/(2*C^2))
    (rootBuffers : BernsteinRootBuffers decomposer entry regs n m φ G s.machine root.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (sameGraph : root.G = s.G) (oneFrame : root.outputs.length = s.outputs.length+1)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.ledger unread authority) :
    let next := bernsteinRoutedStep slots P n m T ε G S (s,unread)
    ∃ carried : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      (publicationSnapshot s) next.1 next.2 authority,
      carried.root = root ∧ carried.pieces = ready.pieces ∧ carried.samplers = ready.samplers ∧
      carried.rootYield.tick = rootYield.tick ∧ carried.rootBuffers.buffer.nr = rootBuffers.buffer.nr ∧
      carried.ledger.slot = ready.ledger.slot ∧ carried.ledger.paused = ready.ledger.paused := by
  obtain ⟨published,tapes,_,_,machine,_⟩ :=
    ready.publish (T := T) (G := G) (S := S) (tapes := unread) ω layout positive
  let next := bernsteinRoutedStep slots P n m T ε G S (s,unread)
  change next.1.machine = {s.machine with pc := pre.length+1} at machine
  change next.1.outputs = s.outputs++[publicationSnapshot s] at published
  obtain ⟨ledger,slotsKept,paused,_,_,_⟩ :=
    scheduler_root_ledger_frame_specification.2.2 (t := next.1.machine) ready.ledger
      (by rw [machine]) (by rw [machine]) (by rw [machine]) (by rw [machine])
      (by rw [machine]) (by rw [machine])
  obtain ⟨buffers,bufferKept,_⟩ :=
    publishCheckpoint_sourceCheckpoint_movePC (q := next.1.machine) rootBuffers (by rw [machine])
  have sameArchived : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ledger next.2 authority :=
    archive.transport (fun _ hb => hb) (fun b _ => congrFun slotsKept b.start.key)
      (fun b _ => congrFun paused b.start.key) tapes
  have equalCount : root.outputs.length = next.1.outputs.length := by
    rw [published,List.length_append,List.length_singleton]
    exact oneFrame
  exact ⟨⟨ready.pieces,ready.samplers,root,ledger,buffers,rootYield,
    sameGraph,equalCount,ready.related,sameArchived,ready.decomposition⟩,rfl,rfl,rfl,rfl,congrArg ArithmeticState.nr bufferKept,slotsKept,paused⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch

private theorem AdaptiveRefresh.Main.Reduction.scheduler_publish_checkpoint_specifications :
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine}
    (observed : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full q old unread)
    (root : Fin (slots+1)) (history : History)
    (parkedRoot : BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full
      root history observed.time)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    ∃ handoff : BernsteinLedgerObservation P slots decomposition piece resume n m T ε G S full t.1 next t.2,
      BernsteinSlotObservation P slots decomposition piece resume n m T ε G S full root history handoff.time) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {batches : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs batches q.machine} {root : Fin (slots+1)} {history : History}
    (before : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      q old unread root history)
    (next : SchedulerLiveLedger regs batches
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (survive : ∀ b ∈ batches, next.slot b.start.key = old.slot b.start.key ∧
      next.paused b.start.key = old.paused b.start.key)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full t.1 next t.2 root history) ∧
  (∀ {P : OnlineProgram} {slots decomposition piece resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {q : InteractionState}
    {old : SchedulerLiveLedger regs before q.machine} {root : Fin (slots+1)} {history : History}
    (observed : BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full
      q old unread root history)
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine)
    (matching : BernsteinLedgerPublicationMatch old next)
    (allocation : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)).1.machine.nr 59 =
      q.machine.nr 59)
    (quiet : BernsteinQuiet P slots n m T ε G S (q,unread) ticks [decomposition,piece,resume]),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (q,unread)
    BernsteinPublicObservations P slots decomposition piece resume n m T ε G S full t.1 next t.2 root history) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P pre post decomposer : OnlineProgram} {regs : List (Bool × ℕ)}
    {entry resume slots n m T maxBirth strength : ℕ} {ε C φ A : ℝ} {B : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {unread : Fin (slots+1) → BucketTape} (ω : BucketTape)
    (ready : BernsteinPublishReady pre (sampledRefreshProgram strength) regs C φ ε A B n m maxBirth s)
    (layout : P = pre++schedulerPublishCode pre.length resume regs++post)
    (positive : 0 ≤ ε*φ^5/(2*C^2))
    (rootBuffers : BernsteinRootBuffers decomposer entry regs n m φ G s.machine root.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (sameGraph : root.G = s.G) (oneFrame : root.outputs.length = s.outputs.length+1)
    (archive : BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) ready.ledger unread authority),
    let next := bernsteinRoutedStep slots P n m T ε G S (s,unread)
    ∃ carried : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
      (publicationSnapshot s) next.1 next.2 authority,
      carried.root = root ∧ carried.pieces = ready.pieces ∧ carried.samplers = ready.samplers ∧
      carried.rootYield.tick = rootYield.tick ∧ carried.rootBuffers.buffer.nr = rootBuffers.buffer.nr ∧
      carried.ledger.slot = ready.ledger.slot ∧ carried.ledger.paused = ready.ledger.paused) :=
  ⟨@BernsteinLedgerObservation.publish,
    @BernsteinPublicObservations.advance_bookkeeping,
    @BernsteinPublicObservations.advance_publication,
    @BernsteinPublishReady.publish_state⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open VehicleRoutingSurvey.Routing Classical
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private contextAccessBlock plainHooks blocks width from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private dataPrelude dataTail from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private registerLoadTail from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler







private theorem visitObservation_bernsteinMonitor_no_callbacks : (∀ {P : OnlineProgram} {slots decomposition piece n m T time ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (window : ∀ i < ticks,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1 ∉
        schedulerPauseEvent decomposition piece),
    (bernsteinMonitorAt P slots decomposition piece n m T ε G S full (ticks+time)).1.2 =
      (bernsteinMonitorAt P slots decomposition piece n m T ε G S full time).1.2) :=
  scheduler_slot_observation_specifications.2.2.2.2.2.2.2.2

private theorem visitObservation_bernsteinMonitor_reached : (∀ {P : OnlineProgram} {slots decomposition piece n m T time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread)),
    let monitored := bernsteinMonitorAt P slots decomposition piece n m T ε G S full time
    monitored.1.1 = s ∧ unreadActivationTapes full monitored.2 = unread) :=
  scheduler_slot_observation_specifications.1



private theorem visitObservation_bernsteinParkedTape : (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let current := interaction P n m 0 T ε G decremental strategy tape tick
    let paused := pausedYield P n m 0 T ε G decremental tape current
    ∀ i < paused.history.2.2.length, tape i = replayTape paused.history i) :=
  scheduler_delivery_certificate_specifications.2.2.2.2.1

private theorem visitObservation_bernsteinParked_ordinal : (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool)
    (strategy : Strategy) (tape : BucketTape) (tick : ℕ)
    (active : (interaction P n m 0 T ε G decremental strategy tape tick).done = false)
    (live : (interaction P n m 0 T ε G decremental strategy tape tick).machine.halted = false)
    (atYield : P[(interaction P n m 0 T ε G decremental strategy tape tick).machine.pc]? = some .yield),
    let native := interaction P n m 0 T ε G decremental strategy tape tick
    let parked := pausedYield P n m 0 T ε G decremental tape native
    childYieldCount parked.history = parked.outputs.length) :=
  scheduler_delivery_certificate_specifications.2.2.2.2.2.2.1

private theorem SchedulerPrivateVisit.absolute_count
    {P : OnlineProgram} {slots decomposition piece n m T time mount callback lo hi ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (visit : SchedulerPrivateVisit (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks)
    (rootOutside : decomposition < lo ∨ hi ≤ decomposition) (pieceOutside : piece < lo ∨ hi ≤ piece)
    (callbackAt : callback = decomposition ∨ callback = piece) :
    let monitored i := bernsteinMonitorAt P slots decomposition piece n m T ε G S full i
    let before := (monitored (mount+time)).1.2
    (monitored (visit.index+1+time)).1.2 = Function.update before slot (before slot+1) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let monitored i := bernsteinMonitorAt P slots decomposition piece n m T ε G S full i
  let elapsed := visit.index-mount
  have index : elapsed+mount = visit.index := Nat.sub_add_cancel visit.afterMount
  have position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread) := ⟨reached⟩
  have mounted := position.extend (ticks := mount) (next := step^[mount] (s,unread)) rfl
  have visitTime := position.extend (ticks := visit.index) (next := step^[visit.index] (s,unread)) rfl
  have noCallback (i : ℕ) (inside : i < elapsed) :
      (step^[i] (step^[mount] (s,unread))).1 ∉ schedulerPauseEvent decomposition piece := by
    rw [← Function.iterate_add_apply]
    have window := visit.nativeWindow (i+mount) (by omega) (by omega)
    change ¬ (_ = decomposition ∨ _ = piece)
    intro hit
    rcases hit with h | h
    · rw [h] at window
      omega
    · rw [h] at window
      omega
  have before := visitObservation_bernsteinMonitor_no_callbacks (decomposition := decomposition) (piece := piece)
    mounted (ticks := elapsed) noCallback
  change (monitored (elapsed+(mount+time))).1.2 = (monitored (mount+time)).1.2 at before
  rw [← Nat.add_assoc,index] at before
  let cur := monitored (visit.index+time)
  have current := (visitObservation_bernsteinMonitor_reached (decomposition := decomposition) (piece := piece) visitTime.reached).1
  change cur.1.1 = (step^[visit.index] (s,unread)).1 at current
  have pause : cur.1.1 ∈ schedulerPauseEvent decomposition piece := by
    change cur.1.1.machine.pc = decomposition ∨ cur.1.1.machine.pc = piece
    rw [current,visit.callbackPC]
    exact callbackAt
  have chosen : schedulerActiveSlot slots cur.1.1 = slot := by
    apply Fin.ext
    change (schedulerActiveSlot slots cur.1.1).val = slot.val
    rw [current]
    have slotRegister : ((step^[visit.index] (s,unread)).1.machine.nr 1) = slot.val :=
      visit.callbackSlot
    simp only [schedulerActiveSlot,slotRegister,dif_pos slot.isLt]
  have committed : (monitored (visit.index+time+1)).1.2 =
      Function.update cur.1.2 slot (cur.1.2 slot+1) := by
    dsimp only [monitored,bernsteinMonitorAt]
    rw [Function.iterate_succ_apply']
    change (routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun q => schedulerActiveSlot slots q.1)
      (monitorScheduler slots decomposition piece (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q))
      full cur).1.2 = _
    by_cases draw : cur.1.1 ∈ schedulerDrawStates P <;>
      simp [routedReadStep,routedTapeStep,monitorScheduler,draw,pause,chosen]
  change (monitored (visit.index+1+time)).1.2 =
    Function.update (monitored (mount+time)).1.2 slot ((monitored (mount+time)).1.2 slot+1)
  rw [show visit.index+1+time = visit.index+time+1 by omega,committed]
  change cur.1.2 = _ at before
  rw [before]

private theorem SchedulerChildVisit.monitorScope
    {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (slot : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback,resume])
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = slot.val) :
    let state i := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
    (∀ i < ticks, (state i ∈ schedulerPauseEvent decomposition callback ∨
      state i ∈ schedulerDrawStates P ∨ state i ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots (state i))) →
      schedulerActiveSlot slots (state i) = slot) ∧
    (∀ i < ticks, (state i).machine.pc ≠ resume) := by
  let state i := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
  have resumeAbsent (i : ℕ) (bound : i < ticks) : (state i).machine.pc ≠ resume := by
    intro atResume
    by_cases before : i < mount
    · exact setup.avoid i before (by simp [state,atResume])
    · by_cases active : i < visit.index
      · have location := visit.nativeWindow i (by omega) active
        exact (Nat.not_lt_of_ge nativeBefore) (atResume ▸ location.2)
      · have location := (visit.callbackWindow i (by omega) bound).2.1
        exact (Nat.not_lt_of_ge returnBefore) (atResume ▸ location)
  refine ⟨?_,resumeAbsent⟩
  intro i bound event
  by_cases before : i < mount
  · have avoided := setup.avoid i before
    rcases event with pause | draw | resume
    · change (state i).machine.pc = decomposition ∨ (state i).machine.pc = callback at pause
      exact (avoided (by simp only [List.mem_cons,List.mem_singleton]; tauto)).elim
    · exact (setup.no_draw i before draw).elim
    · exact (resumeAbsent i bound resume.2.2.1).elim
  · by_cases atMost : i ≤ visit.index
    · have nr : (state i).machine.nr 1 = slot.val := by
        rcases lt_or_eq_of_le atMost with early|rfl
        · exact nativeContext i (by omega) early
        · exact visit.callbackSlot
      apply Fin.ext
      simp [state,schedulerActiveSlot,nr,slot.isLt]
    · obtain ⟨lower,_,noDraw,strict⟩ := visit.callbackWindow i (by omega) bound
      rcases event with pause | draw | resume
      · change (state i).machine.pc = decomposition ∨ (state i).machine.pc = callback at pause
        exact (pause.elim (ne_of_gt (rootBefore.trans_le lower)) (ne_of_gt (strict returns (by omega)))).elim
      · exact (noDraw draw).elim
      · exact (resumeAbsent i bound resume.2.2.1).elim

private theorem SchedulerChildVisit.monitorScope_with_delivery
    {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (selected : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback])
    (delivery : ∀ i < mount,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      q.machine.pc = resume → q.machine.nr 1 = selected.val)
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected.val) :
    ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition callback ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = selected := by
  let state i := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
  have active (i : ℕ) (slot : (state i).machine.nr 1 = selected.val) :
      schedulerActiveSlot slots (state i) = selected := by
    apply Fin.ext
    simp [schedulerActiveSlot,slot,selected.isLt]
  intro i within
  dsimp only
  intro event
  by_cases before : i < mount
  · rcases event with pause | draw | resumed
    · have noCallback := setup.avoid i before
      change (state i).machine.pc = decomposition ∨ (state i).machine.pc = callback at pause
      exact (noCallback (by simp only [List.mem_cons,List.mem_singleton]; tauto)).elim
    · exact (setup.no_draw i before draw).elim
    · exact active i (delivery i before resumed.2.2.1)
  · by_cases native : i ≤ visit.index
    · rcases lt_or_eq_of_le native with beforeCallback | atCallback
      · exact active i (nativeContext i (by omega) beforeCallback)
      · subst i
        exact active visit.index visit.callbackSlot
    · obtain ⟨lower,upper,noDraw,strict⟩ := visit.callbackWindow i (by omega) within
      rcases event with pause | draw | resumed
      · change (state i).machine.pc = decomposition ∨ (state i).machine.pc = callback at pause
        have past := strict returns (by omega)
        change callback < (state i).machine.pc at past
        omega
      · exact (noDraw draw).elim
      · have atResume := resumed.2.2.1
        change (state i).machine.pc = resume at atResume
        change (state i).machine.pc < endAt at upper
        omega

private theorem BernsteinPublicObservations.advance_sampler
    {P : OnlineProgram} {slots decomposition callback resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {regs : List (Bool × ℕ)} {before after : List PieceBatch}
    {prior : SchedulerLiveLedger regs before s.machine} {root selected : Fin (slots+1)} {history : History}
    (children : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full s prior unread)
    (parked : BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      root history children.time)
    (different : root ≠ selected)
    (returned : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (retained : ∀ b ∈ after, returned.slot b.start.key ≠ selected.val → ∃ a ∈ before,
      returned.slot b.start.key = prior.slot a.start.key ∧
        (returned.paused b.start.key).history = (prior.paused a.start.key).history)
    (updated : ∀ b ∈ after, returned.slot b.start.key = selected.val →
        BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
          selected (returned.paused b.start.key).history (ticks+children.time))
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (active : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (scope : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition callback ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = selected) :
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinPublicObservations P slots decomposition callback resume n m T ε G S full
      t.1 returned t.2 root history := by
  obtain ⟨later,time⟩ := children.private_step_at selected returned retained
    updated allocation active scope
  have nextRoot := parked.advance_other children.position (ticks := ticks) (by
    intro i inside
    dsimp only
    intro event eq
    have selectedAt := scope i inside (event.elim Or.inl (fun draw => Or.inr (Or.inl draw)))
    exact different (eq.symm.trans selectedAt)) (by
    intro i inside delivered
    have rootAt := delivered.2.2.2
    apply different
    exact rootAt.symm.trans (scope i inside (Or.inr (Or.inr
      ⟨delivered.1,delivered.2.1,delivered.2.2.1,rfl⟩))))
  exact ⟨later,time.symm ▸ nextRoot⟩

private theorem BernsteinSamplerArchive.native_transcript
    {P : OnlineProgram} {slots decomposition callback resume n m T strength maxBirth : ℕ}
    {ε η : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : ArithmeticState} {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger unread
      (some (bernsteinSamplerAuthority P slots decomposition callback resume n m T ε G S full)))
    (b : PieceBatch) (member : b ∈ batches) (chosen : Fin (slots+1))
    (atSlot : ledger.slot b.start.key = chosen.val) :
    childYieldCount (ledger.paused b.start.key).history = (ledger.paused b.start.key).outputs.length ∧
      ∀ i < (ledger.paused b.start.key).history.2.2.length,
        full chosen i = replayTape (ledger.paused b.start.key).history i := by
  obtain ⟨fit,native,_,authority⟩ := archive b member
  obtain ⟨sourceFits,_,sourceTape⟩ := authority
  have sameSlot : (⟨ledger.slot b.start.key,sourceFits⟩ : Fin (slots+1)) = chosen := Fin.ext atSlot
  have tape := sourceTape.trans (congrArg full sameSlot)
  constructor
  · rw [native.saved.saved]
    exact visitObservation_bernsteinParked_ordinal (sampledRefreshProgram strength)
      b.start.parent.length b.start.live.length b.start.live.length η b.start.live true
      native.strategy native.tape native.saved.tick native.saved.live.1 native.saved.live.2.1 native.saved.live.2.2
  · have recorded := visitObservation_bernsteinParkedTape (sampledRefreshProgram strength)
      b.start.parent.length b.start.live.length b.start.live.length η b.start.live true
      native.strategy native.tape native.saved.tick native.saved.live.1 native.saved.live.2.1 native.saved.live.2.2
    intro i inside
    rw [native.saved.saved] at inside ⊢
    exact (congrFun tape i).symm.trans (recorded i inside)


private theorem visitObservation_onlineStep_control_register : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (r : ℕ)
    («protected» : ∀ op, P[s.machine.pc]? = some op → destination op ≠ some (false,r)),
    (onlineStep P n m b T ε G dec S ω s).machine.nr r = s.machine.nr r) :=
  scheduler_child_context_specifications.2.2.2.1

private theorem bernsteinRouted_control_register (P : OnlineProgram) (slots n m T r ticks : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (state : InteractionState × (Fin (slots+1) → BucketTape))
    («protected» : ∀ i < ticks, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] state).1
      ∀ op, P[q.machine.pc]? = some op → destination op ≠ some (false,r)) :
    ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] state).1.machine.nr r = state.1.machine.nr r := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  induction ticks with
  | zero => rfl
  | succ ticks ih =>
    let q := step^[ticks] state
    have safe := «protected» ticks (by omega)
    have old := ih (fun i hi => «protected» i (by omega))
    have one : (step q).1.machine.nr r = q.1.machine.nr r := by
      by_cases draw : q.1 ∈ schedulerDrawStates P
      · simpa only [step,bernsteinRoutedStep,optionalSchedulerDraw,if_pos draw,routedTapeStep] using
          visitObservation_onlineStep_control_register P n m 0 T ε G false S
            (fun _ => (popActivationTape (schedulerActiveSlot slots q.1) q.2).1) q.1 r safe
      · simpa only [step,bernsteinRoutedStep,optionalSchedulerDraw,if_neg draw] using
          visitObservation_onlineStep_control_register P n m 0 T ε G false S (fun _ => 0) q.1 r safe
    rw [Function.iterate_succ_apply']
    exact one.trans old

private theorem op_length (entry : ℕ → ℕ) (coordinator pc : ℕ) (op : OnlineInstruction) :
    (schedulerChildOp entry coordinator pc op).length = width op := by
  cases op with
  | core op => cases op <;> simp [width,schedulerChildOp,contextAccessBlock,compileChildOp]
  | _ => simp [width,schedulerChildOp,compileChildOp,childPauseCode,virtualReadCode]

private theorem blocks_length (entry : ℕ → ℕ) (coord pc : ℕ) (ops : OnlineProgram) :
    (blocks entry coord pc ops).length = (ops.map width).sum := by
  induction ops generalizing pc with
  | nil => simp [blocks]
  | cons op rest ih =>
    simpa [blocks,List.mapIdx_cons,op_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using congrArg (width op + ·) (ih (pc+1))

private theorem schedulerChildOp_preserves_context
    (entry : ℕ → ℕ) (callback pc : ℕ) (op : OnlineInstruction) :
    ∀ fetched ∈ schedulerChildOp entry callback pc op, destination fetched ≠ some (false,1) := by
  cases op with
  | core op =>
    cases op <;> simp [schedulerChildOp,contextAccessBlock,plainHooks,compileChildOp,childContextMemoryCode,
      dataPrelude,dataTail,childDataAddressCode,contextMemoryCode,contextAddressCode,contextAccess,
      registerLoadTail,appendStoreLogCode,List.map_append,List.forall_mem_append,relocateBranch,
      destination,writtenRegister,childReg] <;> omega
  | inputNat _ _ | inputReal _ _ | updateNat _ _ | updateReal _ _ | uniform _ | yield =>
    simp [schedulerChildOp,compileChildOp,virtualReadCode,childPauseCode,destination,writtenRegister,childReg] <;> omega

private theorem compiledSchedulerChild_preserves_context
    (lead tail child : OnlineProgram) (callback pc : ℕ)
    (above : lead.length ≤ pc) (inside : pc < schedulerChildEntry lead.length child child.length)
    {op : OnlineInstruction} (fetch : (compiledSchedulerChild lead callback child tail)[pc]? = some op) :
    destination op ≠ some (false,1) := by
  let body := blocks (schedulerChildEntry lead.length child) callback 0 child
  have endAddress : schedulerChildEntry lead.length child child.length = lead.length+body.length := by
    simp [schedulerChildEntry,body,blocks_length]
  have index : pc-lead.length < body.length := by rw [endAddress] at inside; omega
  have found : (compiledSchedulerChild lead callback child tail)[pc]? = some body[pc-lead.length] := by
    unfold compiledSchedulerChild
    change (lead++body++[.core .halt]++tail)[pc]? = _
    rw [List.append_assoc,List.append_assoc,List.getElem?_append_right above,
      List.getElem?_append_left index,List.getElem?_eq_getElem index]
  have member : op ∈ body := (Option.some.inj (found.symm.trans fetch)) ▸ List.getElem_mem _
  unfold body blocks at member
  obtain ⟨code, hCode, hOp⟩ := List.mem_flatten.mp member
  obtain ⟨j,_,eq⟩ := List.mem_mapIdx.mp hCode
  rw [← eq] at hOp
  exact schedulerChildOp_preserves_context _ _ _ _ _ hOp

private theorem SchedulerPrivateVisit.context_before_callback
    {lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[mount] start).1.machine.nr 1 = selected) :
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] start).1.machine.nr 1 = selected := by
  let P := compiledSchedulerChild lead callback child tail
  let step := bernsteinRoutedStep slots P n m T ε G S
  intro i after before
  have steady := bernsteinRouted_control_register P slots n m T 1 (i-mount) ε G S (step^[mount] start)
  have same := steady (by
    intro j hj
    dsimp only
    rw [← Function.iterate_add_apply]
    intro op fetched
    obtain ⟨above,inside⟩ := visit.nativeWindow (j+mount) (by omega) (by omega)
    exact compiledSchedulerChild_preserves_context lead tail child callback _ above inside fetched)
  change (step^[i] start).1.machine.nr 1 = selected
  rw [show i = i-mount+mount by omega, Function.iterate_add_apply]
  exact same.trans mounted

private theorem SchedulerPrivateVisit.context_of_layout
    {P lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected) :
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected := by
  subst P
  exact visit.context_before_callback mounted

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main.Reduction

private theorem AdaptiveRefresh.Main.Reduction.scheduler_visit_observation_specifications :
  (∀ {P : OnlineProgram} {slots decomposition piece n m T time mount callback lo hi ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {slot : Fin (slots+1)}
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[time]
      (({G := G} : InteractionState),full) = (s,unread))
    (visit : SchedulerPrivateVisit (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks)
    (rootOutside : decomposition < lo ∨ hi ≤ decomposition) (pieceOutside : piece < lo ∨ hi ≤ piece)
    (callbackAt : callback = decomposition ∨ callback = piece),
    let monitored i := bernsteinMonitorAt P slots decomposition piece n m T ε G S full i
    let before := (monitored (mount+time)).1.2
    (monitored (visit.index+1+time)).1.2 = Function.update before slot (before slot+1)) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (slot : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback,resume])
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = slot.val),
    let state i := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
    (∀ i < ticks, (state i ∈ schedulerPauseEvent decomposition callback ∨
      state i ∈ schedulerDrawStates P ∨ state i ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots (state i))) →
      schedulerActiveSlot slots (state i) = slot) ∧
    (∀ i < ticks, (state i).machine.pc ≠ resume)) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {s : InteractionState} {unread : Fin (slots+1) → BucketTape}
    (selected : Fin (slots+1))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback])
    (delivery : ∀ i < mount,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      q.machine.pc = resume → q.machine.nr 1 = selected.val)
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = selected.val),
    ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition callback ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = selected) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {regs : List (Bool × ℕ)} {before after : List PieceBatch}
    {prior : SchedulerLiveLedger regs before s.machine} {root selected : Fin (slots+1)} {history : History}
    (children : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full s prior unread)
    (parked : BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      root history children.time)
    (different : root ≠ selected)
    (returned : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (retained : ∀ b ∈ after, returned.slot b.start.key ≠ selected.val → ∃ a ∈ before,
      returned.slot b.start.key = prior.slot a.start.key ∧
        (returned.paused b.start.key).history = (prior.paused a.start.key).history)
    (updated : ∀ b ∈ after, returned.slot b.start.key = selected.val →
        BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
          selected (returned.paused b.start.key).history (ticks+children.time))
    (allocation : s.machine.nr 59 ≤
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (active : selected.val <
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59)
    (scope : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      (q ∈ schedulerPauseEvent decomposition callback ∨ q ∈ schedulerDrawStates P ∨
        q ∈ schedulerLiveEntry slots resume (schedulerActiveSlot slots q)) → schedulerActiveSlot slots q = selected),
    let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    BernsteinPublicObservations P slots decomposition callback resume n m T ε G S full
      t.1 returned t.2 root history) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T strength maxBirth : ℕ}
    {ε η : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : ArithmeticState} {regs : List (Bool × ℕ)} {batches : List PieceBatch}
    {ledger : SchedulerLiveLedger regs batches s}
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ledger unread
      (some (bernsteinSamplerAuthority P slots decomposition callback resume n m T ε G S full)))
    (b : PieceBatch) (member : b ∈ batches) (chosen : Fin (slots+1))
    (atSlot : ledger.slot b.start.key = chosen.val),
    childYieldCount (ledger.paused b.start.key).history = (ledger.paused b.start.key).outputs.length ∧
      ∀ i < (ledger.paused b.start.key).history.2.2.length,
        full chosen i = replayTape (ledger.paused b.start.key).history i) ∧
  (∀ {P lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (layout : P = compiledSchedulerChild lead callback child tail)
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots P n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] start).1.machine.nr 1 = selected) :=
  ⟨@SchedulerPrivateVisit.absolute_count,
    @SchedulerChildVisit.monitorScope,
    @SchedulerChildVisit.monitorScope_with_delivery,
    @BernsteinPublicObservations.advance_sampler,
    @BernsteinSamplerArchive.native_transcript,
    @SchedulerPrivateVisit.context_of_layout⟩
end

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation
open private capacityLogFactor additiveScaleConstant from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters
open VehicleRoutingSurvey.Routing Classical
open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
open VehicleRoutingSurvey.Routing Classical AdaptiveRefresh.Main.RAMImplementation

private abbrev propositionOf {P : Prop} (_ : P) : Prop := P

set_option linter.defProp false in
private def bundleWitness :=
  And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_source_checkpoint_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_sampler_archive_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_resource_bound_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_replay_invariant_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_slot_observation_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_lifetime_accounting_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_sampler_geometry_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_replay_publication_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_public_checkpoint_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_delivery_certificate_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_ledger_observation_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_certified_publication_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_replay_reach_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_resume_delivery_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_publish_checkpoint_specifications)
    (@AdaptiveRefresh.Main.Reduction.scheduler_visit_observation_specifications)))))))))))))))

theorem solution : propositionOf bundleWitness := bundleWitness

#print axioms solution
