-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_report_routing_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T13:50:32.152886+00:00
-- url     : https://prove2.me/submissions/1734f242-dbb4-450e-ad7e-f55f0d5d04ee

import Theorems.hex_9a.hex_f2.Thm_AdaptiveRefresh_Main_Reduction_scheduler_pass_invariant_specifications
import Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant
import Definitions.hex_68.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootReportRestore
import Definitions.hex_dc.hex_cb.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReplayInput
import Theorems.hex_43.hex_6c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_report_execution
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_49.hex_3e.Thm_AdaptiveRefresh_Main_Reduction_tape_replay_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

private theorem reportRouting_coreFetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem reportRouting_stepDraws : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length]) :=
  tape_replay_specifications.2.2.2.1

private theorem reportRouting_drawCountMono : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.1

private theorem reportRouting_noDraw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem isolatedInitialReport_run (pre post : OnlineProgram) (code : List ArithmeticInstruction)
    (n m T ticks : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) :
    let isolated : OnlineProgram := List.replicate pre.length (.core .halt) ++ code.map .core
    let run := onlineStep isolated n m 0 T ε G false S ω
    let linked := onlineStep (pre++code.map .core++post) n m 0 T ε G false S ω
    let stop := run^[ticks] s
    stop.done = false → stop.machine.halted = false →
      (∀ i ≤ ticks, linked^[i] s = run^[i] s) ∧
      ∀ i < ticks, pre.length ≤ (run^[i] s).machine.pc ∧ (run^[i] s).machine.pc < pre.length+code.length := by
  dsimp only
  intro finished live
  let isolated : OnlineProgram := List.replicate pre.length (.core .halt) ++ code.map .core
  let run := onlineStep isolated n m 0 T ε G false S ω
  let linked := onlineStep (pre++code.map .core++post) n m 0 T ε G false S ω
  have active (i : ℕ) (hi : i ≤ ticks) : (run^[i] s).done = false ∧ (run^[i] s).machine.halted = false := by
    let q := run^[i] s
    have remains (idle : q.done = true ∨ q.machine.halted = true) : run q = q := by
      rcases idle with done | halted
      · simp [run,onlineStep,done]
      · simp [run,onlineStep,halted]
    have noIdle : ¬ (q.done = true ∨ q.machine.halted = true) := by
      intro idle
      have fixed (j : ℕ) : run^[j] q = q := by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply',ih,remains idle]
      have finalAt : run^[ticks] s = q := by
        rw [show ticks = (ticks-i)+i by omega,Function.iterate_add_apply]
        exact fixed _
      rw [finalAt] at finished live
      rcases idle with done | halted
      · simp [finished] at done
      · simp [live] at halted
    exact ⟨Bool.eq_false_of_not_eq_true (fun h => noIdle (.inl h)),
      Bool.eq_false_of_not_eq_true (fun h => noIdle (.inr h))⟩
  have interval (i : ℕ) (hi : i < ticks) : pre.length ≤ (run^[i] s).machine.pc ∧
      (run^[i] s).machine.pc < pre.length+code.length := by
    let q := run^[i] s
    obtain ⟨running,alive⟩ := active i hi.le
    change q.done = false at running
    change q.machine.halted = false at alive
    have next := (active (i+1) (by omega)).2
    rw [Function.iterate_succ_apply'] at next
    change (run q).machine.halted = false at next
    constructor
    · by_contra! below
      have fetch : isolated[q.machine.pc]? = some (.core .halt) := by
        unfold isolated
        rw [List.getElem?_append_left (by simpa using below)]
        exact List.getElem?_replicate_of_lt below
      simp [run,onlineStep,arithmeticStep,onlineCoreCode,fetch,running,alive] at next
    · by_contra! past
      have fetch : isolated[q.machine.pc]? = none := by
        apply List.getElem?_eq_none_iff.mpr
        simpa [isolated] using past
      simp [run,onlineStep,fetch,running,alive] at next
  refine ⟨?_,interval⟩
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    let q := run^[i] s
    obtain ⟨lower,upper⟩ := interval i (by omega)
    obtain ⟨running,alive⟩ := active i (by omega)
    change q.done = false at running
    change q.machine.halted = false at alive
    change pre.length ≤ q.machine.pc at lower
    change q.machine.pc < pre.length+code.length at upper
    have index : q.machine.pc-pre.length < code.length := by omega
    have physical : isolated[q.machine.pc]? = some (.core code[q.machine.pc-pre.length]) := by
      unfold isolated
      rw [List.getElem?_append_right (by simpa using lower),List.length_replicate,List.getElem?_map,
        List.getElem?_eq_getElem index]
      rfl
    have installed : (pre++code.map .core++post)[q.machine.pc]? = some (.core code[q.machine.pc-pre.length]) := by
      rw [List.append_assoc,List.getElem?_append_right lower,List.getElem?_append_left (by simpa using index),
        List.getElem?_map,List.getElem?_eq_getElem index]
      rfl
    change linked q = run q
    rw [show linked q = _ from reportRouting_coreFetch _ n m 0 T ε G false S ω q _ running alive installed,
      show run q = _ from reportRouting_coreFetch _ n m 0 T ε G false S ω q _ running alive physical]
    have linkedCore : (onlineCoreCode (pre++code.map .core++post))[q.machine.pc]? =
        some code[q.machine.pc-pre.length] := by
      rw [onlineCoreCode,List.getElem?_map,installed] <;> rfl
    have isolatedCore : (onlineCoreCode isolated)[q.machine.pc]? =
        some code[q.machine.pc-pre.length] := by
      rw [onlineCoreCode,List.getElem?_map,physical] <;> rfl
    simp only [arithmeticStep,alive,Bool.false_eq_true,if_false,linkedCore,isolatedCore]


private theorem initialReport_step_preserves_registers (code : List ArithmeticInstruction)
    (q : ArithmeticState) (op : ArithmeticInstruction) (live : q.halted = false)
    (fetch : code[q.pc]? = some op) :
    (∀ r, naturalDestination op ≠ some r → (arithmeticStep code q).nr r = q.nr r) ∧
    (∀ r, realDestination op ≠ some r → (arithmeticStep code q).rr r = q.rr r) := by
  constructor
  · intro r safe
    cases op <;> simp_all [arithmeticStep,naturalDestination,Function.update_apply,Ne.symm]
  · intro r safe
    cases op <;> simp_all [arithmeticStep,realDestination,Function.update_apply,Ne.symm]

set_option maxRecDepth 4096 in
private theorem initialReport_reserved_registers (base replay : ℕ) :
    ∀ op ∈ schedulerInitialReportCode base replay,
      (∀ r ∈ ([38,41,57,58,61] : List ℕ), naturalDestination op ≠ some r) ∧ realDestination op ≠ some 62 := by
  have reserved : (schedulerInitialReportCode base replay).all (fun op =>
      ([38,41,57,58,61] : List ℕ).all (fun r => decide (naturalDestination op ≠ some r)) &&
        decide (realDestination op ≠ some 62)) = true := by rfl
  intro op inside
  have «protected» := List.all_eq_true.mp reserved op inside
  obtain ⟨natural,real⟩ := Bool.and_eq_true_iff.mp «protected»
  exact ⟨fun r member => of_decide_eq_true (List.all_eq_true.mp natural r member),of_decide_eq_true real⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 900000 in

private theorem schedulerInitialReport_routed (pre post : OnlineProgram)
    (replay childPC bits floor slots n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (edits : List PieceEdit) (final : List ExpanderPiece)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (source : SchedulerFrameCursor pre.length childPC bits 1 floor rows edits s)
    (decoded : decodeEdits rows.length rows = some edits)
    (editsValid : applyPieceEdits [] edits = some final)
    (empty : SchedulerEmptyLedger s.machine)
    (space : rows.length+4 ≤ 2^bits) :
    let P := pre++(schedulerInitialReportCode pre.length replay).map .core++post
    let pieces := edits.foldl advancePieceBatches []
    let step := optionalSchedulerDraw (schedulerDrawStates P)
      (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7,
      let t := step^[ticks] (s,tapes)
      SchedulerInitialReplayInput replay childPC bits floor pieces t.1 ∧
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 1 ∧
      SchedulerSavedInitialReport s.machine t.1.machine ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.1.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.1.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.1.machine.nm i = s.machine.nm i ∧ t.1.machine.rm i = s.machine.rm i) ∧
      (∀ i < ticks, let q := (step^[i] (s,tapes)).1
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+(schedulerInitialReportCode pre.length replay).length) ∧
      (∀ r ∈ ([38,41,57,58,61] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧ t.1.machine.rr 62 = s.machine.rr 62 := by
  let isolated : OnlineProgram := List.replicate pre.length (.core .halt)
  have isolatedSource : SchedulerFrameCursor isolated.length childPC bits 1 floor rows edits s := by
    simpa only [isolated,List.length_replicate] using source
  obtain ⟨ticks,cost,entry,status,tag,real,words,outside,fresh,low⟩ :=
    scheduler_initial_report_execution isolated [] replay childPC bits floor n m T ε G rows S ω edits final s
      isolatedSource decoded editsValid empty space
  simp only [isolated,List.length_replicate,List.append_nil] at entry status tag real words outside fresh low
  have isolatedFinished := (congrArg InteractionState.done status).trans source.running
  have ⟨equal,within⟩ := isolatedInitialReport_run pre post (schedulerInitialReportCode pre.length replay)
    n m T ticks ε G S ω s isolatedFinished entry.live
  rw [← equal ticks le_rfl] at entry status tag real words outside fresh low
  let P := pre++(schedulerInitialReportCode pre.length replay).map .core++post
  have noDraw := congrArg (fun z : InteractionState => z.history.2.2) status
  have routed := reportRouting_noDraw slots P n m T ε G S s tapes ω ticks noDraw
  let run := onlineStep P n m 0 T ε G false S ω
  let code := schedulerInitialReportCode pre.length replay
  have «protected» (j : ℕ) (hj : j ≤ ticks) :
      (∀ r ∈ ([38,41,57,58,61] : List ℕ), (run^[j] s).machine.nr r = s.machine.nr r) ∧
      (run^[j] s).machine.rr 62 = s.machine.rr 62 := by
    induction j with
    | zero => exact ⟨fun _ _ => rfl,rfl⟩
    | succ j ih =>
      let q := run^[j] s
      have position := within j (by omega)
      rw [← equal j (by omega)] at position
      change pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+code.length at position
      have idx : q.machine.pc-pre.length < code.length := by omega
      let op := code[q.machine.pc-pre.length]
      have fetch : P[q.machine.pc]? = some (.core op) := by
        unfold P
        rw [List.append_assoc,List.getElem?_append_right position.1,
          List.getElem?_append_left (by rw [List.length_map]; exact idx),List.getElem?_map,List.getElem?_eq_getElem idx]
        rfl
      obtain ⟨nat,real⟩ := initialReport_reserved_registers pre.length replay _ (List.getElem_mem idx)
      change ∀ r ∈ ([38,41,57,58,61] : List ℕ), naturalDestination op ≠ some r at nat
      change realDestination op ≠ some 62 at real
      obtain ⟨priorNat,priorReal⟩ := ih (by omega)
      have core : (onlineCoreCode P)[q.machine.pc]? = some op := by simp [onlineCoreCode,fetch]
      rw [Function.iterate_succ_apply']
      change (∀ r ∈ ([38,41,57,58,61] : List ℕ), (run q).machine.nr r = s.machine.nr r) ∧
        (run q).machine.rr 62 = s.machine.rr 62
      by_cases idle : q.done = true ∨ q.machine.halted = true
      · have stopped : run q = q := by simp only [run,onlineStep,idle,if_pos]
        rw [stopped]
        exact ⟨priorNat,priorReal⟩
      have running : q.done = false := Bool.eq_false_of_not_eq_true fun h => idle (.inl h)
      have alive : q.machine.halted = false := Bool.eq_false_of_not_eq_true fun h => idle (.inr h)
      have executed : run q = {q with machine := arithmeticStep (onlineCoreCode P) q.machine,work := q.work+1} :=
        reportRouting_coreFetch P n m 0 T ε G false S ω q op running alive fetch
      have same := initialReport_step_preserves_registers (onlineCoreCode P) q.machine op alive core
      rw [executed]
      exact ⟨fun r inSet => (same.1 r (nat r inSet)).trans (priorNat r inSet),
        (same.2 62 real).trans priorReal⟩
  refine ⟨ticks,cost,?_⟩
  dsimp only
  rw [routed]
  obtain ⟨control,seed⟩ := «protected» ticks le_rfl
  refine ⟨entry,status,rfl,tag,⟨entry.width.trans source.width.symm,entry.offset.trans source.offset.symm,?_,?_,?_⟩,fresh,low,?_,control,seed⟩
  · have len : s.machine.nm (initialReportCell bits floor 1 0) = rows.length := by
      rw [← source.buffer]
      simp [readOutput,activeChildState,contextBankView,initialReportCell,source.slot,source.width,source.offset]
    simpa only [source.width,source.offset,len] using words
  · have len : s.machine.nm (initialReportCell bits floor 1 0) = rows.length := by
      rw [← source.buffer]
      simp [readOutput,activeChildState,contextBankView,initialReportCell,source.slot,source.width,source.offset]
    simpa only [source.width,source.offset,len] using outside
  · rw [real]
  · intro i hi
    have noDrawAt : ((onlineStep P n m 0 T ε G false S ω)^[i] s).history.2.2 = s.history.2.2 := by
      have draws : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2.length = s.history.2.2.length :=
        congrArg List.length noDraw
      have lengths : ∀ j ≤ ticks, ((onlineStep P n m 0 T ε G false S ω)^[j] s).history.2.2.length = s.history.2.2.length := by
        intro j bound
        have lower := reportRouting_drawCountMono P n m 0 T ε G false S ω s (Nat.zero_le j)
        have upper := reportRouting_drawCountMono P n m 0 T ε G false S ω s bound
        change s.history.2.2.length ≤ (run^[j] s).history.2.2.length at lower
        change (run^[j] s).history.2.2.length ≤ (run^[ticks] s).history.2.2.length at upper
        change (run^[ticks] s).history.2.2.length = s.history.2.2.length at draws
        rw [draws] at upper
        exact Nat.le_antisymm upper lower
      induction i with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        rcases reportRouting_stepDraws P n m 0 T ε G false S ω ((onlineStep P n m 0 T ε G false S ω)^[j] s) with quiet | drawsAt
        · rw [quiet,ih (by omega)]
        · have contradiction := lengths (j+1) (by omega)
          rw [Function.iterate_succ_apply',drawsAt,List.length_append,List.length_singleton,lengths j (by omega)] at contradiction
          omega
    rw [reportRouting_noDraw slots P n m T ε G S s tapes ω i noDrawAt, equal i hi.le]
    exact within i hi

private theorem schedulerInitialReport_cost (bits : ℕ) (edits : List PieceEdit)
    {backup collect emit restore total : ℕ}
    (backupCost : backup ≤ 24+4*bits+7*(3*frameRecordCount edits+1))
    (collectCost : collect ≤ 16*bits+52+(edits.map fun e => (16*bits+120)*pieceEditRecords e).sum)
    (emitCost : emit ≤ 20+(edits.map fun e => (8*bits+60)*pieceEditRecords e).sum)
    (restoreCost : restore ≤ 60+16*bits+7*(3*frameRecordCount edits+1))
    (totalCost : total ≤ backup+collect+emit+restore+4) :
    total ≤ 512*(bits+1)*(frameRecordCount edits+1) := by
  have distribute (rate : ℕ) : (edits.map fun e => rate*pieceEditRecords e).sum =
      rate*frameRecordCount edits := by
    clear backupCost collectCost emitCost restoreCost
    induction edits with
    | nil => simp [frameRecordCount]
    | cons e rest ih =>
      simp only [List.map_cons,List.sum_cons,frameRecordCount] at ih ⊢
      rw [ih,Nat.mul_add]
  rw [distribute] at collectCost emitCost
  have linear := Nat.mul_le_mul_right (frameRecordCount edits) (show 24*bits+222 ≤ 512*(bits+1) by omega)
  have fixed : 36*bits+174 ≤ 512*(bits+1) := by omega
  rw [Nat.mul_add,Nat.mul_one]
  nlinarith

private theorem SchedulerInitialReplayInput.start {entry childPC bits floor : ℕ}
    {pieces : List PieceBatch} {s : InteractionState}
    (ready : SchedulerInitialReplayInput entry childPC bits floor pieces s)
    (room : 1 < 2^bits)
    (regs : List (Bool × ℕ)) :
    let rows := readOutput (activeChildState s.machine childPC)
    let edits := initialSamplerEdits pieces
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s) := by
  let rows := readOutput (activeChildState s.machine childPC)
  let edits := initialSamplerEdits pieces
  exact scheduler_pass_invariant_specifications.{0}.1 regs entry childPC bits floor rows edits s
    ready.output ready.registry ready.unallocated ready.pc ready.live ready.running rfl ready.slot ready.width
    ready.offset ready.stride ready.count ready.cursor ready.report room

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

theorem solution :
  (∀ (pre post : OnlineProgram)
    (replay childPC bits floor slots n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (edits : List PieceEdit) (final : List ExpanderPiece)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (source : SchedulerFrameCursor pre.length childPC bits 1 floor rows edits s)
    (decoded : decodeEdits rows.length rows = some edits)
    (editsValid : applyPieceEdits [] edits = some final)
    (empty : SchedulerEmptyLedger s.machine)
    (space : rows.length+4 ≤ 2^bits),
    let P := pre++(schedulerInitialReportCode pre.length replay).map .core++post
    let pieces := edits.foldl advancePieceBatches []
    let step := optionalSchedulerDraw (schedulerDrawStates P)
      (fun q x => onlineStep P n m 0 T ε G false S (fun _ => x) q)
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7,
      let t := step^[ticks] (s,tapes)
      SchedulerInitialReplayInput replay childPC bits floor pieces t.1 ∧
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 1 ∧
      SchedulerSavedInitialReport s.machine t.1.machine ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.1.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.1.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.1.machine.nm i = s.machine.nm i ∧ t.1.machine.rm i = s.machine.rm i) ∧
      (∀ i < ticks, let q := (step^[i] (s,tapes)).1
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+(schedulerInitialReportCode pre.length replay).length) ∧
      (∀ r ∈ ([38,41,57,58,61] : List ℕ), t.1.machine.nr r = s.machine.nr r) ∧ t.1.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (bits : ℕ) (edits : List PieceEdit)
    {backup collect emit restore total : ℕ}
    (backupCost : backup ≤ 24+4*bits+7*(3*frameRecordCount edits+1))
    (collectCost : collect ≤ 16*bits+52+(edits.map fun e => (16*bits+120)*pieceEditRecords e).sum)
    (emitCost : emit ≤ 20+(edits.map fun e => (8*bits+60)*pieceEditRecords e).sum)
    (restoreCost : restore ≤ 60+16*bits+7*(3*frameRecordCount edits+1))
    (totalCost : total ≤ backup+collect+emit+restore+4),
    total ≤ 512*(bits+1)*(frameRecordCount edits+1)) ∧
  (∀ {entry childPC bits floor : ℕ}
    {pieces : List PieceBatch} {s : InteractionState}
    (ready : SchedulerInitialReplayInput entry childPC bits floor pieces s)
    (room : 1 < 2^bits)
    (regs : List (Bool × ℕ)),
    let rows := readOutput (activeChildState s.machine childPC)
    let edits := initialSamplerEdits pieces
    Nonempty (SchedulerPassInvariant regs entry childPC bits 1 floor rows
      ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s)) :=
  ⟨@schedulerInitialReport_routed, @schedulerInitialReport_cost, @SchedulerInitialReplayInput.start⟩

#print axioms solution
