-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_installed_runs_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T18:06:39.955806+00:00
-- url     : https://prove2.me/submissions/a22efd52-3ec8-400f-ae17-5e2538d988ef

import Definitions.hex_48.hex_b7.Def_AdaptiveRefresh_Main_Reduction_SchedulerInstalledRunsBatch
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_ba.hex_95.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_launch_specifications
import Theorems.hex_aa.hex_3a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_layout_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_70.hex_e5.Thm_AdaptiveRefresh_Main_Reduction_scheduler_probability_specifications
import Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications
import Theorems.hex_06.hex_80.Thm_AdaptiveRefresh_Main_Reduction_child_memory_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_74.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_store_log_specifications
import Theorems.hex_96.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_yield_guard_specifications
import Theorems.hex_8d.hex_26.Thm_AdaptiveRefresh_Main_Reduction_scheduler_draw_law_specifications
import Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications
import Theorems.hex_3a.hex_be.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initialized_entry_specifications
import Theorems.hex_75.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_execution_specifications
import Theorems.hex_4d.hex_09.Thm_AdaptiveRefresh_Main_Reduction_scheduler_decomposer_input_specifications
import Theorems.hex_6e.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_configuration_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option linter.unusedVariables false

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportGates from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private initializedFront from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private registerLoadTail from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private scalePrefix from Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena
open private blocks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private contextAccessBlock from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private width from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private childBody from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private dataPrelude from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private dataTail from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory

private theorem scheduler_replay_edit_specifications : ((∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.remove key::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.remove key::rest)),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+56,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
      (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
      t.machine.nm = (if lastRemovalRank key (.remove key::rest) = frameRecordCount (.remove key::rest) then
        Function.update s.machine.nm (frameRemovalAddress bits floor key) 0 else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧ t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
      t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.create key parents edges::rest))
    (later : PieceEdit.remove key ∈ rest),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 8*bits+62
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
    (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+48
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = birth ∧ t.machine.halted = false ∧
    SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = root ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
    t.machine.nr 12 = 2*2^bits ∧
    t.machine.nr 28 + (parents.length+edges.length)*(3*t.machine.nr 12) =
      physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+38
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = erase ∧ t.machine.halted = false ∧
    t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧ t.machine.nr 60 = frameRecordCount rest ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j))) :=
  scheduler_replay_frame_batch_specifications.2.2.2.2.2.2.2.1

private theorem schedulerReplay_prepareBirth : (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+48
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = birth ∧ t.machine.halted = false ∧
    SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = root ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
    t.machine.nr 12 = 2*2^bits ∧
    t.machine.nr 28 + (parents.length+edges.length)*(3*t.machine.nr 12) =
      physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_replay_edit_specifications.2.2.1

private theorem schedulerReplay_prepareErase : (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+38
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = erase ∧ t.machine.halted = false ∧
    t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧ t.machine.nr 60 = frameRecordCount rest ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_replay_edit_specifications.2.2.2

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

private theorem bernsteinGuardedBlock_quiet : (∀ (pre code post : OnlineProgram) (slots n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (ticks : ℕ) (forbidden : List ℕ)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨ pre.length+code.length ≤ pc),
    let guarded := onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω
    let endpoint := guarded^[ticks] s
    let P := pre++code++post
    endpoint.done = false → endpoint.machine.halted = false → endpoint.history.2.2 = s.history.2.2 →
      BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread)) :=
  scheduler_quiet_control_specifications.2.1

private theorem schedulerBirthLaunch_ready : (∀ (pre post : OnlineProgram) (entry n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (parents : List ℕ) (piece : Graph)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let P := pre ++ schedulerBirthLaunchCode pre.length entry regs ++ post
    let inputTicks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let installTicks := 12*s.machine.nr 2+45
    let mountTicks := (regs.length+1)*(4*s.machine.nr 2+11)+4
    let ticks := mountTicks+(installTicks+inputTicks)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = entry ∧ t.machine.halted = false ∧
    activeChildState t.machine 0 = {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 (s.machine.rr 62)} ∧
    ChildInputArrays t.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[]) ∧
    ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
    t.machine.nr 1 = s.machine.nr 59 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 59 = s.machine.nr 59+1 ∧ t.machine.nr 37 = 0 ∧
    t.machine.nr 28 = s.machine.nr 28+(parents.length+piece.length)*(3*s.machine.nr 12) ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length piece.length ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 19+4+parents.length ≤ s.machine.nr 56 ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    (∀ j, j ∈ ([38,41,56,57,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    let head := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 0
    let d := s.machine.nr 41
    let nat := Function.update (Function.update (Function.update s.machine.nm
      (pieceContextAddress s.machine (s.machine.nr 27)) (s.machine.nr 59)) (head+d) head) (head+d+d) head
    let real := Function.update s.machine.rm (slotAddressOfRegister (atContext s.machine (s.machine.nr 59)) 2000) (s.machine.rr 62)
    (∀ i, s.machine.nr 56 ≤ i → t.machine.nm i = nat i ∧ t.machine.rm i = real i) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length piece.length)
      parents.length t.machine) :=
  scheduler_birth_launch_specifications.2.2

private theorem onlineRun_registers_supported : (∀ (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (initial : InteractionState) (supported : RegistersSupported regs initial.machine) (k : ℕ),
    RegistersSupported regs ((onlineStep P n m b T ε G dec S ω)^[k] initial).machine) :=
  scheduler_child_context_specifications.2.2.2.2.2.1

private theorem switchRegisters_le_withStrength : (∀ (decomposer child : OnlineProgram) (r : Bool × ℕ)
    (mem : r ∈ switchRegisters decomposer child),
    r ∈ switchRegistersWithStrength decomposer child) :=
  scheduler_child_context_specifications.2.2.1

private theorem installedRun_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem bernsteinInitializedScheduler_coordinator_blocks : (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let childEntry := entry+schedulerBodyLength decomposer
    let coordinator := childEntry+schedulerBodyLength child
    let targets := schedulerReturnTargets entry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    SchedulerBlockAt P coordinator (schedulerDecompositionCallback coordinator gate regs) ∧
    SchedulerBlockAt P loc.retire (schedulerRetireCode loc.retire loc.prepass) ∧
    SchedulerBlockAt P loc.erase (schedulerEraseCode loc.erase loc.resume regs) ∧
    SchedulerBlockAt P loc.birth (schedulerBirthLaunchCode loc.birth childEntry regs) ∧
    SchedulerBlockAt P loc.publish (schedulerPublishCode loc.publish loc.resume regs) ∧
    SchedulerBlockAt P loc.child ((schedulerParkCode loc.child regs).map .core ++
      (schedulerReconcileCode loc.reconcile loc.replay).map .core) ∧
    SchedulerBlockAt P loc.resume ((resumeDispatchCode loc.resume targets).map .core) ∧
    SchedulerBlockAt P loc.prepass ((schedulerFramePrepassCode loc.prepass loc.retire loc.replay).map .core) ∧
    SchedulerBlockAt P loc.replay ((schedulerFrameReplayCode loc.replay (gate+2) loc.erase loc.birth).map .core)) :=
  scheduler_initialized_layout_specifications.1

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

private theorem schedulerBlock_instruction
    {P pre block post : OnlineProgram} (layout : P = pre++block++post)
    {test : ArithmeticInstruction → Prop}
    (scope : ∀ inst ∈ block, ∃ op : ArithmeticInstruction, inst = .core op ∧ test op)
    {pc : ℕ} (lower : pre.length ≤ pc) (upper : pc < pre.length+block.length) :
    ∃ op : ArithmeticInstruction, P[pc]? = some (.core op) ∧ test op := by
  have inside : pc-pre.length < block.length := by omega
  obtain ⟨op,instruction,unchanged⟩ := scope _ (List.getElem_mem (l := block) inside)
  refine ⟨op,?_,unchanged⟩
  rw [layout,List.append_assoc,List.getElem?_append_right lower,List.getElem?_append_left inside,
    List.getElem?_eq_getElem inside,instruction]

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

/-- The parked decomposer's input buffers accompany its native
continuation. Publication changes only the physical program counter. -/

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

private theorem onlineStep_strength (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    («protected» : ∀ op, P[s.machine.pc]? = some op → destination op ≠ some (true,62)) :
    (onlineStep P n m 0 T ε G false S ω s).machine.rr 62 = s.machine.rr 62 := by
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,stopped]
  have running : s.done = false := by cases h : s.done <;> simp_all
  have live : s.machine.halted = false := by cases h : s.machine.halted <;> simp_all
  cases fetch : P[s.machine.pc]? with
  | none => simp [onlineStep,stopped,fetch]
  | some op =>
    have unused := «protected» op fetch
    cases op with
    | core op =>
      rw [installedRun_onlineStep_core_fetch P n m 0 T ε G false S ω s op running live fetch]
      have core : (onlineCoreCode P)[s.machine.pc]? = some op := by simp [onlineCoreCode,fetch]
      cases op <;> simp_all [arithmeticStep,destination,writtenRegister,Function.update_apply] <;>
        first | (intro equal; exact («protected» equal.symm).elim) | (split <;> rfl) | omega
    | yield =>
      simp only [onlineStep,stopped,if_false,fetch]
      repeat' first | rfl | split
    | _ => simp_all [onlineStep,destination,Function.update_apply] <;>
        first | (intro equal; exact («protected» equal.symm).elim) | (split <;> rfl) | omega

private theorem childInstruction_strength (entry : ℕ → ℕ) (callback pc : ℕ) (op : OnlineInstruction) :
    ∀ word ∈ schedulerChildOp entry callback pc op, destination word ≠ some (true,62) := by
  cases op with
  | core op =>
    cases op <;> simp [schedulerChildOp,contextAccessBlock,compileChildOp,childContextMemoryCode,
      dataPrelude,dataTail,childDataAddressCode,contextMemoryCode,contextAddressCode,contextAccess,
      registerLoadTail,appendStoreLogCode,List.map_append,List.forall_mem_append,relocateBranch,
      destination,writtenRegister,childReg] <;> omega
  | inputNat _ _ | inputReal _ _ | updateNat _ _ | updateReal _ _ | uniform _ | yield =>
    simp [schedulerChildOp,compileChildOp,virtualReadCode,childPauseCode,destination,writtenRegister,childReg] <;> omega

private theorem childFetch_strength (lead tail child : OnlineProgram) (callback pc : ℕ)
    (lower : lead.length ≤ pc) (upper : pc < schedulerChildEntry lead.length child child.length)
    {op : OnlineInstruction} (fetch : (compiledSchedulerChild lead callback child tail)[pc]? = some op) :
    destination op ≠ some (true,62) := by
  let body := blocks (schedulerChildEntry lead.length child) callback 0 child
  have endAddress : schedulerChildEntry lead.length child child.length = lead.length+body.length := by
    simp [schedulerChildEntry,body,blocks_length]
  have index : pc-lead.length < body.length := by rw [endAddress] at upper; omega
  have found : (compiledSchedulerChild lead callback child tail)[pc]? = some body[pc-lead.length] := by
    unfold compiledSchedulerChild
    change (lead++body++[.core .halt]++tail)[pc]? = _
    rw [List.append_assoc,List.append_assoc,List.getElem?_append_right lower,
      List.getElem?_append_left index,List.getElem?_eq_getElem index]
  have member : op ∈ body := (Option.some.inj (found.symm.trans fetch)) ▸ List.getElem_mem _
  unfold body blocks at member
  obtain ⟨code,occurs,seen⟩ := List.mem_flatten.mp member
  obtain ⟨j,_,eq⟩ := List.mem_mapIdx.mp occurs
  rw [← eq] at seen
  exact childInstruction_strength _ _ _ _ _ seen

/-- The native compiler shifts child real destinations above the
scheduler register bank. The recorded activation window suffices. -/
private theorem bernsteinNative_strength
    (lead tail child : OnlineProgram) (callback slots n m T ticks : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (window : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] (s,tapes)).1
      lead.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry lead.length child child.length) :
    ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[ticks] (s,tapes)).1.machine.rr 62 =
      s.machine.rr 62 := by
  let P := compiledSchedulerChild lead callback child tail
  let step := bernsteinRoutedStep slots P n m T ε G S
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let q := step^[k] (s,tapes)
    obtain ⟨lower,upper⟩ := window k (by omega)
    have safe (op : OnlineInstruction) (fetch : P[q.1.machine.pc]? = some op) :
        destination op ≠ some (true,62) :=
      childFetch_strength lead tail child callback _ lower upper fetch
    have one : (step q).1.machine.rr 62 = q.1.machine.rr 62 := by
      by_cases draw : q.1 ∈ schedulerDrawStates P
      · simpa only [step,bernsteinRoutedStep,optionalSchedulerDraw,if_pos draw,routedTapeStep] using
          onlineStep_strength P n m T ε G S
            (fun _ => (popActivationTape (schedulerActiveSlot slots q.1) q.2).1) q.1 safe
      · simpa only [step,bernsteinRoutedStep,optionalSchedulerDraw,if_neg draw] using
          onlineStep_strength P n m T ε G S (fun _ => 0) q.1 safe
    rw [Function.iterate_succ_apply']
    exact one.trans (ih fun i hi => window i (by omega))

private def sparesStrength (op : ArithmeticInstruction) : Bool :=
  decide (destination (.core op) ≠ some (true,62))

private theorem savedRegisters_spareStrength (base : ℕ) (regs : List (Bool × ℕ)) :
    (saveChildRegistersCode base regs).all sparesStrength = true := by
  induction regs generalizing base with
  | nil => rfl
  | cons reg rest ih =>
    obtain ⟨bank,j⟩ := reg
    have localCode : ((registerStoreCode bank j).map (relocateBranch base)).all sparesStrength = true := by
      cases bank <;> rfl
    simp only [saveChildRegistersCode,List.all_append,localCode,ih,Bool.and_self]

private theorem callbackInstruction_sparesStrength (base dispatch : ℕ) (regs : List (Bool × ℕ)) :
    ∀ word ∈ (schedulerParkCode base regs ++
      schedulerReconcileCode (base+14*regs.length+24) dispatch),
      destination (.core word) ≠ some (true,62) := by
  have metadata : ((metadataCode true).map (relocateBranch (base+14*regs.length))).all sparesStrength = true := rfl
  have reconcile : (schedulerReconcileCode (base+14*regs.length+24) dispatch).all sparesStrength = true := rfl
  have checked : (schedulerParkCode base regs ++
      schedulerReconcileCode (base+14*regs.length+24) dispatch).all sparesStrength = true := by
    simp only [schedulerParkCode,List.all_append,savedRegisters_spareStrength,metadata,reconcile,Bool.and_self]
  intro word member
  simpa [sparesStrength] using List.all_eq_true.mp checked word member

private theorem bernsteinCallback_strength
    (P pre post : OnlineProgram) (dispatch n m T ticks : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ ((schedulerParkCode pre.length regs ++
      schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map .core) ++ post)
    (window : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+
        ((schedulerParkCode pre.length regs ++ schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map
          OnlineInstruction.core).length) :
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.rr 62 = s.machine.rr 62 := by
  induction ticks with
  | zero => rfl
  | succ k ih =>
    obtain ⟨lower,upper⟩ := window k (by omega)
    obtain ⟨op,fetch,safe⟩ := schedulerBlock_instruction layout (fun inst member => by
      obtain ⟨word,inside,rfl⟩ := List.mem_map.mp member
      exact ⟨word,rfl,callbackInstruction_sparesStrength pre.length dispatch regs word inside⟩) lower upper
    rw [Function.iterate_succ_apply']
    exact (onlineStep_strength P n m T ε G S ω _ (fun actual site => by
      have same : actual = .core op := Option.some.inj (site.symm.trans fetch)
      rwa [same])).trans (ih fun i hi => window i (by omega))

/-- Physical register names consist of coordinator registers and the
translated registers that are saved when switching native contexts. -/


private theorem schedulerPhysicalRegisters_child {regs : List (Bool × ℕ)} {bank : Bool} {j : ℕ} :
    (bank,childReg j) ∈ schedulerPhysicalRegisters regs ↔ (bank,j) ∈ regs := by
  constructor
  · intro member
    rcases List.mem_append.mp member with low | native
    · obtain ⟨address,within,matchAt⟩ := List.mem_flatMap.mp low
      have room := List.mem_range.mp within
      simp only [List.mem_cons,List.not_mem_nil,or_false] at matchAt
      rcases matchAt with same | same <;>
        have index := congrArg Prod.snd same <;> dsimp [childReg] at index <;> omega
    · obtain ⟨⟨savedBank,savedIndex⟩,inside,same⟩ := List.mem_map.mp native
      have sameBank : savedBank = bank := congrArg Prod.fst same
      have sameIndex : savedIndex = j := Nat.add_left_cancel (congrArg Prod.snd same)
      rwa [sameBank,sameIndex] at inside
  · intro member
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(bank,j),member,rfl⟩)

private theorem schedulerPhysicalRegisters_low {regs : List (Bool × ℕ)} {bank : Bool} {j : ℕ}
    (low : j < 64) : (bank,j) ∈ schedulerPhysicalRegisters regs := by
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr low,by cases bank <;> simp⟩

private theorem schedulerChildOp_register_cover
    (entry : ℕ → ℕ) (callback pc : ℕ) (op : OnlineInstruction) (regs : List (Bool × ℕ))
    (native : ∀ name, destination op = some name → name ∈ regs)
    (word : OnlineInstruction) (fetched : word ∈ schedulerChildOp entry callback pc op)
    (name : Bool × ℕ) (written : destination word = some name) :
    name ∈ schedulerPhysicalRegisters regs := by
  have translated (bank : Bool) (j : ℕ) (writes : destination op = some (bank,j)) :
      (bank,childReg j) ∈ schedulerPhysicalRegisters regs :=
    schedulerPhysicalRegisters_child.mpr (native _ writes)
  have scratch (bank : Bool) (j : ℕ) (low : j < 64) :
      (bank,j) ∈ schedulerPhysicalRegisters regs := schedulerPhysicalRegisters_low low
  rcases name with ⟨bank,j⟩
  cases op with
  | core instruction =>
    cases instruction <;>
      simp [schedulerChildOp,contextAccessBlock,compileChildOp,childContextMemoryCode,
        dataPrelude,dataTail,childDataAddressCode,contextMemoryCode,contextAddressCode,contextAccess,
        registerLoadTail,appendStoreLogCode,List.map_append,List.mem_append,List.mem_map,relocateBranch,
        destination,writtenRegister,childReg] at fetched translated <;>
      aesop (add simp [destination,writtenRegister]) (add safe apply scratch) (add safe apply translated)
  | inputNat _ _ | inputReal _ _ | updateNat _ _ | updateReal _ _ | uniform _ | yield =>
    simp [schedulerChildOp,compileChildOp,virtualReadCode,childPauseCode,destination,writtenRegister,childReg] at fetched translated <;>
      aesop (add simp [destination,writtenRegister]) (add safe apply scratch) (add safe apply translated)

private theorem schedulerBody_register_cover (start callback : ℕ) (child : OnlineProgram)
    (regs : List (Bool × ℕ))
    (native : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs) :
    ∀ op ∈ childBody start callback child,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs := by
  intro op member name writes
  simp only [childBody,List.mem_append,List.mem_singleton] at member
  rcases member with part | sentinel
  · unfold blocks at part
    obtain ⟨code,occurs,seen⟩ := List.mem_flatten.mp part
    obtain ⟨i,inside,shape⟩ := List.mem_mapIdx.mp occurs
    rw [← shape] at seen
    exact schedulerChildOp_register_cover _ _ _ child[i] regs
      (native _ (List.getElem_mem inside)) op seen name writes
  · subst op
    simp [destination,writtenRegister] at writes

/-- An already certified native program can be placed between two covered
blocks without widening the physical register footprint. -/
private theorem compiledSchedulerChild_register_cover
    (lead tail child : OnlineProgram) (callback : ℕ) (regs : List (Bool × ℕ))
    (leading : ∀ op ∈ lead, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (following : ∀ op ∈ tail, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (native : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs) :
    ∀ op ∈ compiledSchedulerChild lead callback child tail,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs := by
  intro op member name writes
  have inBlock : op ∈ lead++childBody lead.length callback child++tail := by
    simpa only [compiledSchedulerChild,childBody,List.append_assoc] using member
  simp only [List.append_assoc,List.mem_append] at inBlock
  rcases inBlock with first | part | last
  · exact leading op first name writes
  · exact schedulerBody_register_cover _ _ child regs native op part name writes
  · exact following op last name writes

private theorem schedulerProgram_register_cover (front decomposer child coordinator : OnlineProgram)
    (onRoot onChild : ℕ) (regs : List (Bool × ℕ))
    (leading : ∀ op ∈ front, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (following : ∀ op ∈ coordinator, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (root : ∀ op ∈ decomposer, ∀ r, destination op = some r → r ∈ regs)
    (piece : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs) :
    ∀ op ∈ schedulerProgram front decomposer child coordinator onRoot onChild,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs := by
  intro op member name writes
  simp only [schedulerProgram,List.append_assoc,List.mem_append] at member
  rcases member with first | rootBody | childPart | last
  · exact leading op first name writes
  · exact schedulerBody_register_cover _ _ decomposer regs root op rootBody name writes
  · exact schedulerBody_register_cover _ _ child regs piece op childPart name writes
  · exact following op last name writes

/-- A write certificate for the physical program applies to every tape.
The virtual register support therefore holds at each routed checkpoint. -/
private theorem bernsteinRouted_registers_supported (P : OnlineProgram) (regs : List (Bool × ℕ))
    (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (time pc : ℕ) :
    RegistersSupported regs (activeChildState
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine pc) := by
  let step := bernsteinRoutedStep slots P n m T ε G S
  let state t := step^[t] (({G := G} : InteractionState),full)
  have physical (t : ℕ) : RegistersSupported (schedulerPhysicalRegisters regs) (state t).1.machine := by
    induction t with
    | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
    | succ t previous =>
      have preserve (x : ℝ) :
          RegistersSupported (schedulerPhysicalRegisters regs)
            (onlineStep P n m 0 T ε G false S (fun _ => x) (state t).1).machine := by
        simpa only [Function.iterate_one] using onlineRun_registers_supported P (schedulerPhysicalRegisters regs)
          tracked n m 0 T ε G false S (fun _ => x) (state t).1 previous 1
      change RegistersSupported (schedulerPhysicalRegisters regs)
        (step^[t+1] (({G := G} : InteractionState),full)).1.machine
      rw [Function.iterate_succ_apply']
      change RegistersSupported (schedulerPhysicalRegisters regs) (step (state t)).1.machine
      by_cases draw : (state t).1 ∈ schedulerDrawStates P
      · simpa only [step,bernsteinRoutedStep,optionalSchedulerDraw,if_pos draw,routedTapeStep] using
          preserve (popActivationTape (schedulerActiveSlot slots (state t).1) (state t).2).1
      · simpa only [step,bernsteinRoutedStep,optionalSchedulerDraw,if_neg draw] using preserve 0
  exact ⟨fun j missing => (physical time).natural _ (fun present => missing (schedulerPhysicalRegisters_child.mp present)),
    fun j missing => (physical time).real _ (fun present => missing (schedulerPhysicalRegisters_child.mp present))⟩

private theorem schedulerChildOp_preserves_context
    (entry : ℕ → ℕ) (callback pc : ℕ) (op : OnlineInstruction) :
    ∀ fetched ∈ schedulerChildOp entry callback pc op, destination fetched ≠ some (false,1) := by
  cases op with
  | core op =>
    cases op <;> simp [schedulerChildOp,contextAccessBlock,compileChildOp,childContextMemoryCode,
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

/-- A block decomposition uses one common definition of the compiler's
entry points and keeps the split's address alongside the code equality. -/
private theorem SchedulerBlockAt.split
    {P code : OnlineProgram} {addr : ℕ} (block : SchedulerBlockAt P addr code) :
    ∃ pre post : OnlineProgram, pre.length = addr ∧ P = pre++code++post :=
  block

private theorem bernsteinInstalled_birthBlock (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let rootEntry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let childEntry := rootEntry+schedulerBodyLength decomposer
    let coordinator := childEntry+schedulerBodyLength child
    let targets := schedulerReturnTargets rootEntry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    ∃ pre post : OnlineProgram, pre.length = loc.birth ∧
      P = pre++schedulerBirthLaunchCode loc.birth childEntry regs++post := by
  obtain ⟨_,_,_,birth,_⟩ :=
    bernsteinInitializedScheduler_coordinator_blocks C K samplingK d decomposer
  exact birth.split

private theorem bernsteinInstalled_replayBlock (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let targets := schedulerReturnTargets entry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length+2
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    ∃ pre post : OnlineProgram, pre.length = loc.replay ∧
      P = pre++(schedulerFrameReplayCode loc.replay gate loc.erase loc.birth).map .core++post := by
  obtain ⟨_,_,_,_,_,_,_,_,replay⟩ :=
    bernsteinInitializedScheduler_coordinator_blocks C K samplingK d decomposer
  exact replay.split

private theorem bernsteinReplay_birthHeader_quiet
    (pre post : OnlineProgram) (gate erase birth childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (unread : Fin (slots+1) → BucketTape) (forbidden : List ℕ)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨
      pre.length+(schedulerFrameReplayCode pre.length gate erase birth).length ≤ pc) :
    let P := pre++(schedulerFrameReplayCode pre.length gate erase birth).map .core++post
    let ticks := 4*bits+48
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = birth ∧ t.machine.halted = false ∧
      SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
      (∀ j, j ∈ ([38,41,59] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let «prefix» : OnlineProgram := List.replicate pre.length (.core .halt)
  let code := (schedulerFrameReplayCode pre.length gate erase birth).map OnlineInstruction.core
  let P := pre++code++post
  let ticks := 4*bits+48
  have plen : «prefix».length = pre.length := List.length_replicate
  have atGuard : SchedulerFrameCursor «prefix».length childPC bits root floor rows (.create key parents edges::rest) s := by
    simpa only [plen] using ready
  have h := schedulerReplay_prepareBirth «prefix» [] gate erase birth childPC bits root floor n m T ε G S ω
    rows key parents edges rest s atGuard clear space
  dsimp only at h
  rw [plen, List.append_nil] at h
  let endpoint := (onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω)^[ticks] s
  change endpoint = _ ∧ endpoint.machine.pc = _ ∧ endpoint.machine.halted = _ ∧ _ at h
  obtain ⟨shape,pc,live,payload,tag,_,nat,real,_,width,offset,_,_,registers⟩ := h
  have done : endpoint.done = false := (congrArg InteractionState.done shape).trans running
  have same := congrArg (fun v : InteractionState => v.history.2.2) shape
  obtain ⟨quiet, eq⟩ := bernsteinGuardedBlock_quiet pre code post slots n m T ε G S ω s unread
    ticks forbidden (by simpa [code] using excluded) done live same
  dsimp only
  change BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧ _
  rw [show (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread) from eq]
  refine ⟨quiet,shape,pc,live,payload,tag,nat,real,width,offset,?_⟩
  intro j member
  apply registers
  simp only [List.mem_cons,List.mem_singleton] at member ⊢
  tauto

private theorem bernsteinReplay_eraseHeader_quiet
    (pre post : OnlineProgram) (gate erase birth childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (forbidden : List ℕ)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨
      pre.length+(schedulerFrameReplayCode pre.length gate erase birth).length ≤ pc) :
    let P := pre++(schedulerFrameReplayCode pre.length gate erase birth).map .core++post
    let ticks := 4*bits+38
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = erase ∧ t.machine.halted = false ∧
      t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 59 = s.machine.nr 59 := by
  let «prefix» : OnlineProgram := List.replicate pre.length (.core .halt)
  let code := (schedulerFrameReplayCode pre.length gate erase birth).map OnlineInstruction.core
  let P := pre++code++post
  let ticks := 4*bits+38
  have plen : «prefix».length = pre.length := List.length_replicate
  have atGuard : SchedulerFrameCursor «prefix».length childPC bits root floor rows (.eraseEdge key id::rest) s := by
    simpa only [plen] using ready
  have h := schedulerReplay_prepareErase «prefix» [] gate erase birth childPC bits root floor n m T ε G S ω
    rows key id rest s atGuard clear
  dsimp only at h
  rw [plen, List.append_nil] at h
  let endpoint := (onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω)^[ticks] s
  change endpoint = _ ∧ endpoint.machine.pc = _ ∧ endpoint.machine.halted = _ ∧ _ at h
  obtain ⟨shape,pc,live,tag,deletion,_,_,nat,real,registers⟩ := h
  have done : endpoint.done = false := (congrArg InteractionState.done shape).trans running
  have same := congrArg (fun v : InteractionState => v.history.2.2) shape
  obtain ⟨quiet, eq⟩ := bernsteinGuardedBlock_quiet pre code post slots n m T ε G S ω s unread
    ticks forbidden (by simpa [code] using excluded) done live same
  dsimp only
  change BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧ _
  rw [show (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread) from eq]
  exact ⟨quiet,shape,pc,live,tag,deletion,nat,real,registers 59 (by simp)⟩

private theorem bernsteinInstalled_birthLaunch_quiet
    (pre post : OnlineProgram) (entry slots n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (unread : Fin (slots+1) → BucketTape) (parents : List ℕ) (piece : Graph)
    (forbidden : List ℕ)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (excluded : ∀ address ∈ forbidden, address < pre.length ∨
      pre.length+(schedulerBirthLaunchCode pre.length entry regs).length ≤ address) :
    let P := pre++schedulerBirthLaunchCode pre.length entry regs++post
    let ticks := ((regs.length+1)*(4*s.machine.nr 2+11)+4)+
      ((12*s.machine.nr 2+45)+(7*s.machine.nr 10+26*s.machine.nr 11+43))
    let mounted := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      mounted.machine.pc = entry ∧ mounted.done = false ∧ mounted.machine.halted = false ∧
      mounted.machine.nr 1 = s.machine.nr 59 ∧ mounted.machine.nr 59 = s.machine.nr 59+1 ∧
      ChildInputArrays mounted.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[]) := by
  let «prefix» : OnlineProgram := List.replicate pre.length (.core .halt)
  let code := schedulerBirthLaunchCode pre.length entry regs
  let P := pre++code++post
  let ticks := ((regs.length+1)*(4*s.machine.nr 2+11)+4)+
    ((12*s.machine.nr 2+45)+(7*s.machine.nr 10+26*s.machine.nr 11+43))
  have plen : «prefix».length = pre.length := List.length_replicate
  have h := schedulerBirthLaunch_ready «prefix» [] entry n m T regs ε G S ω s parents piece
    (pc.trans plen.symm) live running payload positive fits freshNat freshReal supported used logBase logStride
  dsimp only at h
  rw [plen, List.append_nil] at h
  let endpoint := (onlineStep (bernsteinGuardedBlock pre.length code) n m 0 T ε G false S ω)^[ticks] s
  change endpoint = _ ∧ endpoint.machine.pc = _ ∧ endpoint.machine.halted = _ ∧ _ at h
  obtain ⟨shape,entryPC,liveEnd,_,arrays,_,_,slot,_,alloc,_⟩ := h
  have done : endpoint.done = false := (congrArg InteractionState.done shape).trans running
  have same := congrArg (fun v : InteractionState => v.history.2.2) shape
  obtain ⟨quiet, eq⟩ := bernsteinGuardedBlock_quiet pre code post slots n m T ε G S ω s unread
    ticks forbidden excluded done liveEnd same
  dsimp only
  change BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧ _
  rw [show (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread) = (endpoint,unread) from eq]
  exact ⟨quiet,entryPC,done,liveEnd,slot,alloc,arrays⟩

private def SchedulerPhysicalRegisterCover (regs : List (Bool × ℕ)) (code : OnlineProgram) : Prop :=
  ∀ op ∈ code, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs

private theorem SchedulerPhysicalRegisterCover.set
    {regs : List (Bool × ℕ)} {code : OnlineProgram}
    (covered : SchedulerPhysicalRegisterCover regs code) (index : ℕ) (instruction : OnlineInstruction)
    (writes : ∀ r, destination instruction = some r → r ∈ schedulerPhysicalRegisters regs) :
    SchedulerPhysicalRegisterCover regs (code.set index instruction) := by
  induction code generalizing index with
  | nil => simp [SchedulerPhysicalRegisterCover]
  | cons op code tail =>
    cases index with
    | zero =>
      intro next member r destinationAt
      simp only [List.set_cons_zero,List.mem_cons] at member
      rcases member with rfl|inside
      · exact writes r destinationAt
      · exact covered next (List.mem_cons_of_mem _ inside) r destinationAt
    | succ index =>
      intro next member r destinationAt
      simp only [List.set_cons_succ,List.mem_cons] at member
      rcases member with rfl|inside
      · exact covered next (by simp) r destinationAt
      · exact tail (fun inst valid => covered inst (List.mem_cons_of_mem _ valid)) index next inside r destinationAt

private theorem SchedulerPhysicalRegisterCover.append
    {regs : List (Bool × ℕ)} {left right : OnlineProgram}
    (leftCovered : SchedulerPhysicalRegisterCover regs left)
    (rightCovered : SchedulerPhysicalRegisterCover regs right) :
    SchedulerPhysicalRegisterCover regs (left++right) := by
  intro op member r dest
  exact (List.mem_append.mp member).elim
    (fun inside => leftCovered op inside r dest) (fun inside => rightCovered op inside r dest)

private def writesLow (op : OnlineInstruction) : Bool :=
  match destination op with
  | none => true
  | some (_, j) => decide (j < 64)

private theorem SchedulerPhysicalRegisterCover.of_low {regs : List (Bool × ℕ)}
    {code : OnlineProgram} (checked : code.all writesLow = true) :
    SchedulerPhysicalRegisterCover regs code := by
  intro op member r dest
  have low := List.all_eq_true.mp checked op member
  rcases r with ⟨bank,j⟩
  simp only [writesLow,dest] at low
  exact schedulerPhysicalRegisters_low (of_decide_eq_true low)

private def writesCoordinator (op : OnlineInstruction) : Bool :=
  match destination op with
  | none => true
  | some (false, j) => decide (j < 97)
  | some (true, j) => decide (j < 66)

private theorem SchedulerPhysicalRegisterCover.of_coordinator {regs : List (Bool × ℕ)}
    (natScratch : ∀ j < 33, (false,j) ∈ regs)
    (realScratch : ∀ j < 2, (true,j) ∈ regs)
    {code : OnlineProgram} (checked : code.all writesCoordinator = true) :
    SchedulerPhysicalRegisterCover regs code := by
  intro op member r dest
  obtain ⟨bank,j⟩ := r
  by_cases low : j < 64
  · exact schedulerPhysicalRegisters_low low
  have accepted := List.all_eq_true.mp checked op member
  have shifted : childReg (j-64) = j := by unfold childReg; omega
  rw [← shifted]
  apply schedulerPhysicalRegisters_child.mpr
  cases bank with
  | false =>
    have bound : j < 97 := by simpa only [writesCoordinator,dest,decide_eq_true_eq] using accepted
    exact natScratch _ (by omega)
  | true =>
    have bound : j < 66 := by simpa only [writesCoordinator,dest,decide_eq_true_eq] using accepted
    exact realScratch _ (by omega)

private theorem writesLow_relocate (pc : ℕ) (op : ArithmeticInstruction) :
    writesLow (.core (relocateBranch pc op)) = writesLow (.core op) := by
  cases op <;> rfl

private theorem schedulerArena_registers_low (pc d : ℕ) :
    ((schedulerArenaCode d).map (fun op => .core (relocateBranch pc op))).all writesLow = true := by
  have replicate : (List.replicate d (ArithmeticInstruction.natAdd 2 2 60)).all
      (fun op => writesLow (.core op)) = true := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [List.replicate_succ,List.all_cons,ih]; rfl
  simp only [schedulerArenaCode,scalePrefix,List.all_map,List.all_append,Function.comp_def,writesLow_relocate,replicate]
  rfl

private theorem savedRegisters_low (pc : ℕ) (regs : List (Bool × ℕ)) :
    ((saveChildRegistersCode pc regs).map OnlineInstruction.core).all writesLow = true := by
  induction regs generalizing pc with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨bank,index⟩ := head
    cases bank <;> simp only [saveChildRegistersCode,List.map_append,List.all_append,ih] <;> rfl

private theorem schedulerPark_register_cover (pc : ℕ) (regs : List (Bool × ℕ)) :
    SchedulerPhysicalRegisterCover regs ((schedulerParkCode pc regs).map .core) := by
  simp only [schedulerParkCode,List.map_append]
  exact (SchedulerPhysicalRegisterCover.of_low (savedRegisters_low pc regs)).append
    (SchedulerPhysicalRegisterCover.of_low (by rfl))

private theorem restoredRegisters_cover (pc : ℕ) (restored regs : List (Bool × ℕ))
    (tracked : ∀ r ∈ restored, r ∈ regs) :
    SchedulerPhysicalRegisterCover regs ((restoreChildRegistersCode pc restored).map .core) := by
  induction restored generalizing pc with
  | nil => simp [restoreChildRegistersCode,SchedulerPhysicalRegisterCover]
  | cons head rest ih =>
    obtain ⟨bank,index⟩ := head
    simp only [restoreChildRegistersCode,List.map_append]
    refine SchedulerPhysicalRegisterCover.append ?_ (ih _ (fun r member => tracked r (List.mem_cons_of_mem _ member)))
    simp only [registerLoadCode,List.map_append]
    repeat' apply SchedulerPhysicalRegisterCover.append
    all_goals first
      | apply SchedulerPhysicalRegisterCover.of_low; cases bank <;> rfl
      | have destinationTracked : (bank,childReg index) ∈ schedulerPhysicalRegisters regs :=
          schedulerPhysicalRegisters_child.mpr (tracked _ (by simp))
        intro op member r dest
        rcases r with ⟨b,j⟩
        cases bank <;> simp [registerLoadTail,relocateBranch,List.mem_cons] at member <;>
          rcases member with rfl|rfl <;>
          simp [destination,writtenRegister] at dest <;>
          rcases dest with ⟨rfl,rfl⟩ <;>
          first | exact destinationTracked | exact schedulerPhysicalRegisters_low (by decide)

private theorem schedulerMount_register_cover (pc : ℕ) (regs : List (Bool × ℕ)) :
    SchedulerPhysicalRegisterCover regs ((schedulerMountCode pc regs).map .core) := by
  simp only [schedulerMountCode,List.map_append]
  exact (SchedulerPhysicalRegisterCover.of_low (by rfl)).append
    (restoredRegisters_cover _ regs regs (fun _ h => h))

private theorem resumeDispatch_registers_low (pc : ℕ) (targets : List ℕ) :
    ((resumeDispatchCode pc targets).map OnlineInstruction.core).all writesLow = true := by
  induction targets generalizing pc with
  | nil => rfl
  | cons target rest ih =>
    simp only [resumeDispatchCode,List.map_append,List.all_append,ih]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem schedulerCoordinator_register_cover (base childEntry : ℕ) (targets : List ℕ) (regs : List (Bool × ℕ))
    (natScratch : ∀ j < 33, (false,j) ∈ regs) (realScratch : ∀ j < 2, (true,j) ∈ regs) :
    SchedulerPhysicalRegisterCover regs
      (schedulerCoordinatorProgram base childEntry targets regs schedulerRetireHandler schedulerReconcileHandler true) := by
  simp only [schedulerCoordinatorProgram,if_true,List.map_append,schedulerDecompositionCallback,
    schedulerEraseCode,schedulerPublishCode,schedulerBirthLaunchCode,birthMountCode]
  repeat' apply SchedulerPhysicalRegisterCover.append
  all_goals first
    | apply SchedulerPhysicalRegisterCover.of_coordinator natScratch realScratch; rfl
    | exact schedulerPark_register_cover _ regs
    | exact schedulerMount_register_cover _ regs
    | exact restoredRegisters_cover _ regs regs (fun _ h => h)
    | exact SchedulerPhysicalRegisterCover.of_low (resumeDispatch_registers_low _ _)

set_option maxRecDepth 4096 in
/-- The installed program writes scheduler registers and the tracked native
registers. Branch redirection preserves the cover of the compiled bodies. -/
private theorem bernsteinInitializedScheduler_register_cover (C K samplingK d : ℕ) (decomposer : OnlineProgram) :
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    ∀ op ∈ bernsteinInitializedSchedulerProgram C K samplingK d decomposer, ∀ r,
      destination op = some r → r ∈ schedulerPhysicalRegisters regs := by
  let child := configurableAdditiveProgram 2000 2001
  let regs := schedulerRegisters decomposer child
  let ordinary := bernsteinSchedulerProgram C K samplingK d decomposer true
  have native (program : OnlineProgram) (source : program = decomposer ∨ program = child) :
      ∀ op ∈ program, ∀ r, destination op = some r → r ∈ regs := by
    intro op member r dest
    have seen : r ∈ switchRegisters decomposer child := by
      simp only [switchRegisters,List.mem_eraseDups,List.mem_filterMap]
      refine ⟨op,?_,dest⟩
      rcases source with rfl|rfl
      · exact List.mem_append_left _ member
      · exact List.mem_append_right _ member
    simp [regs,schedulerRegisters,switchRegisters_le_withStrength decomposer child r seen]
  have base : SchedulerPhysicalRegisterCover regs ordinary := by
    unfold ordinary bernsteinSchedulerProgram scheduledUnweightedProgram SchedulerPhysicalRegisterCover
    apply schedulerProgram_register_cover
    · simp only [schedulerInitializedPrefix,embedCoreBlock,List.append_nil]
      exact ((SchedulerPhysicalRegisterCover.of_low (by rfl)).append
        (SchedulerPhysicalRegisterCover.of_low (schedulerArena_registers_low _ d))).append
        (SchedulerPhysicalRegisterCover.of_low (by rfl))
    · apply schedulerCoordinator_register_cover
      · intro j bound
        exact List.mem_eraseDups.mpr (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_range.mpr bound,rfl⟩)))
      · intro j bound
        have cases : j = 0 ∨ j = 1 := by omega
        rcases cases with rfl|rfl <;> simp [regs,schedulerRegisters]
    · exact native decomposer (Or.inl rfl)
    · exact native child (Or.inr rfl)
  change SchedulerPhysicalRegisterCover regs (bernsteinInitializedSchedulerProgram C K samplingK d decomposer)
  unfold bernsteinInitializedSchedulerProgram
  apply SchedulerPhysicalRegisterCover.append
  · exact (base.set _ _ (by simp [destination,writtenRegister])).set _ _
      (by simp [destination,writtenRegister])
  · exact SchedulerPhysicalRegisterCover.of_low (by rfl)

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private initialReportGates from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private initializedFront from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private registerLoadTail from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private scalePrefix from Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena
open private blocks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private contextAccessBlock from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private width from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private childBody from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private dataPrelude from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private dataTail from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory

private theorem AdaptiveRefresh.Main.Reduction.scheduler_installed_control_specifications :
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
  (∀ (lead tail child : OnlineProgram) (callback slots n m T ticks : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (window : ∀ i < ticks,
      let q := ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] (s,tapes)).1
      lead.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry lead.length child child.length),
    ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[ticks] (s,tapes)).1.machine.rr 62 =
      s.machine.rr 62) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T ticks : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ ((schedulerParkCode pre.length regs ++
      schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map .core) ++ post)
    (window : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+
        ((schedulerParkCode pre.length regs ++ schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map
          OnlineInstruction.core).length),
    ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine.rr 62 = s.machine.rr 62) ∧
  (∀ {regs : List (Bool × ℕ)} {bank : Bool} {j : ℕ},
    (bank,childReg j) ∈ schedulerPhysicalRegisters regs ↔ (bank,j) ∈ regs) ∧
  (∀ (lead tail child : OnlineProgram) (callback : ℕ) (regs : List (Bool × ℕ))
    (leading : ∀ op ∈ lead, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (following : ∀ op ∈ tail, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (native : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs),
    ∀ op ∈ compiledSchedulerChild lead callback child tail,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs) ∧
  (∀ (front decomposer child coordinator : OnlineProgram)
    (onRoot onChild : ℕ) (regs : List (Bool × ℕ))
    (leading : ∀ op ∈ front, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (following : ∀ op ∈ coordinator, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (root : ∀ op ∈ decomposer, ∀ r, destination op = some r → r ∈ regs)
    (piece : ∀ op ∈ child, ∀ r, destination op = some r → r ∈ regs),
    ∀ op ∈ schedulerProgram front decomposer child coordinator onRoot onChild,
      ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs) ∧
  (∀ (P : OnlineProgram) (regs : List (Bool × ℕ))
    (slots n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ schedulerPhysicalRegisters regs)
    (time pc : ℕ),
    RegistersSupported regs (activeChildState
      ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1.machine pc)) ∧
  (∀ {lead tail child : OnlineProgram} {slots callback n m T mount selected ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {start : BernsteinRoutedState slots}
    (visit : SchedulerPrivateVisit
      (fun i => ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] start).1)
      mount callback lead.length (schedulerChildEntry lead.length child child.length) selected ticks)
    (mounted : ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[mount] start).1.machine.nr 1 = selected),
    ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots (compiledSchedulerChild lead callback child tail) n m T ε G S)^[i] start).1.machine.nr 1 = selected) ∧
  (∀ {P code : OnlineProgram} {addr : ℕ} (block : SchedulerBlockAt P addr code),
    ∃ pre post : OnlineProgram, pre.length = addr ∧ P = pre++code++post) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let rootEntry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let childEntry := rootEntry+schedulerBodyLength decomposer
    let coordinator := childEntry+schedulerBodyLength child
    let targets := schedulerReturnTargets rootEntry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    ∃ pre post : OnlineProgram, pre.length = loc.birth ∧
      P = pre++schedulerBirthLaunchCode loc.birth childEntry regs++post) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := entry+schedulerBodyLength decomposer+schedulerBodyLength child
    let targets := schedulerReturnTargets entry decomposer child
    let loc := schedulerCoordinatorLocations coordinator targets regs schedulerRetireHandler schedulerReconcileHandler
    let gate := (bernsteinSchedulerProgram C K samplingK d decomposer true).length+2
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    ∃ pre post : OnlineProgram, pre.length = loc.replay ∧
      P = pre++(schedulerFrameReplayCode loc.replay gate loc.erase loc.birth).map .core++post) ∧
  (∀ (pre post : OnlineProgram) (gate erase birth childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (unread : Fin (slots+1) → BucketTape) (forbidden : List ℕ)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨
      pre.length+(schedulerFrameReplayCode pre.length gate erase birth).length ≤ pc),
    let P := pre++(schedulerFrameReplayCode pre.length gate erase birth).map .core++post
    let ticks := 4*bits+48
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = birth ∧ t.machine.halted = false ∧
      SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
      (∀ j, j ∈ ([38,41,59] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (gate erase birth childPC bits root floor slots n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (forbidden : List ℕ)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (excluded : ∀ pc ∈ forbidden, pc < pre.length ∨
      pre.length+(schedulerFrameReplayCode pre.length gate erase birth).length ≤ pc),
    let P := pre++(schedulerFrameReplayCode pre.length gate erase birth).map .core++post
    let ticks := 4*bits+38
    let t := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = erase ∧ t.machine.halted = false ∧
      t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      t.machine.nr 59 = s.machine.nr 59) ∧
  (∀ (pre post : OnlineProgram) (entry slots n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (unread : Fin (slots+1) → BucketTape) (parents : List ℕ) (piece : Graph)
    (forbidden : List ℕ)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (excluded : ∀ address ∈ forbidden, address < pre.length ∨
      pre.length+(schedulerBirthLaunchCode pre.length entry regs).length ≤ address),
    let P := pre++schedulerBirthLaunchCode pre.length entry regs++post
    let ticks := ((regs.length+1)*(4*s.machine.nr 2+11)+4)+
      ((12*s.machine.nr 2+45)+(7*s.machine.nr 10+26*s.machine.nr 11+43))
    let mounted := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      mounted.machine.pc = entry ∧ mounted.done = false ∧ mounted.machine.halted = false ∧
      mounted.machine.nr 1 = s.machine.nr 59 ∧ mounted.machine.nr 59 = s.machine.nr 59+1 ∧
      ChildInputArrays mounted.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[])) ∧
  (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    ∀ op ∈ bernsteinInitializedSchedulerProgram C K samplingK d decomposer, ∀ r,
      destination op = some r → r ∈ schedulerPhysicalRegisters regs) :=
  ⟨@bernsteinRootInputEnd_congr,
    @BernsteinRootReservation.mono,
    @BernsteinRootReservation.occupied_le,
    @BernsteinRootBuffers.input_registers_agree,
    @bernsteinNative_strength,
    @bernsteinCallback_strength,
    @schedulerPhysicalRegisters_child,
    @compiledSchedulerChild_register_cover,
    @schedulerProgram_register_cover,
    @bernsteinRouted_registers_supported,
    @SchedulerPrivateVisit.context_before_callback,
    @SchedulerBlockAt.split,
    @bernsteinInstalled_birthBlock,
    @bernsteinInstalled_replayBlock,
    @bernsteinReplay_birthHeader_quiet,
    @bernsteinReplay_eraseHeader_quiet,
    @bernsteinInstalled_birthLaunch_quiet,
    @bernsteinInitializedScheduler_register_cover⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private plainHooks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private contextAccessBlock from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

universe bundle_u1

private theorem compiledSchedulerChild_draw : (∀ (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc dst : ℕ} (fetch : child[pc]? = some (.uniform dst))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc),
    let x := ω s.history.2.2.length
    onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with
          pc := schedulerChildEntry leading.length child (pc+1)
          rr := Function.update s.machine.rr (childReg dst) x}
        work := s.work+1
        history := (s.history.1,s.history.2.1,s.history.2.2 ++ [x])}) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.2.1

private theorem compiledSchedulerChild_layout : (∀ (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc : ℕ} {op : OnlineInstruction} (fetch : child[pc]? = some op),
    let entry := schedulerChildEntry leading.length child
    ∃ left right : OnlineProgram, left.length = entry pc ∧
      compiledSchedulerChild leading coord child trailing = left ++ schedulerChildOp entry coord pc op ++ right) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.1

private theorem compiledSchedulerChild_memory_step : (∀ (leading trailing before after : OnlineProgram)
    (coord address value : ℕ) (bank store : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let op := childMemoryOp bank store address value
    let P := before ++ OnlineInstruction.core op :: after
    let entry := schedulerChildEntry leading.length P
    s.machine.pc = entry before.length → s.done = false → s.machine.halted = false →
    s.machine.nr 1 < 2^s.machine.nr 2 → ChildLogConfigured s.machine →
    let ticks := schedulerMemoryTicks (s.machine.nr 2) store
    let t := (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = entry (before.length+1) ∧
    activeChildState t.machine 1 = arithmeticStep [op] (activeChildState s.machine 0) ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine 0)) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[i] s
        entry before.length ≤ q.machine.pc ∧ q.machine.pc < entry (before.length+1))) :=
  scheduler_child_compiler_specifications.2.2.2.1

private theorem compiledSchedulerChild_yield : (∀ (leading trailing before after : OnlineProgram)
    (coord n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState),
    let P := before ++ OnlineInstruction.yield :: after
    let entry := schedulerChildEntry leading.length P
    s.machine.pc = entry before.length → s.done = false → s.machine.halted = false →
    (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[2] s =
      {s with
        machine := {s.machine with pc := coord, nr := Function.update s.machine.nr 54 (entry (before.length+1))}
        work := s.work+2}) :=
  scheduler_child_compiler_specifications.2.2.2.2.1

private theorem schedulerChildEntry_mono : (∀ (start : ℕ) (P : OnlineProgram),
    Monotone (schedulerChildEntry start P)) :=
  scheduler_child_compiler_specifications.1

private theorem schedulerChildEntry_next : (∀ (start : ℕ) (child : OnlineProgram) {pc coord : ℕ}
    {op : OnlineInstruction} (fetch : child[pc]? = some op),
    let entry := schedulerChildEntry start child
    entry (pc+1) = entry pc + (schedulerChildOp entry coord pc op).length) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.1

private theorem installedRun_childFrame_of_unchanged_banks : (∀ {s t : ArithmeticState}
    (ctrl : ∀ j, (j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ 37 ≤ j ∧ j ≤ 38 ∨ j = 40 ∨ j = 41 ∨ 56 ≤ j ∧ j < 64) →
      t.nr j = s.nr j)
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    ChildRunFrame s t) :=
  child_memory_specifications.2.2.2.2.2.2.2.1

private theorem installedRun_childFrame_trans : (∀ {s t u : ArithmeticState} (a : ChildRunFrame s t)
    (b : ChildRunFrame t u),
    ChildRunFrame s u) :=
  child_memory_specifications.2.2.2.2.2.2.1

private theorem ChildInputArrays.preserve : (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg) (f : ChildRunFrame s t),
    ChildInputArrays t n m η G msg) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.2.1

private theorem compiledSchedulerChild_input_step : (∀ (leading trailing child : OnlineProgram)
    (coord pc dst addr : ℕ) (update bank : Bool)
    (n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr))
    (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc)
    (alive : ch.done = false) (mach : ch.machine = activeChildState s.machine pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message),
    ∃ ticks ≤ 4,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      t = {s with machine := t.machine, work := s.work+ticks} ∧
      t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.machine.nr 40 = s.machine.nr 40 ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (pc+1))) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.2.2.1

private theorem ChildLogConfigured.preserve : (∀ {s t : ArithmeticState}
    (ready : ChildLogConfigured s) (h : ChildRunFrame s t),
    ChildLogConfigured t) :=
  scheduler_store_log_specifications.2.2.2.1

private theorem ChildLogSegment.append : (∀ {s t u : ArithmeticState} {old new : List (Bool × ℕ)}
    (left : ChildLogSegment s t old) (right : ChildLogSegment t u new)
    (frame : ChildRunFrame s t) (later : ChildRunFrame t u) (ready : ChildLogConfigured s),
    ChildLogSegment s u (old ++ new)) :=
  scheduler_store_log_specifications.2.2.2.2.2.2.2.2.2.1

private theorem ChildLogSegment.empty : (∀ {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (cursor : t.nr 40 = s.nr 40),
    ChildLogSegment s t []) :=
  scheduler_store_log_specifications.2.2.2.2.2.2.2.1

private theorem ChildStoreTrace.append : (∀ {s t u : ArithmeticState} {first second : List (Bool × ℕ)}
    (left : ChildStoreTrace s first t) (right : ChildStoreTrace t second u),
    ChildStoreTrace s (first ++ second) u) :=
  scheduler_store_log_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ChildStoreTrace.for_arithmetic_step : (∀ (code : List ArithmeticInstruction)
    (s : ArithmeticState) (op : ArithmeticInstruction)
    (live : s.halted = false) (fetch : code[s.pc]? = some op),
    ChildStoreTrace s (childStoreAt op s) (arithmeticStep code s)) :=
  scheduler_store_log_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem deliver_empty_message : (∀ (n m b : ℕ) (dec : Bool) (G : Graph),
    deliver n m b dec G ([], []) = none) :=
  scheduler_yield_guard_specifications.1

private theorem pausedYield_visible_frame : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield),
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2) :=
  scheduler_yield_guard_specifications.2.2.1

private theorem scheduler_reaches_next_yield : (∀ {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hEventually : ∃ t : ℕ, s.outputs.length <
      ((onlineStep P n m b T ε G dec S ω)^[t] s).outputs.length),
    ∃ k : ℕ,
      let before := (onlineStep P n m b T ε G dec S ω)^[k] s
      let paused := (pausedYield P n m b T ε G dec ω)^[k + 1] s
      before.outputs = s.outputs ∧ before.done = false ∧ before.machine.halted = false ∧
      P[before.machine.pc]? = some .yield ∧
      paused = pausedYield P n m b T ε G dec ω before ∧
      ∀ i < k, let c := (onlineStep P n m b T ε G dec S ω)^[i] s
        c.done = false ∧ c.machine.halted = false ∧ ∃ op, P[c.machine.pc]? = some op ∧ op ≠ .yield) :=
  scheduler_yield_guard_specifications.2.2.2.2.2.2.2.2.1



private theorem installedRun_onlineStep_uniform_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (dst : ℕ)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h : P[s.machine.pc]? = some (.uniform dst)),
    let x := ω s.history.2.2.length
    onlineStep P n m b T ε G d S ω s = {s with
      machine := {s.machine with
        pc := s.machine.pc+1
        rr := Function.update s.machine.rr dst x}
      work := s.work+1
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}) :=
  child_compiler_specifications.2.2.2.2.2.1

private theorem noDraw_of_equal_count : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length = s.history.2.2.length),
    ∀ i < ticks, (onlineStep P n m b T ε G dec S ω)^[i] s ∉ schedulerDrawStates P) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.1

private theorem schedulerDrawCount_mono : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.1

private theorem schedulerSegmentTape_tail : (∀ (outer child : ℕ → ℝ) (start index i : ℕ),
    schedulerSegmentTape outer child start index (start+i) = child (index+i)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerSegment_replay : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (outer child : ℕ → ℝ) (s : InteractionState) (index ticks : ℕ),
    let start := s.history.2.2.length
    let tape := schedulerSegmentTape outer child start index
    let run := onlineStep P n m b T ε G dec S
    let finish := ((run tape)^[ticks] s).history.2.2.length
    (∀ i, start+i < finish → outer (start+i) = child (index+i)) →
      (run outer)^[ticks] s = (run tape)^[ticks] s) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerRouted_from_single : (∀ (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ)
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
      (t,Function.update tapes (schedulerActiveSlot slots s) (fun i => ω (t.history.2.2.length+i)))) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem schedulerRun_tape_irrelevant : (∀ (P : OnlineProgram) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (s : InteractionState) (ω τ : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2.length = s.history.2.2.length),
    (onlineStep P n m 0 T ε G false S τ)^[ticks] s = (onlineStep P n m 0 T ε G false S ω)^[ticks] s) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.1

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

private theorem routedReadRun_tape_view : (∀ {State : Type bundle_u1} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ),
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2)) :=
  scheduler_delivery_monitor_specifications.{bundle_u1}.1

/-- A one-instruction core block updates the active child's registers and
translates its branch target, preserving the parent's memory and history. -/
private theorem compiledSchedulerChild_core (leading trailing child : OnlineProgram) (coord pc : ℕ)
    (op phys : ArithmeticInstruction) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (.core op)) (hd : s.done = false) (hl : s.machine.halted = false)
    (log : ChildLogConfigured s.machine) :
    let entry := schedulerChildEntry leading.length child
    s.machine.pc = entry pc → schedulerChildOp entry coord pc (.core op) = [.core phys] →
    let dest := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
    let t := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω s
    t = {s with machine := t.machine, work := s.work+1} ∧
      t.machine.pc = entry dest.pc ∧ activeChildState t.machine dest.pc = dest ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine pc)) := by
  dsimp only
  intro hp block
  let entry := schedulerChildEntry leading.length child
  let P := compiledSchedulerChild leading coord child trailing
  have physical : P[s.machine.pc]? = some (.core phys) := by
    obtain ⟨left,right,size,layout⟩ := compiledSchedulerChild_layout leading trailing child coord fetch
    change (compiledSchedulerChild leading coord child trailing)[s.machine.pc]? = _
    rw [layout,block,hp,← size]
    simp [List.append_assoc,List.getElem?_append_right]
  have childCore : (onlineCoreCode child)[pc]? = some op := by simp [onlineCoreCode,fetch]
  have parentCore : (onlineCoreCode P)[s.machine.pc]? = some phys := by simp [onlineCoreCode,physical]
  have next := schedulerChildEntry_next leading.length child (coord := coord) fetch
  dsimp only at next
  rw [block,← hp] at next
  rw [installedRun_onlineStep_core_fetch P n m b T ε G dec S ω s phys hd hl physical]
  refine ⟨rfl,?_⟩
  have one := congrArg List.length block
  cases op <;>
    try (first | change 16 = 1 at one | change 21 = 1 at one; contradiction)
  all_goals
    simp [schedulerChildOp,compileChildOp,contextAccessBlock,childContextMemoryCode] at block <;>
    try subst phys
  all_goals
    refine ⟨?_,?_,?_,?_⟩
  all_goals
    try (apply installedRun_childFrame_of_unchanged_banks
         · intro j hj
           have ne (r : ℕ) : j ≠ childReg r := by unfold childReg; omega
           simp [arithmeticStep,hl,parentCore,Function.update_apply,ne]
         · simp [arithmeticStep,hl,parentCore]
         · simp [arithmeticStep,hl,parentCore])
  all_goals
    try (apply ChildLogSegment.empty log
         have ne (r : ℕ) : 40 ≠ childReg r := by unfold childReg; omega
         simp [arithmeticStep,hl,parentCore,Function.update_apply,ne] <;> split <;> rfl)
  all_goals
    simp [arithmeticStep,activeChildState,virtualState,hl,parentCore,childCore,
      Function.update_apply,childReg,← hp,next] <;>
      (try funext j) <;> (try split_ifs) <;> simp_all <;>
      first | omega | (funext j; simp [Function.update_apply])


private theorem memoryStep_shift (bank store : Bool) (addr value pc : ℕ)
    (code : List ArithmeticInstruction) (s : ArithmeticState) (hl : s.halted = false)
    (fetch : code[pc]? = some (childMemoryOp bank store addr value)) :
    let op := childMemoryOp bank store addr value
    arithmeticStep code (activeChildState s pc) =
      {arithmeticStep [op] (activeChildState s 0) with pc := pc+1} := by
  cases bank <;> cases store <;> simp [activeChildState,virtualState,arithmeticStep,hl,fetch,childMemoryOp]

private theorem memoryAtPC (leading trailing child : OnlineProgram) (coord pc addr value : ℕ)
    (bank store : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (.core (childMemoryOp bank store addr value)))
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc)
    (hd : s.done = false) (hl : s.machine.halted = false) (hc : s.machine.nr 1 < 2^s.machine.nr 2)
    (log : ChildLogConfigured s.machine) :
    let ticks := schedulerMemoryTicks (s.machine.nr 2) store
    let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
    let c := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
    t = {s with machine := t.machine, work := s.work+ticks} ∧
      t.machine.pc = schedulerChildEntry leading.length child c.pc ∧ activeChildState t.machine c.pc = c ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt (childMemoryOp bank store addr value)
        (activeChildState s.machine pc)) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (pc+1)) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp fetch
  have layout : child.take pc ++ OnlineInstruction.core (childMemoryOp bank store addr value) ::
      child.drop (pc+1) = child := by rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have step := compiledSchedulerChild_memory_step leading trailing (child.take pc) (child.drop (pc+1))
    coord addr value bank store n m b T ε G dec S ω s
  dsimp only at step
  rw [layout,List.length_take,Nat.min_eq_left lt.le] at step
  obtain ⟨pres,pos,sim,frame,entries,window⟩ := step hp hd hl hc log
  have shifted := memoryStep_shift bank store addr value pc (onlineCoreCode child) s.machine hl
    (by simp [onlineCoreCode,fetch])
  dsimp only
  rw [shifted]
  refine ⟨pres,pos,congrArg (fun q : ArithmeticState => {q with pc := pc+1}) sim,frame,?_,window⟩
  cases bank <;> cases store <;> exact entries

/-- Every child arithmetic instruction runs within the same logarithmic
time bound, including arbitrary branches and accesses to child memory. -/
private theorem compiledSchedulerChild_arithmetic (leading trailing child : OnlineProgram) (coord pc : ℕ)
    (op : ArithmeticInstruction) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (fetch : child[pc]? = some (.core op))
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc) (hd : s.done = false)
    (hl : s.machine.halted = false) (hc : s.machine.nr 1 < 2^s.machine.nr 2)
    (log : ChildLogConfigured s.machine) :
    ∃ ticks ≤ 4*s.machine.nr 2+18,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
      t = {s with machine := t.machine, work := s.work+ticks} ∧
        t.machine.pc = schedulerChildEntry leading.length child c.pc ∧ activeChildState t.machine c.pc = c ∧
        ChildRunFrame s.machine t.machine ∧
        ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine pc)) ∧
        (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
          schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
          q.machine.pc < schedulerChildEntry leading.length child (pc+1)) := by
  have single (phys : ArithmeticInstruction)
      (one : schedulerChildOp (schedulerChildEntry leading.length child) coord pc (.core op) = [.core phys]) := 
    compiledSchedulerChild_core leading trailing child coord pc op phys n m b T ε G dec S ω s fetch hd hl log hp one
  cases op
  all_goals first
    | (refine ⟨1,by omega,?_⟩
       obtain ⟨pres,pos,sim,frame,stores⟩ := single _ rfl
       refine ⟨pres,pos,sim,frame,stores,?_⟩
       intro i inside
       have zero : i = 0 := by omega
       rw [zero]
       simp only [Function.iterate_zero_apply,hp]
       refine ⟨le_rfl,?_⟩
       have next := schedulerChildEntry_next leading.length child (coord := coord) fetch
       rw [next]
       change _ < _+1
       omega)
    | (refine ⟨_,?_,memoryAtPC _ _ _ _ _ _ _ false false _ _ _ _ _ _ _ _ _ _ fetch hp hd hl hc log⟩
       simp [schedulerMemoryTicks] <;> omega)
    | (refine ⟨_,?_,memoryAtPC _ _ _ _ _ _ _ false true _ _ _ _ _ _ _ _ _ _ fetch hp hd hl hc log⟩
       simp [schedulerMemoryTicks])
    | (refine ⟨_,?_,memoryAtPC _ _ _ _ _ _ _ true false _ _ _ _ _ _ _ _ _ _ fetch hp hd hl hc log⟩
       simp [schedulerMemoryTicks] <;> omega)
    | (refine ⟨_,?_,memoryAtPC _ _ _ _ _ _ _ true true _ _ _ _ _ _ _ _ _ _ fetch hp hd hl hc log⟩
       simp [schedulerMemoryTicks])




/-- The child runs until it asks the coordinator to publish a checkpoint.
Every intervening instruction simulates the standalone child. Only draws
are appended to the outer random history. -/
private theorem compiledSchedulerChild_step (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (hd : s.done = false) (hl : s.machine.halted = false) (alive : ch.done = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (mach : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (hc : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine) (op : OnlineInstruction)
    (fetch : child[ch.machine.pc]? = some op) (ordinary : op ≠ .yield)
    (draw : ∀ dst, op = .uniform dst → ω s.history.2.2.length = childTape ch.history.2.2.length) :
    ∃ ticks ≤ 4*s.machine.nr 2+18,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      let history := match op with
        | .uniform _ => (s.history.1,s.history.2.1,s.history.2.2 ++ [ω s.history.2.2.length])
        | _ => s.history
      t = {s with machine := t.machine, work := s.work+ticks, history := history} ∧
        t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (schedulerInstructionStores op ch.machine) ∧
      (∀ dst, op = .uniform dst → ticks = 1) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child ch.machine.pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (ch.machine.pc+1)) := by
  have childLive : ch.machine.halted = false := congrArg ArithmeticState.halted mach |>.trans hl
  have read (upd bank : Bool) (dst addr : ℕ) (he : op = childInputOp upd bank dst addr) := 
    compiledSchedulerChild_input_step leading trailing child coord ch.machine.pc dst addr upd bank
      n m b T cn cm cb cT ε η G childG dec childDec S childS ω childTape s ch (fetch.trans (congrArg some he))
      hd hl hp alive mach inputs
  cases op with
  | yield => contradiction
  | core ins =>
    obtain ⟨ticks,cost,pres,pos,sim,frame,entries,window⟩ := compiledSchedulerChild_arithmetic leading trailing child coord
      ch.machine.pc ins n m b T ε G dec S ω s fetch hp hd hl hc log
    refine ⟨ticks,cost,pres,?_⟩
    rw [installedRun_onlineStep_core_fetch child cn cm cb cT η childG childDec childS childTape ch ins alive childLive fetch]
    have deterministic : ∀ dst, OnlineInstruction.core ins = .uniform dst → ticks = 1 := by
      intro _ invalid
      cases invalid
    simpa only [← mach,schedulerInstructionStores] using
      And.intro pos (And.intro sim (And.intro frame (And.intro entries (And.intro deterministic window))))
  | uniform dst =>
    refine ⟨1,by omega,?_⟩
    dsimp only
    rw [Function.iterate_one,compiledSchedulerChild_draw leading trailing child coord fetch _ _ _ _ _ _ _ _ _ _ hd hl hp,
      installedRun_onlineStep_uniform_fetch child cn cm cb cT η childG childDec childS childTape ch dst alive childLive fetch]
    have virtual := congrArg (fun q : ArithmeticState => {q with
      pc := ch.machine.pc+1
      rr := Function.update q.rr dst (childTape ch.history.2.2.length)}) mach
    refine ⟨rfl,rfl,?_,installedRun_childFrame_of_unchanged_banks (fun _ _ => rfl) rfl rfl,ChildLogSegment.empty log rfl,
      fun _ _ => rfl,?_⟩
    · rw [virtual]
      simp [activeChildState,virtualState,childReg,Function.update_apply,draw dst rfl]
      funext i
      simp [Function.update_apply]
    · intro i hi
      have h : i = 0 := by omega
      rw [h]
      simp only [Function.iterate_zero_apply,hp]
      refine ⟨le_rfl,?_⟩
      rw [schedulerChildEntry_next leading.length child (coord := coord) fetch]
      change _ < _+1
      omega
  | inputNat dst a =>
    obtain ⟨k,h,p,pos,sim,frame,cursor,window⟩ := read false false dst a rfl
    exact ⟨k,by omega,p,pos,sim,frame,ChildLogSegment.empty log cursor,(by intro _ h; cases h),window⟩
  | inputReal dst a =>
    obtain ⟨k,h,p,pos,sim,frame,cursor,window⟩ := read false true dst a rfl
    exact ⟨k,by omega,p,pos,sim,frame,ChildLogSegment.empty log cursor,(by intro _ h; cases h),window⟩
  | updateNat dst a =>
    obtain ⟨k,h,p,pos,sim,frame,cursor,window⟩ := read true false dst a rfl
    exact ⟨k,by omega,p,pos,sim,frame,ChildLogSegment.empty log cursor,(by intro _ h; cases h),window⟩
  | updateReal dst a =>
    obtain ⟨k,h,p,pos,sim,frame,cursor,window⟩ := read true true dst a rfl
    exact ⟨k,by omega,p,pos,sim,frame,ChildLogSegment.empty log cursor,(by intro _ h; cases h),window⟩

private theorem schedulerInstructionTrace (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : OnlineInstruction)
    (hd : s.done = false) (hl : s.machine.halted = false) (fetch : P[s.machine.pc]? = some op)
    (ordinary : op ≠ .yield) :
    ChildStoreTrace s.machine (schedulerInstructionStores op s.machine)
      (onlineStep P n m b T ε G dec S ω s).machine := by
  cases op with
  | yield => exact (ordinary rfl).elim
  | core ins =>
    rw [installedRun_onlineStep_core_fetch P n m b T ε G dec S ω s ins hd hl fetch]
    apply ChildStoreTrace.for_arithmetic_step _ _ _ hl
    simp [onlineCoreCode,fetch]
  | _ =>
    let t := (onlineStep P n m b T ε G dec S ω s).machine
    exact .noStore (by simp [t,onlineStep,hd,hl,fetch]) (by simp [t,onlineStep,hd,hl,fetch]) (.nil t)


private def newDraws (op : OnlineInstruction) (draw : ℝ) : List ℝ :=
  match op with | .uniform _ => [draw] | _ => []

private theorem childFields (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : OnlineInstruction)
    (hd : s.done = false) (hl : s.machine.halted = false) (fetch : P[s.machine.pc]? = some op)
    (ordinary : op ≠ .yield) :
    let t := onlineStep P n m b T ε G dec S ω s
    t.message = s.message ∧ t.history.2.2 = s.history.2.2 ++ newDraws op (ω s.history.2.2.length) := by
  cases op <;> simp_all [onlineStep,newDraws]

private theorem compiledSchedulerChild_run (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape s ch)
    (k : ℕ) :
    let f := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
    let g := onlineStep child cn cm cb cT η childG childDec childS childTape
    (∀ i < k, let c := g^[i] ch
      c.done = false ∧ c.machine.halted = false ∧ ∃ op, child[c.machine.pc]? = some op ∧ op ≠ .yield) →
    ∃ ticks ≤ k*(4*s.machine.nr 2+18), ∃ stores, let t := f^[ticks] s
      ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape t (g^[k] ch) ∧
      ChildRunFrame s.machine t.machine ∧ t.work = s.work+ticks ∧ t.outputs = s.outputs ∧
      t.G = s.G ∧ t.message = s.message ∧ t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + (g^[k] ch).history.2.2.length ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores (g^[k] ch).machine ∧
      stores.length ≤ k ∧
      (∀ i < ticks, f^[i] s ∈ schedulerDrawStates (compiledSchedulerChild leading coord child trailing) →
        (f^[i] s).machine.nr 1 = s.machine.nr 1) ∧
      (∀ i < ticks, leading.length ≤ (f^[i] s).machine.pc ∧
        (f^[i] s).machine.pc < schedulerChildEntry leading.length child child.length) := by
  let f := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
  let g := onlineStep child cn cm cb cT η childG childDec childS childTape
  dsimp only
  induction k with
  | zero =>
    intro _
    exact ⟨0,by simp,[],ready,installedRun_childFrame_of_unchanged_banks (fun _ _ => rfl) rfl rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,ChildLogSegment.empty ready.log rfl,.nil ch.machine,by simp,
      by intro i hi; omega,by intro i hi; omega⟩
  | succ k ih =>
    intro steps
    obtain ⟨ticks,cost,stores,r,frame,work,outs,graph,msg,nats,reals,counts,logged,trace,storeCount,slotOnly,nativeWindow⟩ :=
      ih (fun i hi => steps i (by omega))
    let u := f^[ticks] s
    let v := g^[k] ch
    obtain ⟨vd,vh,op,fetch,ordinary⟩ := steps k (by omega)
    have ul : u.machine.halted = false := (congrArg ArithmeticState.halted r.machine).symm.trans vh
    have sameDraw := r.tape 0
    simp only [Nat.add_zero] at sameDraw
    change ω u.history.2.2.length = childTape v.history.2.2.length at sameDraw
    obtain ⟨dt,bound,changeU,pos,sim,kept,marked,drawTick,interval⟩ := compiledSchedulerChild_step leading trailing child coord
      n m b T cn cm cb cT ε η G childG dec childDec S childS ω childTape u v r.running ul vd r.pc r.machine
      r.inputs r.fits r.log op fetch ordinary (fun _ _ => sameDraw)
    let u' := f^[dt] u
    let v' := g v
    obtain ⟨vm,vr⟩ := childFields child cn cm cb cT η childG childDec childS childTape v op vd vh fetch ordinary
    have bits := frame.control 2 (by simp)
    change u.machine.nr 2 = s.machine.nr 2 at bits
    change dt ≤ 4*u.machine.nr 2+18 at bound
    rw [bits] at bound
    refine ⟨dt+ticks,by rw [Nat.succ_mul]; omega,stores ++ schedulerInstructionStores op v.machine,?_⟩
    rw [Function.iterate_add_apply,Function.iterate_succ_apply']
    change ChildReady _ _ _ _ _ _ _ u' v' ∧ _
    have changed : u' = {u with
      machine := u'.machine
      work := u.work+dt
      history := (u.history.1,u.history.2.1,u.history.2.2 ++ newDraws op (ω u.history.2.2.length))} := by
      cases op <;> simpa only [newDraws,List.append_nil] using changeU
    have sameHistory := congrArg (fun z : InteractionState => z.history) changed
    have run := (congrArg InteractionState.done changed).trans r.running
    refine ⟨⟨pos,sim.symm,?_,?_,r.log.preserve kept,run,?_⟩,installedRun_childFrame_trans frame kept,?_,?_,?_,?_,?_,?_,?_,
      logged.append marked frame kept ready.log,?_,?_,?_,?_⟩
    · change ChildInputArrays u'.machine _ _ _ _ v'.message
      rw [show v'.message = v.message from vm]
      exact r.inputs.preserve kept
    · rw [kept.control 1 (by simp),kept.control 2 (by simp)]
      exact r.fits
    · intro i
      change ω (u'.history.2.2.length+i) = childTape (v'.history.2.2.length+i)
      rw [sameHistory,show v'.history.2.2 = _ from vr]
      simp only [List.length_append,sameDraw,Nat.add_assoc]
      apply r.tape
    · change u'.work = _
      rw [show u'.work = u.work+dt from congrArg InteractionState.work changed,work]
      omega
    · exact (congrArg InteractionState.outputs changed).trans outs
    · exact (congrArg InteractionState.G changed).trans graph
    · exact (congrArg InteractionState.message changed).trans msg
    · exact (congrArg (fun z : History => z.1) sameHistory).trans nats
    · exact (congrArg (fun z : History => z.2.1) sameHistory).trans reals
    · change u'.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v'.history.2.2.length
      change u.history.2.2.length + _ = _ + v.history.2.2.length at counts
      rw [sameHistory,show v'.history.2.2 = _ from vr]
      simp only [List.length_append,sameDraw]
      omega
    · exact trace.append (schedulerInstructionTrace child cn cm cb cT η childG childDec childS childTape
        v op vd vh fetch ordinary)
    · have one : (schedulerInstructionStores op v.machine).length ≤ 1 := by
        cases op with
        | core ins => cases ins <;> simp [schedulerInstructionStores,childStoreAt]
        | _ => simp [schedulerInstructionStores]
      simp only [List.length_append]
      omega
    · intro i hi selected
      by_cases old : i < ticks
      · exact slotOnly i old selected
      · let j := i-ticks
        have time : i = j+ticks := by dsimp [j]; omega
        have within : j < dt := by omega
        rw [time,Function.iterate_add_apply] at selected ⊢
        by_cases random : ∃ dst, op = .uniform dst
        · obtain ⟨dst,uniform⟩ := random
          have steps := drawTick dst uniform
          have jzero : j = 0 := by omega
          simpa [jzero] using frame.control 1 (by simp)
        · have unchanged : u'.history.2.2.length = u.history.2.2.length := by
            have empty : newDraws op (ω u.history.2.2.length) = [] := by
              cases op with
              | uniform dst => exact (random ⟨dst,rfl⟩).elim
              | _ => rfl
            rw [sameHistory,empty,List.append_nil]
          exact (noDraw_of_equal_count (compiledSchedulerChild leading coord child trailing) n m b T ε G
            dec S ω u dt unchanged j within selected).elim
    · intro i hi
      by_cases before : i < ticks
      · exact nativeWindow i before
      · let j := i-ticks
        have atTime : i = j+ticks := by dsimp [j]; omega
        have window := interval j (by omega)
        have upper := (List.getElem?_eq_some_iff.mp fetch).1
        change v.machine.pc < child.length at upper
        have start := schedulerChildEntry_mono leading.length child (show 0 ≤ v.machine.pc by omega)
        have finish := schedulerChildEntry_mono leading.length child (Nat.succ_le_of_lt upper)
        rw [atTime,Function.iterate_add_apply]
        exact ⟨start.trans window.1,window.2.trans_le finish⟩


/-- Every step before a live checkpoint contributes one unit of work. -/
private theorem onlineStep_live_work (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (running : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.halted = false) :
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).work = s.work+ticks := by
  let f := onlineStep P n m b T ε G dec S ω
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let q := f^[k] s
    rw [Function.iterate_succ_apply'] at running live ⊢
    change (f q).done = false at running
    change (f q).machine.halted = false at live
    have active : ¬ (q.done = true ∨ q.machine.halted = true) := by
      intro stopped
      have stop : f q = q := by simp [f,onlineStep,stopped]
      rw [stop] at running live
      simp [running,live] at stopped
    have runningQ : q.done = false := by cases h : q.done <;> simp_all
    have liveQ : q.machine.halted = false := by cases h : q.machine.halted <;> simp_all
    have increment : (f q).work = q.work+1 := by
      simp only [f,onlineStep,if_neg active]
      cases fetch : P[q.machine.pc]? with
      | none => rfl
      | some op =>
        cases op <;> try rfl
        repeat' first | rfl | split
    change (f q).work = _
    rw [increment,show q.work = s.work+k from ih runningQ liveQ]
    omega

/-- Run a child to its next reported graph. The parent reaches its
coordinator with the graph still readable and the continuation saved.
The child checkpoint is private until the parent publishes its own. -/
private theorem compiledSchedulerChild_next_checkpoint (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape s ch)
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm cb cT η childG childDec childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm cb cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm cb cT η childG childDec childTape v
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      t.done = false ∧ t.machine.halted = false ∧
      (∀ i < ticks, (onlineStep (compiledSchedulerChild leading coord child trailing)
        n m b T ε G dec S ω)^[i] s ∈ schedulerDrawStates (compiledSchedulerChild leading coord child trailing) →
        ((onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s).machine.nr 1 =
          s.machine.nr 1) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length) := by
  let f := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
  let g := onlineStep child cn cm cb cT η childG childDec childS childTape
  obtain ⟨k,prev,vd,vh,fetch,_,steps⟩ := scheduler_reaches_next_yield more
  obtain ⟨ticks,cost,stores,r,frame,work,outs,graph,msg,nats,reals,counts,logged,trace,storeCount,slotOnly,window⟩ :=
    compiledSchedulerChild_run leading trailing child
    coord n m b T cn cm cb cT ε η G childG dec childDec S childS ω childTape s ch ready k steps
  let v := g^[k] ch
  let u := f^[ticks] s
  let pc := v.machine.pc
  change v.done = false at vd
  change v.machine.halted = false at vh
  change child[v.machine.pc]? = some .yield at fetch
  have live : u.machine.halted = false := (congrArg ArithmeticState.halted r.machine).symm.trans vh
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp fetch
  change child[pc] = _ at eq
  have decomposition : child.take pc ++ OnlineInstruction.yield :: child.drop (pc+1) = child := by
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have jump := compiledSchedulerChild_yield leading trailing (child.take pc) (child.drop (pc+1))
    coord n m b T ε G dec S ω u
  dsimp only at jump
  rw [decomposition,List.length_take,Nat.min_eq_left lt.le] at jump
  have jumped := jump r.pc r.running live
  let t := f^[2] u
  have shadow (j : ℕ) : activeChildState t.machine j = activeChildState u.machine j := by
    dsimp only [t,f]
    rw [jumped]
    simp [activeChildState,virtualState,Function.update_apply,childReg]
    funext i
    simp [show 64+i ≠ 54 by omega]
  have paused := pausedYield_visible_frame (n := cn) (m := cm) (b := cb) (T := cT) (ε := η)
    (G := childG) (dec := childDec) (ω := childTape) vd vh fetch
  have jumpFrame : ChildRunFrame u.machine t.machine := by
    change ChildRunFrame u.machine (f^[2] u).machine
    dsimp only [f]
    rw [jumped]
    refine installedRun_childFrame_of_unchanged_banks ?_ rfl rfl
    intro j hj
    change Function.update u.machine.nr 54 _ j = u.machine.nr j
    exact Function.update_of_ne (by omega) _ _
  have logAtEnd : ChildLogSegment s.machine t.machine stores := by
    have cursor : t.machine.nr 40 = u.machine.nr 40 := by
      change (f^[2] u).machine.nr 40 = u.machine.nr 40
      dsimp only [f]
      simp only [jumped,Function.update_of_ne (by decide : (40 : ℕ) ≠ 54)]
    have coordLog : ChildLogSegment u.machine t.machine [] := ChildLogSegment.empty r.log cursor
    simpa only [List.append_nil] using logged.append coordLog frame jumpFrame ready.log
  refine ⟨k,2+ticks,by omega,stores,?_⟩
  dsimp only
  rw [Function.iterate_add_apply]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,installedRun_childFrame_trans frame jumpFrame,?_,vd,vh,fetch,prev,logAtEnd,trace,storeCount,?_,?_,?_,?_⟩
  · exact congrArg (fun z : InteractionState => z.machine.pc) jumped
  · simpa using congrArg (fun z : InteractionState => z.machine.nr 54) jumped
  · change t.work = _
    rw [show t.work = u.work+2 from congrArg InteractionState.work jumped,work]
    omega
  · exact (congrArg InteractionState.outputs jumped).trans outs
  · exact (congrArg InteractionState.G jumped).trans graph
  · exact (congrArg InteractionState.message jumped).trans msg
  · exact (congrArg (fun z : InteractionState => z.history.1) jumped).trans nats
  · exact (congrArg (fun z : InteractionState => z.history.2.1) jumped).trans reals
  · rw [paused.1,prev,shadow,← r.machine]
  · have machine : (pausedYield child cn cm cb cT η childG childDec childTape v).machine =
        {v.machine with pc := pc+1} := by
      simp [pausedYield,onlineStep,vd,vh,fetch,pc,deliver_empty_message]
    rw [machine,shadow]
    exact congrArg (fun q : ArithmeticState => {q with pc := pc+1}) r.machine.symm
  · exact (congrArg (fun z : InteractionState => z.history.2.2.length + ch.history.2.2.length) jumped).trans counts
  · exact (congrArg InteractionState.done jumped).trans r.running
  · exact (congrArg (fun z : InteractionState => z.machine.halted) jumped).trans live
  · intro i hi marked
    by_cases before : i < ticks
    · exact slotOnly i before marked
    · let j := i-ticks
      have time : i = j+ticks := by dsimp [j]; omega
      have remain : j < 2 := by omega
      have quiet : t.history.2.2.length = u.history.2.2.length := by
        change (f^[2] u).history.2.2.length = u.history.2.2.length
        dsimp only [f]
        simp only [jumped]
      rw [time,Function.iterate_add_apply] at marked
      exact (noDraw_of_equal_count (compiledSchedulerChild leading coord child trailing) n m b T ε G
        dec S ω u 2 quiet j remain marked).elim
  · intro i hi
    by_cases earlier : i < ticks
    · exact window i earlier
    · let j := i-ticks
      have atTime : i = j+ticks := by dsimp [j]; omega
      have small : j < 2 := by dsimp [j]; omega
      have firstFetch : (compiledSchedulerChild leading coord child trailing)[u.machine.pc]? =
          some (.core (.natConst 54 (schedulerChildEntry leading.length child (pc+1)))) := by
        obtain ⟨lead,tail,size,layout⟩ := compiledSchedulerChild_layout leading trailing child coord fetch
        rw [layout,r.pc,← size]
        simp [schedulerChildOp,childPauseCode,List.append_assoc,List.getElem?_append_right,pc]
      have middle : (f u).machine.pc = schedulerChildEntry leading.length child pc+1 := by
        have core : (onlineCoreCode (compiledSchedulerChild leading coord child trailing))[u.machine.pc]? =
            some (.natConst 54 (schedulerChildEntry leading.length child (pc+1))) := by
          simp [onlineCoreCode,firstFetch]
        dsimp [f]
        rw [installedRun_onlineStep_core_fetch (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
          u (.natConst 54 (schedulerChildEntry leading.length child (pc+1))) r.running live firstFetch]
        simp only [arithmeticStep,live,Bool.false_eq_true,if_false,core]
        exact congrArg (·+1) r.pc
      have next := schedulerChildEntry_next leading.length child (coord := coord) fetch
      have after : schedulerChildEntry leading.length child (pc+1) = schedulerChildEntry leading.length child pc+2 := by
        simpa [schedulerChildOp,childPauseCode,pc] using next
      have lower := schedulerChildEntry_mono leading.length child (show 0 ≤ pc by omega)
      have fetched := (List.getElem?_eq_some_iff.mp fetch).1
      change pc < child.length at fetched
      have upper := schedulerChildEntry_mono leading.length child (Nat.succ_le_of_lt fetched)
      rw [after] at upper
      have edge : schedulerChildEntry leading.length child pc+1 <
          schedulerChildEntry leading.length child child.length := by omega
      rw [atTime,Function.iterate_add_apply]
      change leading.length ≤ (f^[j] u).machine.pc ∧ (f^[j] u).machine.pc <
        schedulerChildEntry leading.length child child.length
      interval_cases j
      · rw [Function.iterate_zero_apply,r.pc]
        exact ⟨lower,(Nat.lt_succ_self _).trans edge⟩
      · rw [Function.iterate_one,middle]
        exact ⟨lower.trans (Nat.le_succ _),edge⟩


/-- While one context runs, its draws occupy a contiguous slice of the
parent tape. Agreement outside that slice is irrelevant to the checkpoint. -/
private theorem scheduler_routed_checkpoint (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (outer childTape : ℕ → ℝ) (s ch : InteractionState)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm cb cT η childG childDec childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm cb cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm cb cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      (∀ i, ch.history.2.2.length+i < v.history.2.2.length →
        outer (s.history.2.2.length+i) = childTape (ch.history.2.2.length+i)) →
      let t := (onlineStep P n m b T ε G dec S outer)^[ticks] s
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      t.done = false ∧ t.machine.halted = false ∧
      (∀ i < ticks, (onlineStep P n m b T ε G dec S outer)^[i] s ∈ schedulerDrawStates P →
        ((onlineStep P n m b T ε G dec S outer)^[i] s).machine.nr 1 = s.machine.nr 1) ∧
      (∀ i < ticks, let q := (onlineStep P n m b T ε G dec S outer)^[i] s
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length) := by
  let tape := schedulerSegmentTape outer childTape s.history.2.2.length ch.history.2.2.length
  have ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG tape childTape s ch :=
    ⟨pc,machine,inputs,fits,log,running,schedulerSegmentTape_tail outer childTape _ _⟩
  obtain ⟨k,ticks,bound,stores,verified⟩ := compiledSchedulerChild_next_checkpoint leading trailing child
    coord n m b T cn cm cb cT ε η G childG dec childDec S childS tape childTape s ch ready more
  refine ⟨k,ticks,bound,stores,?_⟩
  dsimp only at verified ⊢
  intro agree
  obtain ⟨pc',resume,work,outs,graph,msg,nats,reals,output,paused,frame,counts,live,alive,yield,prior,stored,trace,
    count,tRunning,tLive,slotOnly,window⟩ := verified
  let P := compiledSchedulerChild leading coord child trailing
  let stitched := onlineStep P n m b T ε G dec S tape
  let visible := onlineStep P n m b T ε G dec S outer
  have stateEq (j : ℕ) (hj : j ≤ ticks) : visible^[j] s = stitched^[j] s := by
    apply schedulerSegment_replay P n m b T ε G dec S outer childTape s ch.history.2.2.length j
    intro i hi
    apply agree
    change s.history.2.2.length+i < (stitched^[j] s).history.2.2.length at hi
    have more := schedulerDrawCount_mono P n m b T ε G dec S tape s hj
    change (stitched^[j] s).history.2.2.length ≤ (stitched^[ticks] s).history.2.2.length at more
    change (stitched^[ticks] s).history.2.2.length + _ = _ at counts
    omega
  rw [show visible^[ticks] s = _ from stateEq ticks le_rfl]
  refine ⟨pc',resume,work,outs,graph,msg,nats,reals,output,paused,frame,counts,live,alive,yield,prior,stored,trace,count,
    tRunning,tLive,?_,?_⟩
  · intro i hi active
    rw [show visible^[i] s = _ from stateEq i hi.le] at active ⊢
    exact slotOnly i hi active
  · intro i hi
    rw [show visible^[i] s = _ from stateEq i hi.le]
    exact window i hi


private theorem schedulerCounter_from_single (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (seen : Fin (slots+1) → ℕ) (ω : BucketTape) (ticks : ℕ)
    (stream : ∀ i, tapes (schedulerActiveSlot slots s) (seen (schedulerActiveSlot slots s)+i) =
      ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m 0 T ε G false S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1) :
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let slot := schedulerActiveSlot slots s
    counter^[ticks] (s,seen) = (t,Function.update seen slot (seen slot+(t.history.2.2.length-s.history.2.2.length))) := by
  classical
  let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
  let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
  let single := onlineStep P n m 0 T ε G false S ω
  let slot := schedulerActiveSlot slots s
  let run i := counter^[i] (s,seen)
  let child i := single^[i] s
  have exactState (i : ℕ) (hi : i ≤ ticks) : (run i).1 = child i := by
    have view := routedReadRun_tape_view (schedulerDrawStates P) advance (schedulerActiveSlot slots) tapes s seen i
    have routed := schedulerRouted_from_single slots P n m 0 T ε G false S s (unreadActivationTapes tapes seen) ω i
      (funext stream) (fun j hj => only j (hj.trans_le hi))
    exact (congrArg Prod.fst view).symm.trans (congrArg Prod.fst routed)
  have counts (i : ℕ) (hi : i ≤ ticks) : (run i).2 = Function.update seen slot
      (seen slot+((child i).history.2.2.length-s.history.2.2.length)) := by
    induction i with
    | zero => simp [run,child]
    | succ i ih =>
      rw [show run (i+1) = counter (run i) by simp [run,Function.iterate_succ_apply']]
      have prev := exactState i (by omega)
      have count := ih (by omega)
      have next := show child (i+1) = single (child i) by simp [child,Function.iterate_succ_apply']
      by_cases draw : (child i) ∈ schedulerDrawStates P
      · have chosen : schedulerActiveSlot slots (child i) = slot := by
          have sameSlot : (child i).machine.nr 1 = s.machine.nr 1 := only i (by omega) draw
          simp [schedulerActiveSlot,slot,sameSlot]
        have observed := draw
        obtain ⟨alive,live,r,fetch⟩ := observed
        have grows : (child (i+1)).history.2.2.length = (child i).history.2.2.length+1 := by
          rw [next]
          simp [single,onlineStep,alive,live,fetch]
        have prior := schedulerDrawCount_mono P n m 0 T ε G false S ω s (Nat.zero_le i)
        change s.history.2.2.length ≤ (child i).history.2.2.length at prior
        simp [counter,routedReadStep,routedTapeStep,prev,count,chosen,show (run i).1 ∈ schedulerDrawStates P from prev.symm ▸ draw,
          draw,
          grows,show seen slot+((child i).history.2.2.length-s.history.2.2.length)+1 =
            seen slot+((child i).history.2.2.length+1-s.history.2.2.length) by omega]
      · have quiet : (child (i+1)).history.2.2 = (child i).history.2.2 := by
          rw [next]
          let q := child i
          by_cases stopped : q.done = true ∨ q.machine.halted = true
          · simp [single,onlineStep,stopped,q]
          · have running : q.done = false := Bool.eq_false_of_not_eq_true (not_or.mp stopped).1
            have live : q.machine.halted = false := Bool.eq_false_of_not_eq_true (not_or.mp stopped).2
            change (single q).history.2.2 = q.history.2.2
            cases fetch : P[q.machine.pc]? with
            | none => simp [single,onlineStep,running,live,fetch]
            | some op => cases op <;>
                try first
                | exact (draw ⟨running,live,_,fetch⟩).elim
                | simp [single,onlineStep,running,live,fetch] <;> (try split) <;> (try split) <;> simp_all
        simp [counter,routedReadStep,prev,count,draw,quiet]
  exact Prod.ext (exactState ticks le_rfl) (counts ticks le_rfl)

private theorem schedulerCounter_of_no_draw (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (seen : Fin (slots+1) → ℕ) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2) :
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    counter^[ticks] (s,seen) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,seen) := by
  let slot := schedulerActiveSlot slots s
  let adapted := schedulerSegmentTape (fun _ => 0) (unreadActivationTapes tapes seen slot) s.history.2.2.length 0
  have honest : ∀ i, tapes slot (seen slot+i) = adapted (s.history.2.2.length+i) := by
    intro i
    simpa only [adapted,unreadActivationTapes,Nat.zero_add] using
      (schedulerSegmentTape_tail (fun _ => 0) (unreadActivationTapes tapes seen slot) s.history.2.2.length 0 i).symm
  have eq := schedulerRun_tape_irrelevant P n m T ε G S s ω adapted ticks (congrArg List.length same)
  have count : ((onlineStep P n m 0 T ε G false S adapted)^[ticks] s).history.2.2.length = s.history.2.2.length := by
    rw [eq,same]
  have quiet := noDraw_of_equal_count P n m 0 T ε G false S adapted s ticks count
  have result := schedulerCounter_from_single slots P n m T ε G S s tapes seen adapted ticks honest
    (fun i hi hit => (quiet i hi hit).elim)
  dsimp only at result
  simpa only [eq,same,Nat.sub_self,Nat.add_zero,Function.update_eq_self] using result

private theorem schedulerRouted_initial_no_draw (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (empty : (interaction P n m 0 T ε G false S (tapes 0) ticks).history.2.2 = []) :
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    routed^[ticks] (({G := G} : InteractionState),tapes) =
      (interaction P n m 0 T ε G false S (tapes 0) ticks,tapes) := by
  let s : InteractionState := {G := G}
  have slot : schedulerActiveSlot slots s = 0 := by
    simp [schedulerActiveSlot,s]
  have hTape : tapes (schedulerActiveSlot slots s) = fun i => tapes 0 (s.history.2.2.length+i) := by
    simp [slot,s]
  have count : (interaction P n m 0 T ε G false S (tapes 0) ticks).history.2.2.length = s.history.2.2.length := by
    simp [empty,s]
  have draws := noDraw_of_equal_count P n m 0 T ε G false S (tapes 0) s ticks count
  have route := schedulerRouted_from_single slots P n m 0 T ε G false S s tapes (tapes 0) ticks hTape
    (fun i hi hit => (draws i hi hit).elim)
  dsimp only at route ⊢
  change _ = (interaction P n m 0 T ε G false S (tapes 0) ticks,
    Function.update tapes (schedulerActiveSlot slots s)
      (fun i => tapes 0 ((interaction P n m 0 T ε G false S (tapes 0) ticks).history.2.2.length+i))) at route
  rw [slot,empty] at route
  simpa [s,Function.update_eq_self] using route

private theorem scheduler_routed_activation (slots : ℕ) (leading trailing child : OnlineProgram)
    (coord n m T cn cm cT : ℕ) (ε η : ℝ) (G childG : Graph) (childDec : Bool)
    (S childS : Strategy) (s ch : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (childTape : BucketTape)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (tape : tapes (schedulerActiveSlot slots s) = fun i => childTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm 0 cT η childG childDec childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm 0 cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm 0 cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun u => popActivationTape (schedulerActiveSlot slots u))
      let t := ((routed^[ticks]) (s,tapes)).1
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ v.work = ch.work+k ∧
      t.done = false ∧ t.machine.halted = false ∧
      ((routed^[ticks]) (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length+i)) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let slot := schedulerActiveSlot slots s
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(v.history.2.2.length-ch.history.2.2.length)))) ∧
      (∀ i < ticks, let q := ((routed^[i]) (s,tapes)).1
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length) ∧
      (∀ i < ticks, let q := ((routed^[i]) (s,tapes)).1
        q ∈ schedulerDrawStates P → q.machine.nr 1 = s.machine.nr 1) := by
  let outer := schedulerSegmentTape (fun _ => 0) childTape s.history.2.2.length ch.history.2.2.length
  obtain ⟨k,ticks,bound,stores,ready⟩ := scheduler_routed_checkpoint leading trailing child
    coord n m 0 T cn cm 0 cT ε η G childG false childDec S childS outer childTape s ch pc machine
    inputs fits log running more
  have visible (i : ℕ) : outer (s.history.2.2.length+i) = childTape (ch.history.2.2.length+i) :=
    schedulerSegmentTape_tail (fun _ => 0) childTape _ _ i
  dsimp only at ready
  obtain ⟨pos,resume,work,outputs,graph,msg,histN,histR,snapshot,view,frame,counts,vRunning,vLive,vFetch,vPrevious,logCells,
    storeTrace,storeCount,tRunning,tLive,ownDraw,window⟩ := ready (fun i _ => visible i)
  let P := compiledSchedulerChild leading coord child trailing
  let t := (onlineStep P n m 0 T ε G false S outer)^[ticks] s
  let v := (onlineStep child cn cm 0 cT η childG childDec childS childTape)^[k] ch
  have stream : tapes (schedulerActiveSlot slots s) = fun i => outer (s.history.2.2.length+i) := by
    rw [tape]
    exact funext fun i => (visible i).symm
  have run := schedulerRouted_from_single slots P n m 0 T ε G false S s tapes outer ticks stream ownDraw
  refine ⟨k,ticks,bound,stores,?_⟩
  dsimp only
  rw [run]
  have spent := onlineStep_live_work child cn cm 0 cT η childG childDec childS childTape ch k vRunning vLive
  have localMonotone := schedulerDrawCount_mono child cn cm 0 cT η childG childDec childS childTape ch
    (Nat.zero_le k)
  change ch.history.2.2.length ≤ v.history.2.2.length at localMonotone
  change t.history.2.2.length+ch.history.2.2.length = s.history.2.2.length+v.history.2.2.length at counts
  refine ⟨pos,resume,work,outputs,graph,msg,histN,histR,snapshot,view,frame,logCells,storeTrace,storeCount,
    vRunning,vLive,vFetch,vPrevious,spent,tRunning,tLive,?_,?_,?_,?_⟩
  · change Function.update tapes (schedulerActiveSlot slots s) (fun i => outer (t.history.2.2.length+i)) =
      Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length+i))
    apply congrArg (Function.update tapes (schedulerActiveSlot slots s))
    funext i
    have here : t.history.2.2.length+i =
        s.history.2.2.length+(t.history.2.2.length-s.history.2.2.length+i) := by omega
    rw [here,visible]
    congr 1
    omega
  · intro full seen unused
    have aligned (i : ℕ) : full (schedulerActiveSlot slots s) (seen (schedulerActiveSlot slots s)+i) =
        outer (s.history.2.2.length+i) := by
      change unreadActivationTapes full seen (schedulerActiveSlot slots s) i = _
      rw [unused,stream]
    have counter := schedulerCounter_from_single slots P n m T ε G S s full seen outer ticks aligned ownDraw
    have difference : t.history.2.2.length-s.history.2.2.length = v.history.2.2.length-ch.history.2.2.length := by omega
    change ((onlineStep P n m 0 T ε G false S outer)^[ticks] s).history.2.2.length -
      s.history.2.2.length = v.history.2.2.length-ch.history.2.2.length at difference
    dsimp only at counter
    rw [difference] at counter
    exact counter

  · intro i hi
    have prefixRun := schedulerRouted_from_single slots P n m 0 T ε G false S s tapes outer i stream
      (fun j hj => ownDraw j (hj.trans hi))
    rw [prefixRun]
    exact window i hi
  · intro i hi
    intro drew
    have prefixRun := schedulerRouted_from_single slots P n m 0 T ε G false S s tapes outer i stream
      (fun j hj => ownDraw j (hj.trans hi))
    rw [prefixRun] at drew ⊢
    exact ownDraw i hi drew

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private plainHooks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private contextAccessBlock from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

private theorem AdaptiveRefresh.Main.Reduction.scheduler_native_activation_specifications :
  (∀ (leading trailing child : OnlineProgram) (coord pc : ℕ)
    (op phys : ArithmeticInstruction) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (.core op)) (hd : s.done = false) (hl : s.machine.halted = false)
    (log : ChildLogConfigured s.machine),
    let entry := schedulerChildEntry leading.length child
    s.machine.pc = entry pc → schedulerChildOp entry coord pc (.core op) = [.core phys] →
    let dest := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
    let t := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω s
    t = {s with machine := t.machine, work := s.work+1} ∧
      t.machine.pc = entry dest.pc ∧ activeChildState t.machine dest.pc = dest ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine pc))) ∧
  (∀ (leading trailing child : OnlineProgram) (coord pc : ℕ)
    (op : ArithmeticInstruction) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (fetch : child[pc]? = some (.core op))
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc) (hd : s.done = false)
    (hl : s.machine.halted = false) (hc : s.machine.nr 1 < 2^s.machine.nr 2)
    (log : ChildLogConfigured s.machine),
    ∃ ticks ≤ 4*s.machine.nr 2+18,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
      t = {s with machine := t.machine, work := s.work+ticks} ∧
        t.machine.pc = schedulerChildEntry leading.length child c.pc ∧ activeChildState t.machine c.pc = c ∧
        ChildRunFrame s.machine t.machine ∧
        ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine pc)) ∧
        (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
          schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
          q.machine.pc < schedulerChildEntry leading.length child (pc+1))) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (hd : s.done = false) (hl : s.machine.halted = false) (alive : ch.done = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (mach : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (hc : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine) (op : OnlineInstruction)
    (fetch : child[ch.machine.pc]? = some op) (ordinary : op ≠ .yield)
    (draw : ∀ dst, op = .uniform dst → ω s.history.2.2.length = childTape ch.history.2.2.length),
    ∃ ticks ≤ 4*s.machine.nr 2+18,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      let history := match op with
        | .uniform _ => (s.history.1,s.history.2.1,s.history.2.2 ++ [ω s.history.2.2.length])
        | _ => s.history
      t = {s with machine := t.machine, work := s.work+ticks, history := history} ∧
        t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (schedulerInstructionStores op ch.machine) ∧
      (∀ dst, op = .uniform dst → ticks = 1) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child ch.machine.pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (ch.machine.pc+1))) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : OnlineInstruction)
    (hd : s.done = false) (hl : s.machine.halted = false) (fetch : P[s.machine.pc]? = some op)
    (ordinary : op ≠ .yield),
    ChildStoreTrace s.machine (schedulerInstructionStores op s.machine)
      (onlineStep P n m b T ε G dec S ω s).machine) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape s ch)
    (k : ℕ),
    let f := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
    let g := onlineStep child cn cm cb cT η childG childDec childS childTape
    (∀ i < k, let c := g^[i] ch
      c.done = false ∧ c.machine.halted = false ∧ ∃ op, child[c.machine.pc]? = some op ∧ op ≠ .yield) →
    ∃ ticks ≤ k*(4*s.machine.nr 2+18), ∃ stores, let t := f^[ticks] s
      ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape t (g^[k] ch) ∧
      ChildRunFrame s.machine t.machine ∧ t.work = s.work+ticks ∧ t.outputs = s.outputs ∧
      t.G = s.G ∧ t.message = s.message ∧ t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + (g^[k] ch).history.2.2.length ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores (g^[k] ch).machine ∧
      stores.length ≤ k ∧
      (∀ i < ticks, f^[i] s ∈ schedulerDrawStates (compiledSchedulerChild leading coord child trailing) →
        (f^[i] s).machine.nr 1 = s.machine.nr 1) ∧
      (∀ i < ticks, leading.length ≤ (f^[i] s).machine.pc ∧
        (f^[i] s).machine.pc < schedulerChildEntry leading.length child child.length)) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (running : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.halted = false),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).work = s.work+ticks) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape s ch)
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm cb cT η childG childDec childS childTape)^[i] ch).outputs.length),
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm cb cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm cb cT η childG childDec childTape v
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      t.done = false ∧ t.machine.halted = false ∧
      (∀ i < ticks, (onlineStep (compiledSchedulerChild leading coord child trailing)
        n m b T ε G dec S ω)^[i] s ∈ schedulerDrawStates (compiledSchedulerChild leading coord child trailing) →
        ((onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s).machine.nr 1 =
          s.machine.nr 1) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length)) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (outer childTape : ℕ → ℝ) (s ch : InteractionState)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm cb cT η childG childDec childS childTape)^[i] ch).outputs.length),
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm cb cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm cb cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      (∀ i, ch.history.2.2.length+i < v.history.2.2.length →
        outer (s.history.2.2.length+i) = childTape (ch.history.2.2.length+i)) →
      let t := (onlineStep P n m b T ε G dec S outer)^[ticks] s
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      t.done = false ∧ t.machine.halted = false ∧
      (∀ i < ticks, (onlineStep P n m b T ε G dec S outer)^[i] s ∈ schedulerDrawStates P →
        ((onlineStep P n m b T ε G dec S outer)^[i] s).machine.nr 1 = s.machine.nr 1) ∧
      (∀ i < ticks, let q := (onlineStep P n m b T ε G dec S outer)^[i] s
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length)) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (seen : Fin (slots+1) → ℕ) (ω : BucketTape) (ticks : ℕ)
    (stream : ∀ i, tapes (schedulerActiveSlot slots s) (seen (schedulerActiveSlot slots s)+i) =
      ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m 0 T ε G false S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let slot := schedulerActiveSlot slots s
    counter^[ticks] (s,seen) = (t,Function.update seen slot (seen slot+(t.history.2.2.length-s.history.2.2.length)))) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (seen : Fin (slots+1) → ℕ) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
    counter^[ticks] (s,seen) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,seen)) ∧
  (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) (ticks : ℕ)
    (empty : (interaction P n m 0 T ε G false S (tapes 0) ticks).history.2.2 = []),
    let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    routed^[ticks] (({G := G} : InteractionState),tapes) =
      (interaction P n m 0 T ε G false S (tapes 0) ticks,tapes)) ∧
  (∀ (slots : ℕ) (leading trailing child : OnlineProgram)
    (coord n m T cn cm cT : ℕ) (ε η : ℝ) (G childG : Graph) (childDec : Bool)
    (S childS : Strategy) (s ch : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (childTape : BucketTape)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (tape : tapes (schedulerActiveSlot slots s) = fun i => childTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm 0 cT η childG childDec childS childTape)^[i] ch).outputs.length),
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm 0 cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm 0 cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun u => popActivationTape (schedulerActiveSlot slots u))
      let t := ((routed^[ticks]) (s,tapes)).1
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ v.work = ch.work+k ∧
      t.done = false ∧ t.machine.halted = false ∧
      ((routed^[ticks]) (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length+i)) ∧
      (∀ full seen, unreadActivationTapes full seen = tapes →
        let slot := schedulerActiveSlot slots s
        let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
        counter^[ticks] (s,seen) = (t,Function.update seen slot
          (seen slot+(v.history.2.2.length-ch.history.2.2.length)))) ∧
      (∀ i < ticks, let q := ((routed^[i]) (s,tapes)).1
        leading.length ≤ q.machine.pc ∧ q.machine.pc < schedulerChildEntry leading.length child child.length) ∧
      (∀ i < ticks, let q := ((routed^[i]) (s,tapes)).1
        q ∈ schedulerDrawStates P → q.machine.nr 1 = s.machine.nr 1)) :=
  ⟨@compiledSchedulerChild_core,
    @compiledSchedulerChild_arithmetic,
    @compiledSchedulerChild_step,
    @schedulerInstructionTrace,
    @compiledSchedulerChild_run,
    @onlineStep_live_work,
    @compiledSchedulerChild_next_checkpoint,
    @scheduler_routed_checkpoint,
    @schedulerCounter_from_single,
    @schedulerCounter_of_no_draw,
    @schedulerRouted_initial_no_draw,
    @scheduler_routed_activation⟩
end

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private coreAt from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private initializedFront from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout

private theorem schedulerBootCode_length : (∀ (base K entry : ℕ),
    (schedulerBootCode base K entry).length = 80) :=
  scheduler_start_layout_specifications.2.2.1

private theorem schedulerBoot_targets : (∀ (base K entry : ℕ) (safe : base ≤ entry),
    ∀ op ∈ schedulerBootCode base K entry, SchedulerTargetsAtLeast base op) :=
  scheduler_start_layout_specifications.2.2.2.1

private theorem scheduler_start_absolute : (∀ (C K d : ℕ) (suffix : OnlineProgram)
    (targets : ∀ op ∈ suffix, SchedulerTargetsAtLeast (schedulerInitializedPrefix C K d).length op),
    let front := schedulerInitializedPrefix C K d
    let continuation := suffix.map (relativeSchedulerInstruction front.length)
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = front ++ suffix) :=
  scheduler_start_layout_specifications.2.1

private theorem scheduler_start_ready : (∀ (C K d : ℕ) (continuation : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m),
    let arena := schedulerArenaCode d
    let code := embedCoreBlock [] arena (continuation.map (relocateOnline arena.length))
    let P := unweightedSchedulerProgram (schedulerParameterProgram C K code)
    let b := capacityBits m
    let bits := (d+1)*b
    let time := 5*b+28+(d+4+(4*bits+6)+8)
    let s := interaction P n m 0 T ε G false S ω time
    s.machine.pc = 121+arena.length ∧ s.work = time ∧ s.done = false ∧ s.machine.halted = false ∧
      s.machine.nr 1 = 1 ∧ s.machine.nr 2 = bits ∧ s.machine.nr 59 = 2 ∧
      s.machine.nr 57 = 8*2^bits ∧ s.machine.nr 58 = 18*2^bits ∧ s.machine.nr 56 = 32*2^bits ∧
      s.machine.rr 6 = schedulerConductance K m ∧ s.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      s.machine.rr 2 = (b : ℝ) ∧
      s.G = G ∧ s.outputs = [] ∧ s.machine.nm = (fun _ => 0) ∧ s.machine.rm = (fun _ => 0) ∧
      s.history = ([],[],[]) ∧ (∀ j, 63 ≤ j → s.machine.nr j = 0 ∧ s.machine.rr j = 0)) :=
  scheduler_start_layout_specifications.2.2.2.2.2.2.1











private theorem schedulerRouted_of_no_draw : (∀ (slots : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (same : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2),
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S ω)^[ticks] s,tapes)) :=
  scheduler_draw_law_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem DecomposerInputLayout.preserve : (∀ {base edges : ℕ} {s t : ArithmeticState}
    (layout : DecomposerInputLayout base edges s)
    (registers : ∀ j, 17 ≤ j → j ≤ 22 → t.nr j = s.nr j),
    DecomposerInputLayout base edges t) :=
  scheduler_decomposer_input_specifications.2.2.2.1

private theorem decomposerInputSetup_correct : (∀ (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (openRun : s.done = false)
    (unit : UnweightedInput G) (space : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56),
    let P := pre ++ decomposerInputSetup pre.length ++ post
    let ticks := 37+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = pre.length+(decomposerInputSetup pre.length).length ∧
    ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, 15 ≤ j → t.machine.rr j = s.machine.rr j) ∧
    (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) ∧ DecomposerInputLayout (s.machine.nr 58) G.length t.machine ∧
    (s.machine.nr 57 < s.machine.nr 58 → t.machine.rm (s.machine.nr 57) = s.machine.rr 7)) :=
  scheduler_decomposer_input_specifications.2.2.2.2

private theorem samplingStrengthCode_correct : (∀ (s : ArithmeticState) (K bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (hb : s.rr 2 = (bits : ℝ)),
    let t := (arithmeticStep (samplingStrengthCode K))^[4] s
    t.pc = 4 ∧ t.halted = false ∧ t.rr 62 = (10000*(K*bits^2) : ℕ) ∧ t.rr 63 = 0 ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm) :=
  scheduler_sampler_configuration_specifications.1

private theorem storeLogArena_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 42 ≤ j → t.nr j = s.nr j)) :=
  scheduler_store_log_specifications.2.2.1

private theorem firstDecomposition_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem firstDecomposition_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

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

private theorem firstDecomposition_capacity_lt_two_pow_bits : (∀ (capacity : ℕ),
    capacity < 2 ^ capacityBits capacity) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.1

private theorem firstDecomposition_le_contextAddress : (∀ (bits context address : ℕ),
    address ≤ contextAddress bits context address) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

private theorem ChildInputArrays.preserve_input : (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ i < s.nr 56, t.nm i = s.nm i) (real : ∀ i < s.nr 56, t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.1

private theorem firstDecomposition_activeChildState_initial : (∀ (s : ArithmeticState) (live : s.halted = false)
    (registers : ∀ j, 64 ≤ j → s.nr j = 0 ∧ s.rr j = 0)
    (memory : ∀ i, s.nr 56 ≤ i → s.nm i = 0 ∧ s.rm i = 0),
    activeChildState s 0 = ({} : ArithmeticState)) :=
  child_memory_specifications.2.2.2.1

private theorem storeLogArenaCode_length : storeLogArenaCode.length = 28 := rfl

private theorem bernsteinInitializedScheduler_withArena : (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    ∃ source, unweightedSchedulerProgram (denseSchedulerWithArena C K d source) =
      bernsteinInitializedSchedulerProgram C K samplingK d decomposer) :=
  scheduler_initialized_entry_specifications.1

private theorem bernsteinInitializedScheduler_child_views : (∀ (C K samplingK d : ℕ) (decomposer : OnlineProgram),
    let child := configurableAdditiveProgram 2000 2001
    let start := schedulerInitializedPrefix C K d
    let front := start.length+(schedulerBootCode 0 samplingK 0).length
    let boot := schedulerBootCode start.length samplingK front
    let entry := front+schedulerBodyLength decomposer
    let coord := entry+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coord (schedulerReturnTargets front decomposer child)
      (schedulerRegisters decomposer child) schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    (∃ tail : OnlineProgram, P = compiledSchedulerChild (start++boot) coord decomposer tail) ∧
    (∃ lead tail : OnlineProgram, lead.length = entry ∧ P = compiledSchedulerChild lead loc.child child tail)) :=
  scheduler_initialized_layout_specifications.2

private theorem schedulerDecompositionCallback_ready : (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (dispatch childPC n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (hp : s.machine.pc = pre.length) (live : s.machine.halted = false)
    (running : s.done = false) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56),
    let P := pre ++ schedulerDecompositionCallback pre.length dispatch regs ++ post
    let ticks := regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧
    StoredChild regs t.machine (activeChildState s.machine childPC) ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nr 61 = 2*2^s.machine.nr 2 ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ i, 0 < s.machine.nr 1 → (∀ k, i ≠ 8*k+5) →
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
    (∀ j, j ∈ ([38,41,57,58,59,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
    (∀ ctx < 2^s.machine.nr 2, ctx ≠ s.machine.nr 1 → 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
    t.machine.rr 62 = s.machine.rr 62) :=
  scheduler_frame_execution_specifications.2.2.2.2

/-- The boot prologue computes the shared sampling strength and leaves
the store log empty before copying the decomposer's input. -/
private theorem schedulerBoot_prologue_ready (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1) :
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 4+(2*(4*s.machine.nr 2+6)+10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
      t.machine.pc = pre.length+32 ∧ ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j ≤ 59 ∨ 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      t.machine.nr 38 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 := by
  let start := samplingStrengthCode samplingK
  let front := embedCoreBlock pre start []
  let rest := decomposerInputSetup (pre.length+32) ++ [.core (.jump entry)] ++ post
  let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
  let f := onlineStep P n m 0 T ε G false S ω
  let ticks := 2*(4*s.machine.nr 2+6)+10
  have located : front.length = pre.length+4 := by simp [front,embedCoreBlock,start,samplingStrengthCode]
  have program : P = embedCoreBlock front storeLogArenaCode rest := by
    simp [P,schedulerBootCode,coreAt,front,embedCoreBlock,start,rest,samplingStrengthCode,relocateBranch,
      storeLogArenaCode_length,List.append_assoc,Nat.add_assoc]
  have firstShape : P = embedCoreBlock pre start (coreAt front.length storeLogArenaCode ++ rest) := by
    rw [program]
    simp [front,coreAt,embedCoreBlock,List.append_assoc]
  let q : InteractionState := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep start)^[4] q.machine
  obtain ⟨uPC,uLive,strength,zero,holdNatural,uNat,uReal⟩ :=
    samplingStrengthCode_correct q.machine samplingK bits rfl live hBits
  have first := firstDecomposition_embedCoreBlock_liveRun pre start (coreAt front.length storeLogArenaCode ++ rest)
    n m 0 T ε G false S ω q 4 running uLive
  have startQ : ({q with machine := shiftPC pre.length q.machine} : InteractionState) = s := by simp [q,shiftPC,← pc]
  rw [← firstShape,startQ] at first
  let ready : InteractionState := {q with machine := {u with pc := 0},work := s.work+4}
  have mount : ({ready with machine := shiftPC front.length ready.machine} : InteractionState) =
      {q with machine := shiftPC pre.length u,work := q.work+4} := by
    change u.pc = 4 at uPC
    simp [ready,q,shiftPC,located,uPC]
  have holdReal (j : ℕ) (h : j ≤ 59 ∨ 64 ≤ j) : u.rr j = s.machine.rr j := by
    have h60 : j ≠ 60 := by omega
    have h61 : j ≠ 61 := by omega
    have h62 : j ≠ 62 := by omega
    have h63 : j ≠ 63 := by omega
    simp [u,start,samplingStrengthCode,q,arithmeticStep,Function.iterate_succ_apply',live,h60,h61,h62,h63]
  let v := (arithmeticStep storeLogArenaCode)^[ticks] ready.machine
  have log := storeLogArena_correct ready.machine rfl uLive
  have ready2 : ready.machine.nr 2 = s.machine.nr 2 := congrFun holdNatural 2
  dsimp only at log
  rw [ready2] at log
  obtain ⟨vPC,vLive,vSlot,vBits,vFloor,logAddress,empty,vStride,nat,real,rr,naturalFrame⟩ := log
  have second := firstDecomposition_embedCoreBlock_liveRun front storeLogArenaCode rest n m 0 T ε G false S ω ready ticks running vLive
  rw [← program,mount] at second
  have unchanged (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 42 ≤ j) : v.nr j = s.machine.nr j := by
    have h : v.nr j = u.nr j := by
      rcases safe with rfl | rfl | above
      · exact vSlot
      · exact vBits.trans (congrFun holdNatural 2).symm
      · exact naturalFrame j above
    exact h.trans (congrFun holdNatural j)
  change let t := f^[4+ticks] s; _
  dsimp only
  rw [Nat.add_comm 4 ticks,Function.iterate_add_apply,first,second]
  have well : ChildLogConfigured (shiftPC front.length v) := by
    refine ⟨by simpa only [shiftPC,unchanged 1 (by decide)] using active,?_,⟨0,?_⟩⟩
    · change v.nr 41 = 8*2^v.nr 2
      rw [unchanged 2 (by decide)]
      exact vStride
    · change v.nr 40 = ledgerLogAddress (v.nr 2) (v.nr 56) 0
      rw [empty,logAddress,vBits,vFloor]
  refine ⟨?_,vLive,?_,well,empty,?_,?_,nat.trans uNat,real.trans uReal,unchanged,?_,?_⟩
  · simp [ready,q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · change front.length+v.pc = pre.length+32
    rw [located,vPC]
  · exact (congrFun rr 62).trans strength
  · exact (congrFun rr 63).trans zero
  · intro j safe
    exact (congrFun rr j).trans (holdReal j safe)
  · change v.nr 38 = ledgerLogAddress (v.nr 2) (v.nr 56) 0
    rw [logAddress,vBits,vFloor]


set_option maxHeartbeats 750000 in
/-- The concrete boot enters the decomposer with its initial arrays
loaded and the log ready for the first compiled activation. -/
private theorem schedulerBoot_ready (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1) (unit : UnweightedInput G)
    (room : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56) :
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 64+8*s.machine.nr 2+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧ t.machine.pc = entry ∧
      ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) ∧ DecomposerInputLayout (s.machine.nr 58) G.length t.machine ∧
      (s.machine.nr 57 < s.machine.nr 58 → t.machine.rm (t.machine.nr 57) = s.machine.rr 7) ∧
      t.machine.nr 38 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 := by
  let start := (samplingStrengthCode samplingK).map OnlineInstruction.core
  let front := pre ++ start ++ coreAt (pre.length+start.length) storeLogArenaCode
  let branch : OnlineProgram := [.core (.jump entry)]
  let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
  let f := onlineStep P n m 0 T ε G false S ω
  let prefixTime := 4+(2*(4*s.machine.nr 2+6)+10)
  let copyTime := 37+26*G.length
  have frontLength : front.length = pre.length+32 := by
    simp [front,start,coreAt,samplingStrengthCode,storeLogArenaCode_length,Nat.add_assoc]
  have layout : P = front ++ decomposerInputSetup front.length ++ (branch ++ post) := by
    simp [P,schedulerBootCode,front,start,branch,samplingStrengthCode,List.append_assoc,Nat.add_assoc,Nat.add_comm] <;>
      congr 1 <;> omega
  let q := f^[prefixTime] s
  obtain ⟨qState,qLive,qPC,log,empty,strength,zero,qNat,qReal,qNReg,qRReg,logBase⟩ :=
    schedulerBoot_prologue_ready pre post samplingK entry bits n m T ε G S ω s pc live running hBits active
  change q = {s with machine := q.machine,work := s.work+prefixTime} at qState
  have qRun : q.done = false := by rw [qState]; exact running
  have qPos : q.machine.pc = front.length := qPC.trans frontLength.symm
  have qRoom : q.machine.nr 58+childInputCells n G.length ≤ q.machine.nr 56 := by
    rw [qNReg 58 (by decide),qNReg 56 (by decide)]
    exact room
  have result := decomposerInputSetup_correct front (branch ++ post) n m T ε G S ω q qPos qLive qRun unit qRoom
  dsimp only at result
  rw [← layout] at result
  let u := f^[copyTime] q
  obtain ⟨uState,uLive,uPC,inputs,cursor,uNReg,uRReg,uNat,uReal,geometry,uAccuracy⟩ := result
  change u = {q with machine := u.machine,work := q.work+copyTime} at uState
  change u.machine.halted = false at uLive
  change u.machine.pc = front.length+(decomposerInputSetup front.length).length at uPC
  have uRun : u.done = false := by rw [uState]; exact qRun
  have fetch : P[u.machine.pc]? = some (.core (.jump entry)) := by
    rw [uPC,layout,List.append_assoc,List.getElem?_append_right (by simp),Nat.add_sub_cancel_left,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] <;> rfl
  have jump : f u = {u with machine := {u.machine with pc := entry},work := u.work+1} := by
    simp [f,onlineStep,arithmeticStep,List.getElem?_map,fetch,uRun,uLive]
  let t : InteractionState := {u with machine := {u.machine with pc := entry},work := u.work+1}
  have time : 64+8*s.machine.nr 2+26*G.length = 1+(copyTime+prefixTime) := by
    dsimp [prefixTime,copyTime]
    omega
  have execution : f^[64+8*s.machine.nr 2+26*G.length] s = t := by
    rw [time,Function.iterate_add_apply,Function.iterate_add_apply f copyTime,Function.iterate_one]
    exact jump
  change let t := f^[64+8*s.machine.nr 2+26*G.length] s; _
  dsimp only
  rw [execution]
  change t = _ ∧ t.machine.halted = false ∧ _
  have accuracy : q.machine.rr 6 = s.machine.rr 6 := qRReg 6 (by decide)
  have buffer : q.machine.nr 58 = s.machine.nr 58 := qNReg 58 (by decide)
  have metadata : q.machine.nr 57 = s.machine.nr 57 := qNReg 57 (by decide)
  have configured : ChildLogConfigured t.machine := by
    refine ⟨?_,?_,?_⟩
    · change 0 < u.machine.nr 1
      rw [uNReg 1 (by decide)]
      exact log.active
    · change u.machine.nr 41 = 8*2^u.machine.nr 2
      rw [uNReg 41 (by decide),uNReg 2 (by decide)]
      exact log.stride
    · change ∃ i, u.machine.nr 40 = ledgerLogAddress (u.machine.nr 2) (u.machine.nr 56) i
      rw [uNReg 40 (by decide),uNReg 2 (by decide),uNReg 56 (by decide)]
      exact log.cursor
  refine ⟨?_,uLive,rfl,?_,configured,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change {u with machine := t.machine,work := u.work+1} = _
    rw [uState,qState]
    simp [prefixTime,copyTime,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
  · rw [← accuracy]
    exact ⟨inputs.initN,inputs.initR,inputs.updateN,inputs.updateR,inputs.reserved⟩
  · change u.machine.nr 40 = u.machine.nr 38
    rw [uNReg 40 (by decide),uNReg 38 (by decide)]
    exact empty
  · exact cursor.trans (congrArg (·+childInputCells n G.length) buffer)
  · exact (uRReg 62 (by decide)).trans strength
  · exact (uRReg 63 (by decide)).trans zero
  · intro j safe
    exact (uNReg j (by omega)).trans (qNReg j (by omega))
  · intro j safe
    exact (uRReg j (by omega)).trans (qRReg j (by omega))
  · intro i outside
    exact (uNat i (by simpa only [buffer] using outside)).trans (congrFun qNat i)
  · intro i outside untouched
    exact (uReal i (by simpa only [buffer] using outside) (by simpa only [metadata] using untouched)).trans (congrFun qReal i)
  · rw [← buffer]
    have copied : DecomposerInputLayout (q.machine.nr 58) G.length u.machine := geometry
    exact copied.preserve (fun _ _ _ => rfl)
  · intro below
    change u.machine.rm (u.machine.nr 57) = s.machine.rr 7
    rw [uNReg 57 (by decide)]
    exact (uAccuracy (by rwa [metadata,buffer])).trans (qRReg 7 (by decide))
  · change u.machine.nr 38 = ledgerLogAddress (u.machine.nr 2) (u.machine.nr 56) 0
    rw [uNReg 38 (by decide),uNReg 2 (by decide),uNReg 56 (by decide)]
    exact logBase


private theorem SchedulerEmptyLedger.directory {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ) :
    s.nm (pieceContextAddress s key) = 0 :=
  empty.bank (2*(2*key)) (by intro j same; omega)

private theorem SchedulerEmptyLedger.removal {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ) :
    s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) = 0 := by
  simpa [frameRemovalAddress,contextBankView,Nat.add_assoc] using empty.bank (8*key+7) (by intro j same; omega)

/-- Initialize the public dense program from the empty machine and
expose its first mounted decomposer state. -/
private theorem scheduler_first_activation_from_layout (C K samplingK d n m T : ℕ)
    (P continuation : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (linked : unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = P)
    («prefix» :
      let front := schedulerInitializedPrefix C K d
      let entry := front.length+(schedulerBootCode 0 samplingK 0).length
      (front++schedulerBootCode front.length samplingK entry) <+: P) :
    let b := capacityBits m
    let bits := (d+1)*b
    let front := schedulerInitializedPrefix C K d
    let entry := front.length+(schedulerBootCode 0 samplingK 0).length
    let time := (5*b+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)
    let t := interaction P n m 0 T ε G false S ω time
    t.machine.pc = entry ∧ t.done = false ∧ t.G = G ∧ t.outputs = [] ∧ t.work = time ∧
      t.history = ([],[],[]) ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
      activeChildState t.machine 0 = ({} : ArithmeticState) ∧
      ChildInputArrays t.machine n m (schedulerConductance K m) G ([],[]) ∧ ChildLogConfigured t.machine ∧
      t.machine.nr 56 = 32*2^bits ∧ t.machine.nr 57 = 8*2^bits ∧ SchedulerEmptyLedger t.machine ∧
      DecomposerInputLayout (18*2^bits) G.length t.machine ∧
      t.machine.nr 58 = 18*2^bits+childInputCells n G.length ∧ t.machine.nr 63 = 0 ∧
      t.machine.rm (t.machine.nr 57) = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.machine.halted = false ∧
      t.machine.nr 38 = ledgerLogAddress bits (32*2^bits) 0 ∧
      t.machine.rr 62 = (10000*(samplingK*b^2) : ℕ) := by
  let front := schedulerInitializedPrefix C K d
  let entry := front.length+(schedulerBootCode 0 samplingK 0).length
  let boot := schedulerBootCode front.length samplingK entry
  let b := capacityBits m
  let bits := (d+1)*b
  let initTime := 5*b+28+(d+4+(4*bits+6)+8)
  let bootTime := 64+8*bits+26*G.length
  let s := interaction P n m 0 T ε G false S ω initTime
  have setup := scheduler_start_ready C K d continuation n m T ε G S ω hn dense
  dsimp only at setup
  have program : unweightedSchedulerProgram (schedulerParameterProgram C K (embedCoreBlock [] (schedulerArenaCode d)
      (continuation.map (relocateOnline (schedulerArenaCode d).length)))) = P := linked
  rw [program] at setup
  obtain ⟨pc,work,running,live,slot,stride,allocation,metaBase,buffer,floor,φ,η,realBits,graph,outputs,nat,real,transcript,high⟩ := setup
  change s.machine.nr 1 = 1 at slot
  change s.machine.nr 2 = bits at stride
  change s.machine.nr 57 = 8*2^bits at metaBase
  change s.machine.nr 58 = 18*2^bits at buffer
  change s.machine.nr 56 = 32*2^bits at floor
  have atStart : s.machine.pc = front.length := by
    have startLength : (initializedFront C K).length = 121 := rfl
    simpa only [front,schedulerInitializedPrefix,embedCoreBlock,List.append_nil,List.length_append,List.length_map,
      startLength] using pc
  have pref : (front ++ boot) <+: P := «prefix»
  obtain ⟨tail,layout⟩ := pref
  have bitsPos : 0 < bits := by
    have positive : 0 < b := by unfold b capacityBits; simp [show m ≠ 0 by omega]
    exact Nat.mul_pos (by omega) positive
  have big : m < 2^bits := by
    have bitGrow : b ≤ bits := by unfold bits; exact Nat.le_mul_of_pos_left _ (by omega)
    exact (firstDecomposition_capacity_lt_two_pow_bits m).trans_le (Nat.pow_le_pow_right (by decide) bitGrow)
  have space : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56 := by
    rw [buffer,floor]
    unfold childInputCells
    omega
  have ready := schedulerBoot_ready front tail samplingK entry b n m T ε G S ω s
    atStart live running realBits (by rw [slot]; exact Nat.zero_lt_one) unit space
  dsimp only at ready
  rw [show front ++ schedulerBootCode front.length samplingK entry ++ tail = P from layout,stride] at ready
  let t := (onlineStep P n m 0 T ε G false S ω)^[bootTime] s
  obtain ⟨state,tLive,tPC,arrays,log,_,cursor,strength,_,tNReg,tRReg,tNat,tReal,geometry,tAccuracy,logBase⟩ := ready
  change t = {s with machine := t.machine,work := s.work+bootTime} at state
  have route : t.machine.nr 1 = 1 := (tNReg 1 (by decide)).trans slot
  have bitEq : t.machine.nr 2 = bits := (tNReg 2 (by decide)).trans stride
  have initialRegisters (j : ℕ) (hj : 64 ≤ j) : t.machine.nr j = 0 ∧ t.machine.rr j = 0 := by
    obtain ⟨hN,hR⟩ := high j (by omega)
    exact ⟨(tNReg j (by omega)).trans hN,(tRReg j hj).trans hR⟩
  have initialMemory (i : ℕ) (hi : t.machine.nr 56 ≤ i) : t.machine.nm i = 0 ∧ t.machine.rm i = 0 := by
    rw [tNReg 56 (by decide)] at hi
    have below : t.machine.nr 58 ≤ i := (cursor.le.trans space).trans hi
    have different : i ≠ s.machine.nr 57 := by
      intro same
      rw [same,metaBase,floor] at hi
      have power : 0 < 2^bits := by positivity
      omega
    exact ⟨(tNat i (Or.inr below)).trans (congrFun nat i),(tReal i (Or.inr below) different).trans (congrFun real i)⟩
  have stateZero := firstDecomposition_activeChildState_initial t.machine tLive initialRegisters initialMemory
  have ledger : SchedulerEmptyLedger t.machine := by
    constructor
    · exact (tNat 0 (Or.inl (by rw [buffer]; positivity))).trans (congrFun nat 0)
    · intro i _
      change t.machine.nm (contextAddress (t.machine.nr 2) 0 (t.machine.nr 56+i)) = 0
      exact (initialMemory _ (firstDecomposition_ledger_address_outside_io (by omega))).1
    · exact (tNReg 59 (by decide)).trans allocation
    · intro ctx _ _ i
      exact initialMemory _ ((Nat.le_add_right _ _).trans (firstDecomposition_le_contextAddress _ _ _))
  have execution : interaction P n m 0 T ε G false S ω (initTime+bootTime) = t := by
    unfold interaction
    rw [Nat.add_comm initTime bootTime,Function.iterate_add_apply]
    rfl
  dsimp only
  rw [execution]
  refine ⟨tPC,?_,?_,?_,?_,?_,route,bitEq,?_,stateZero,?_,log,(tNReg 56 (by decide)).trans floor,
    (tNReg 57 (by decide)).trans metaBase,ledger,by rwa [buffer] at geometry,by rwa [buffer] at cursor,
    (tNReg 63 (by decide)).trans (high 63 (by decide)).1, (tAccuracy (by
      rw [metaBase,buffer]
      have : 0 < 2^bits := by positivity
      omega)).trans η,tLive,?_,strength⟩
  · exact (congrArg InteractionState.done state).trans running
  · exact (congrArg InteractionState.G state).trans graph
  · exact (congrArg InteractionState.outputs state).trans outputs
  · rw [state,work]
  · exact (congrArg InteractionState.history state).trans transcript
  · rw [route,bitEq]
    exact (by omega : 1 < m).trans big
  · rw [← φ]
    exact arrays
  · change t.machine.nr 38 = ledgerLogAddress bits (32*2^bits) 0
    rw [logBase,bitEq,tNReg 56 (by decide),floor]

private theorem scheduler_first_decomposition_from_layout (C K samplingK d n m T slots : ℕ)
    (P decomposer continuation : OnlineProgram) (ε : ℝ) (G : Graph) (S rootStrategy : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (sourceYields : ∃ k, 0 < (interaction decomposer n m 0 T (schedulerConductance K m) G false
      rootStrategy (tapes ⟨1,by omega⟩) k).outputs.length)
    (linked : unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = P)
    (layout :
      let front := schedulerInitializedPrefix C K d
      let entry := front.length+(schedulerBootCode 0 samplingK 0).length
      let boot := schedulerBootCode front.length samplingK entry
      let child := configurableAdditiveProgram 2000 2001
      let callback := entry+schedulerBodyLength decomposer+schedulerBodyLength child
      ∃ tail, P = compiledSchedulerChild (front++boot) callback decomposer tail) :
    SchedulerFirstDecomposition C K samplingK d n m T slots P decomposer ε G S rootStrategy tapes rootSlot := by
  unfold SchedulerFirstDecomposition
  let sampler := configurableAdditiveProgram 2000 2001
  let b := capacityBits m
  let bits := (d+1)*b
  let front := schedulerInitializedPrefix C K d
  let entry := front.length+(schedulerBootCode 0 samplingK 0).length
  let boot := schedulerBootCode front.length samplingK entry
  let callback := entry+schedulerBodyLength decomposer+schedulerBodyLength sampler
  let bootTime := (5*b+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)
  let root : Fin (slots+1) := ⟨1,by omega⟩
  let q := interaction P n m 0 T ε G false S (tapes 0) bootTime
  let ch : InteractionState := {G := G}
  let advance s x := onlineStep P n m 0 T ε G false S (fun _ => x) s
  let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun s => popActivationTape (schedulerActiveSlot slots s))
  obtain ⟨trailing,code⟩ := layout
  have «prefix» : (front++boot) <+: P := by
    rw [code,compiledSchedulerChild]
    exact (List.prefix_append (front++boot) _).trans
      ((List.prefix_append _ _).trans (List.prefix_append _ _))
  obtain ⟨qpc,ready,graph,outputs,work,history,slot,stride,fits,machine,inputs,log,floor,metadataBase,empty,geometry,bufferEnd,tag,accuracy,_,logBase,bootStrength⟩ :=
    scheduler_first_activation_from_layout C K samplingK d n m T P continuation ε G S (tapes 0)
      hn dense capacity unit linked «prefix»
  have noDraw : q.history.2.2 = [] := congrArg (fun h : History => h.2.2) history
  have startup : routed^[bootTime] (ch,tapes) = (q,tapes) :=
    schedulerRouted_initial_no_draw slots P n m T ε G S tapes bootTime noDraw
  have frontLength : (front++boot).length = entry := by
    simp [boot,entry,schedulerBootCode_length]
  have bootQuiet (i : ℕ) (before : i < bootTime) :
      let v := ((routed^[i]) (ch,tapes)).1
      v.machine.pc < entry ∧ v ∉ schedulerDrawStates P := by
    let short := front ++ boot
    let localContinuation := boot.map (relativeSchedulerInstruction front.length)
    have shortLinked : unweightedSchedulerProgram (denseSchedulerWithArena C K d localContinuation) = short :=
      scheduler_start_absolute C K d boot (schedulerBoot_targets _ _ _ (by dsimp [entry]; omega))
    have shortReady := scheduler_first_activation_from_layout C K samplingK d n m T short localContinuation
      ε G S (tapes 0) hn dense capacity unit shortLinked (List.prefix_rfl)
    obtain ⟨_,shortRunning,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,shortLive,_,_⟩ := shortReady
    obtain ⟨suffix, layout⟩ := «prefix»
    have window := bernsteinGuardedBlock_transfer [] short suffix n m T ε G S (tapes 0)
      ({G := G} : InteractionState) bootTime
    change (interaction short n m 0 T ε G false S (tapes 0) bootTime).done = false →
      (interaction short n m 0 T ε G false S (tapes 0) bootTime).machine.halted = false → _ at window
    have inside := ((window shortRunning shortLive).2 i before).2
    simp only [List.nil_append,List.length_nil,Nat.zero_add] at inside
    have insideP : (interaction P n m 0 T ε G false S (tapes 0) i).machine.pc < entry := by
      rw [← layout,← frontLength]
      exact inside
    have path := bernstein_no_draw_prefix P n m T ε G S (tapes 0) ({G := G} : InteractionState) noDraw i before.le
    have noDrawAt := noDraw_of_equal_count P n m 0 T ε G false S (tapes 0)
      ({G := G} : InteractionState) bootTime (congrArg List.length noDraw) i before
    have routedPrefix := schedulerRouted_initial_no_draw slots P n m T ε G S tapes i path
    change (routed^[i] (ch,tapes)).1.machine.pc < entry ∧ (routed^[i] (ch,tapes)).1 ∉ schedulerDrawStates P
    rw [routedPrefix]
    exact ⟨insideP,noDrawAt⟩
  have atChild : q.machine.pc = schedulerChildEntry (front++boot).length decomposer ch.machine.pc := by
    rw [frontLength]
    exact qpc
  change q.machine.nr 1 = 1 at slot
  change q.machine.nr 2 = bits at stride
  change q.machine.nr 56 = 32*2^bits at floor
  change q.machine.nr 57 = 8*2^bits at metadataBase
  have selected : schedulerActiveSlot slots q = root := by
    simp [schedulerActiveSlot,slot,root,show 0 < slots by omega]
  have stream : tapes (schedulerActiveSlot slots q) = fun i => tapes root (ch.history.2.2.length+i) := by
    simp [selected,ch]
  obtain ⟨k,ticks,bound,stores,run⟩ := scheduler_routed_activation slots (front++boot) trailing decomposer
    callback n m T n m T ε (schedulerConductance K m) G G false S rootStrategy q ch tapes (tapes root)
    atChild machine.symm inputs fits log ready stream sourceYields
  dsimp only at run
  rw [← code] at run
  obtain ⟨arrived,resume,charged,noOutput,sameGraph,_,_,_,published,view,frame,storesLog,_,storeBound,
    sourceRunning,sourceLive,sourceFetch,_,_,running,live,streams,drawCounter,nativeWindow,nativeDraw⟩ := run
  let source := interaction decomposer n m 0 T (schedulerConductance K m) G false rootStrategy (tapes root) k
  let endState := ((routed^[ticks]) (q,tapes)).1
  let snap : Snapshot := ⟨source.G,readOutput (activeChildState endState.machine source.machine.pc),source.work+1⟩
  change ChildRunFrame q.machine endState.machine at frame
  have ledger : SchedulerEmptyLedger endState.machine := by
    constructor
    · have interior : 0 < q.machine.nr 56 := by rw [floor]; positivity
      exact (frame.natCell 0 interior).trans empty.count
    · intro i excludesLog
      rw [frame.control 56 (by omega),frame.control 2 (by simp)]
      have pos : 0 < 2^q.machine.nr 2 := by positivity
      have different : 0 ≠ q.machine.nr 1 := by rw [slot]; decide
      exact (frame.privateCell 0 pos different i (Or.inr excludesLog)).1.trans (empty.bank i excludesLog)
    · exact (frame.control 59 (by decide)).trans empty.allocation
    · intro ctx fits positive i
      rw [frame.control 56 (by omega),frame.control 2 (by simp)]
      rw [frame.control 2 (by simp)] at fits
      have same := frame.privateCell ctx fits (by rw [slot]; omega) i (Or.inl (by omega))
      have before := empty.fresh ctx fits positive i
      exact ⟨same.1.trans before.1,same.2.trans before.2⟩
  have inputAtCallback : ChildInputArrays endState.machine n m (schedulerConductance K m) G ([],[]) :=
    inputs.preserve_input (fun j room => frame.control j (by omega)) (frame.control 56 (by omega))
      frame.natCell frame.realCell
  change (pausedYield decomposer n m 0 T (schedulerConductance K m) G false (tapes root) source).outputs =
    ([] : List Snapshot) ++ [snap] at published
  refine ⟨k,ticks,?_,stores,snap,?_⟩
  · simpa only [stride] using bound
  · have reached : routed^[ticks+bootTime] (ch,tapes) = routed^[ticks] (q,tapes) := by
      rw [Function.iterate_add_apply routed ticks bootTime,startup]
    change let first := ((routed^[bootTime]) (ch,tapes)).1
           let last := ((routed^[ticks+bootTime]) (ch,tapes)).1
           last.machine.pc = callback ∧ last.G = G ∧ last.outputs = [] ∧ last.work = bootTime+ticks ∧
           snap.H = readOutput (activeChildState last.machine source.machine.pc) ∧
           (pausedYield decomposer n m 0 T (schedulerConductance K m) G false (tapes root) source).outputs =
             [snap] ∧ ChildRunFrame first.machine last.machine ∧
           ChildLogSegment first.machine last.machine stores ∧ stores.length ≤ k ∧
           last.done = false ∧ last.machine.halted = false ∧ last.machine.nr 1 = 1 ∧ last.machine.nr 2 = bits ∧
           last.machine.nr 56 = 32*2^bits ∧ last.machine.nr 57 = 8*2^bits ∧
           activeChildState last.machine (source.machine.pc+1) =
             (pausedYield decomposer n m 0 T (schedulerConductance K m) G false (tapes root) source).machine ∧
           last.machine.nr 54 = schedulerChildEntry entry decomposer (source.machine.pc+1) ∧
           source.done = false ∧ source.machine.halted = false ∧ decomposer[source.machine.pc]? = some .yield ∧
           SchedulerEmptyLedger last.machine ∧
           ((routed^[ticks+bootTime]) (ch,tapes)).2 =
             Function.update tapes root (fun i => tapes root (source.history.2.2.length+i)) ∧
           ChildInputArrays last.machine n m (schedulerConductance K m) G ([],[]) ∧
           DecomposerInputLayout (18*2^bits) G.length last.machine ∧
           last.machine.nr 58 = 18*2^bits+childInputCells n G.length ∧ last.machine.nr 63 = 0 ∧
           (∀ i < ticks, let v := ((routed^[i+bootTime]) (ch,tapes)).1
              entry ≤ v.machine.pc ∧ v.machine.pc < schedulerChildEntry entry decomposer decomposer.length) ∧
           last.machine.nr 41 = 8*2^bits ∧
           last.machine.rm (last.machine.nr 57) = schedulerAccuracy C (schedulerConductance K m) ε ∧ _ ∧
           (let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
            counter^[ticks+bootTime] (ch,fun _ => 0) =
              (last,Function.update (fun _ => 0) root source.history.2.2.length)) ∧
           (∀ i < ticks+bootTime,
            ((routed^[i]) (ch,tapes)).1.machine.pc < schedulerChildEntry entry decomposer decomposer.length) ∧
           last.machine.nr 38 = ledgerLogAddress bits (32*2^bits) 0 ∧
           last.machine.rr 62 = (10000*(samplingK*b^2) : ℕ)
    rw [startup,reached]
    refine ⟨arrived,sameGraph.trans graph,noOutput.trans outputs,charged.trans (congrArg (·+ticks) work),
      rfl,published,frame,storesLog,storeBound,running,live,
      (frame.control 1 (by simp)).trans slot,(frame.control 2 (by simp)).trans stride,
      (frame.control 56 (by omega)).trans floor,(frame.control 57 (by omega)).trans metadataBase,view,?_,
      sourceRunning,sourceLive,sourceFetch,ledger,?_,inputAtCallback,
      geometry.preserve (fun j lo hi => frame.control j (by omega)),(frame.control 58 (by decide)).trans bufferEnd,
      (frame.control 63 (by decide)).trans tag,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rwa [frontLength] at resume
    · simpa only [routed,advance,source,interaction,ch,selected] using streams
    · intro i hi
      rw [Function.iterate_add_apply,startup]
      simpa only [frontLength] using nativeWindow i hi
    · have logStride : q.machine.nr 41 = 8*2^q.machine.nr 2 := log.stride
      rw [stride] at logStride
      exact (frame.control 41 (by decide)).trans logStride
    · have inside : q.machine.nr 57 < q.machine.nr 56 := by
        rw [metadataBase,floor]
        have : 0 < 2^bits := by positivity
        omega
      rw [frame.control 57 (by decide), frame.realCell _ inside]
      exact accuracy
    · intro pieceEntry entryBefore afterRoot i before
      change i < ticks+bootTime at before
      dsimp only
      by_cases beforeBoot : i < bootTime
      · obtain ⟨pc, noDraw⟩ := bootQuiet i beforeBoot
        intro event
        rcases event with atEntry | drew
        · change (routed^[i] (ch,tapes)).1.machine.pc = pieceEntry at atEntry
          rw [atEntry] at pc
          exact (Nat.not_lt_of_le entryBefore pc).elim
        · exact (noDraw drew).elim
      · have nativeTime : i-bootTime < ticks := by omega
        change (routed^[i] (ch,tapes)).1.machine.pc = pieceEntry ∨
          (routed^[i] (ch,tapes)).1 ∈ schedulerDrawStates P → (routed^[i] (ch,tapes)).1.machine.nr 1 ≤ 1
        rw [show i = (i-bootTime)+bootTime by omega, Function.iterate_add_apply, startup]
        intro event
        rcases event with atEntry | drew
        · have range : ((routed^[i-bootTime]) (q,tapes)).1.machine.pc <
              schedulerChildEntry (front++boot).length decomposer decomposer.length :=
            (nativeWindow _ nativeTime).2
          rw [frontLength,atEntry] at range
          exact (Nat.not_lt_of_le afterRoot range).elim
        · exact (nativeDraw _ nativeTime drew).trans_le slot.le
    · dsimp only
      let counter := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance tapes
      have «prefix» := schedulerCounter_of_no_draw slots P n m T ε G S ch tapes (fun _ => 0) (tapes 0) bootTime noDraw
      have startCounter : counter^[bootTime] (ch,fun _ => 0) = (q,fun _ => 0) := «prefix»
      rw [Function.iterate_add_apply counter ticks bootTime,startCounter]
      have copied := drawCounter tapes (fun _ => 0) (by
        funext j i
        simp [unreadActivationTapes])
      simpa only [counter,routed,advance,source,interaction,ch,selected,List.length_nil,Nat.sub_zero,Nat.zero_add]
        using copied
    · intro i before
      by_cases early : i < bootTime
      · have physical := (bootQuiet i early).1
        have upper : entry ≤ schedulerChildEntry entry decomposer decomposer.length := by simp [schedulerChildEntry]
        exact physical.trans_le upper
      · let j := i-bootTime
        have short : j < ticks := by dsimp [j]; omega
        have split : i = j+bootTime := by dsimp [j]; omega
        have range := (nativeWindow j short).2
        rw [frontLength] at range
        have eq : routed^[i] (ch,tapes) = routed^[j] (q,tapes) := by
          rw [split,Function.iterate_add_apply,startup]
        exact eq ▸ range
    · exact (frame.control 38 (by decide)).trans logBase
    · have linkedNative : P = compiledSchedulerChild (front++boot) callback decomposer trailing := code
      have preserved := bernsteinNative_strength (front++boot) trailing decomposer callback slots n m T ticks
        ε G S q tapes (by rw [← linkedNative]; exact nativeWindow)
      rw [← linkedNative] at preserved
      exact preserved.trans bootStrength

private theorem schedulerDecompositionCallback_route (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (dispatch childPC n m T slots : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56) :
    let P := pre ++ schedulerDecompositionCallback pre.length dispatch regs ++ post
    let ticks := regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S (fun _ => 0))^[ticks] s,tapes) := by
  dsimp only
  apply schedulerRouted_of_no_draw
  have run := schedulerDecompositionCallback_ready pre post regs dispatch childPC n m T ε G S
    (fun _ => 0) s hp live running fits supported room
  have draw := congrArg (fun q : InteractionState => q.history.2.2) run.1
  exact draw


/-- Start consuming the first edit frame of the concrete scheduler. -/

private theorem bernsteinInitializedScheduler_first_decomposition (C K samplingK d n m T slots : ℕ)
    (decomposer : OnlineProgram) (ε : ℝ) (G : Graph) (S rootStrategy : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (sourceYields : ∃ k, 0 < (interaction decomposer n m 0 T (schedulerConductance K m) G false
      rootStrategy (tapes ⟨1,by omega⟩) k).outputs.length) :
    SchedulerFirstDecomposition C K samplingK d n m T slots
      (bernsteinInitializedSchedulerProgram C K samplingK d decomposer) decomposer ε G S rootStrategy tapes rootSlot := by
  obtain ⟨continuation,linked⟩ := bernsteinInitializedScheduler_withArena C K samplingK d decomposer
  exact scheduler_first_decomposition_from_layout C K samplingK d n m T slots _ decomposer continuation
    ε G S rootStrategy tapes rootSlot hn dense capacity unit sourceYields linked
    (bernsteinInitializedScheduler_child_views C K samplingK d decomposer).1

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

open private coreAt from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private initializedFront from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout

private theorem AdaptiveRefresh.Main.Reduction.scheduler_first_decomposition_specifications :
  (∀ (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1),
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 4+(2*(4*s.machine.nr 2+6)+10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
      t.machine.pc = pre.length+32 ∧ ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j ≤ 59 ∨ 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      t.machine.nr 38 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0) ∧
  (∀ (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1) (unit : UnweightedInput G)
    (room : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56),
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 64+8*s.machine.nr 2+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧ t.machine.pc = entry ∧
      ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) ∧ DecomposerInputLayout (s.machine.nr 58) G.length t.machine ∧
      (s.machine.nr 57 < s.machine.nr 58 → t.machine.rm (t.machine.nr 57) = s.machine.rr 7) ∧
      t.machine.nr 38 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0) ∧
  (∀ {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ),
    s.nm (pieceContextAddress s key) = 0) ∧
  (∀ {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ),
    s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) = 0) ∧
  (∀ (C K samplingK d n m T : ℕ)
    (P continuation : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (linked : unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = P)
    («prefix» :
      let front := schedulerInitializedPrefix C K d
      let entry := front.length+(schedulerBootCode 0 samplingK 0).length
      (front++schedulerBootCode front.length samplingK entry) <+: P),
    let b := capacityBits m
    let bits := (d+1)*b
    let front := schedulerInitializedPrefix C K d
    let entry := front.length+(schedulerBootCode 0 samplingK 0).length
    let time := (5*b+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)
    let t := interaction P n m 0 T ε G false S ω time
    t.machine.pc = entry ∧ t.done = false ∧ t.G = G ∧ t.outputs = [] ∧ t.work = time ∧
      t.history = ([],[],[]) ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
      activeChildState t.machine 0 = ({} : ArithmeticState) ∧
      ChildInputArrays t.machine n m (schedulerConductance K m) G ([],[]) ∧ ChildLogConfigured t.machine ∧
      t.machine.nr 56 = 32*2^bits ∧ t.machine.nr 57 = 8*2^bits ∧ SchedulerEmptyLedger t.machine ∧
      DecomposerInputLayout (18*2^bits) G.length t.machine ∧
      t.machine.nr 58 = 18*2^bits+childInputCells n G.length ∧ t.machine.nr 63 = 0 ∧
      t.machine.rm (t.machine.nr 57) = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.machine.halted = false ∧
      t.machine.nr 38 = ledgerLogAddress bits (32*2^bits) 0 ∧
      t.machine.rr 62 = (10000*(samplingK*b^2) : ℕ)) ∧
  (∀ (C K samplingK d n m T slots : ℕ)
    (P decomposer continuation : OnlineProgram) (ε : ℝ) (G : Graph) (S rootStrategy : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (sourceYields : ∃ k, 0 < (interaction decomposer n m 0 T (schedulerConductance K m) G false
      rootStrategy (tapes ⟨1,by omega⟩) k).outputs.length)
    (linked : unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = P)
    (layout :
      let front := schedulerInitializedPrefix C K d
      let entry := front.length+(schedulerBootCode 0 samplingK 0).length
      let boot := schedulerBootCode front.length samplingK entry
      let child := configurableAdditiveProgram 2000 2001
      let callback := entry+schedulerBodyLength decomposer+schedulerBodyLength child
      ∃ tail, P = compiledSchedulerChild (front++boot) callback decomposer tail),
    SchedulerFirstDecomposition C K samplingK d n m T slots P decomposer ε G S rootStrategy tapes rootSlot) ∧
  (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (dispatch childPC n m T slots : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56),
    let P := pre ++ schedulerDecompositionCallback pre.length dispatch regs ++ post
    let ticks := regs.length*(4*s.machine.nr 2+11)+24+(2*(4*s.machine.nr 2+6)+8)+3
    let advance u x := onlineStep P n m 0 T ε G false S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s,tapes) = ((onlineStep P n m 0 T ε G false S (fun _ => 0))^[ticks] s,tapes)) ∧
  (∀ (C K samplingK d n m T slots : ℕ)
    (decomposer : OnlineProgram) (ε : ℝ) (G : Graph) (S rootStrategy : Strategy)
    (tapes : Fin (slots+1) → BucketTape) (rootSlot : 1 ≤ slots)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (sourceYields : ∃ k, 0 < (interaction decomposer n m 0 T (schedulerConductance K m) G false
      rootStrategy (tapes ⟨1,by omega⟩) k).outputs.length),
    SchedulerFirstDecomposition C K samplingK d n m T slots
      (bernsteinInitializedSchedulerProgram C K samplingK d decomposer) decomposer ε G S rootStrategy tapes rootSlot) :=
  ⟨@schedulerBoot_prologue_ready,
    @schedulerBoot_ready,
    @SchedulerEmptyLedger.directory,
    @SchedulerEmptyLedger.removal,
    @scheduler_first_activation_from_layout,
    @scheduler_first_decomposition_from_layout,
    @schedulerDecompositionCallback_route,
    @bernsteinInitializedScheduler_first_decomposition⟩
end

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open VehicleRoutingSurvey.Routing
open private initialReportGates from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private initializedFront from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private registerLoadTail from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private scalePrefix from Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena
open private blocks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private contextAccessBlock from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private width from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private childBody from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private dataPrelude from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private dataTail from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private plainHooks from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
open private coreAt from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private abbrev propositionOf {P : Prop} (_ : P) : Prop := P

set_option linter.defProp false in
private def bundleWitness :=
  And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_installed_control_specifications)
    (And.intro (@AdaptiveRefresh.Main.Reduction.scheduler_native_activation_specifications)
    (@AdaptiveRefresh.Main.Reduction.scheduler_first_decomposition_specifications))

theorem solution : propositionOf bundleWitness := bundleWitness

#print axioms solution
