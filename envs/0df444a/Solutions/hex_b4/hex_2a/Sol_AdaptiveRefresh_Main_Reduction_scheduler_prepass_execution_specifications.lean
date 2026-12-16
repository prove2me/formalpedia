-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_prepass_execution_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T10:50:55.174525+00:00
-- url     : https://prove2.me/submissions/cc6f7e2d-2b09-42e6-9443-19c669909711

import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
import Theorems.hex_54.hex_05.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_table_specifications
import Theorems.hex_75.hex_01.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_execution_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
open VehicleRoutingSurvey.Routing


namespace AdaptiveRefresh.Main.Reduction

open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem prepassImported_skipBirthPayload_correct : (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep skipBirthPayloadCode)^[4*s.nr 2+12] s
    t.pc = 15 ∧ t.halted = false ∧ t.nr 28 = s.nr 28+(s.nr 10+s.nr 11)*(3*(2*2^s.nr 2)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.nr j = s.nr j) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.2.2.1

private theorem prepassImported_schedulerReopenFrame_correct : (∀ (base replay childPC : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false),
    let code := List.replicate base .halt ++ contextFrameStartCode.map (relocateBranch base) ++ [.jump replay]
    let t := (arithmeticStep code)^[8*s.nr 2+21] s
    t.pc = replay ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s childPC)).length ∧
    t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j)) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem prepassImported_schedulerRememberRemaining_online : (∀ (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ rememberRemaining.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 (s.machine.nr 60)
    let machine := {s.machine with pc := pre.length+2, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[2] s = {s with machine := machine,work := s.work+2}) :=
  scheduler_frame_execution_specifications.1

private theorem prepassImported_schedulerMarkRemoval_online : (∀ (P pre post : OnlineProgram) (again retire n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (markRemoval pre.length again retire).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2),
    let ticks := 8*s.machine.nr 2+36
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = 0 then again else retire) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = s.machine.nr 27 ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 50) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧
    (∀ j, 8 < j → j ≠ 26 → j ≠ 49 → j ≠ 27 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_frame_execution_specifications.2.1

private theorem prepassImported_schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem prepassImported_schedulerEditDispatch_empty_online : (∀ (pre post : OnlineProgram) (finish remove erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let machine := {s.machine with pc := finish, nr := Function.update s.machine.nr 8 0}
    (onlineStep (pre ++ code.map OnlineInstruction.core ++ post) n m 0 T ε G false S ω)^[2] s =
      {s with machine := machine, work := s.work+2}) :=
  scheduler_online_block_specifications.2.2.1

private theorem prepassImported_schedulerEditDispatch_online : (∀ (pre post : OnlineProgram) (finish remove erase birth pc i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (step : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine pc))[i]? = some e) (tag : e.id ≤ 2)
    (hasBirth : e.id = 2 → ∃ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims),
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 2 + (if e.id = 2 then 14 else 8) + (if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = (if e.id = 0 then remove else if e.id = 1 then erase else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (e.id < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims → e.id = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_online_block_specifications.2.2.2.1

private theorem prepassImported_decodeEdits_frame_at : (∀ {fuel i : ℕ} {rows : Graph} {edit : PieceEdit}
    {rest : List PieceEdit} (decodes : decodeEdits (fuel+1) (rows.drop i) = some (edit::rest)),
    decodeEdits fuel (rows.drop (i+pieceEditRecords edit)) = some rest ∧
      match edit with
      | .remove key => ∃ row, rows[i]? = some row ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, rows[i]? = some row ∧ row.id = 1 ∧
          row.u = key ∧ row.v = edgeId
      | .create key parents edges => ∃ row dims,
          rows[i]? = some row ∧ rows[i+1]? = some dims ∧ row.id = 2 ∧ row.u = key ∧
          dims.id = parents.length ∧ dims.u = edges.length) :=
  scheduler_edit_dispatch_specifications.2.2.2.2.2.2.1

private theorem prepassImported_SchedulerEmptyLedger_directory : (∀ {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ),
    s.nm (pieceContextAddress s key) = 0) :=
  scheduler_start_layout_specifications.2.2.2.2.2.2.2.1

private theorem prepassImported_SchedulerEmptyLedger_removal : (∀ {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ),
    s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) = 0) :=
  scheduler_start_layout_specifications.2.2.2.2.2.2.2.2.1

private theorem prepassImported_pieceEditRecords_sum_of_decode : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

private theorem prepassImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem prepassImported_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem prepassChecked_administrative_work {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}) :
    t = {s with machine := t.machine,work := s.work+(b+a)} := by
  calc
    t = {u with machine := t.machine,work := u.work+b} := second
    _ = _ := by rw [first]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]


private theorem prepassChecked_schedulerCountedDispatch_empty_online (pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false)
    (running : s.done = false) (empty : s.machine.nr 60 = 0) :
    let code := rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
    let machine := {s.machine with pc := finish, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[4] s = {s with machine := machine,work := s.work+4} := by
  let front := pre ++ rememberRemaining.map OnlineInstruction.core
  let code := schedulerEditDispatchCode (pre.length+2) finish remove erase birth
  let P := pre ++ (rememberRemaining ++ code).map OnlineInstruction.core ++ post
  let advance := onlineStep P n m 0 T ε G false S ω
  let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
  let q := {s with machine := {s.machine with pc := pre.length+2,nr := regs},work := s.work+2}
  have frontLen : front.length = pre.length+2 := by simp [front,rememberRemaining]
  have setup : advance^[2] s = q := by
    have step := prepassImported_schedulerRememberRemaining_online pre (code.map .core ++ post) n m T ε G S ω s pc live running
    have layout : pre ++ rememberRemaining.map .core ++ (code.map .core ++ post) = P := by
      simp [P,List.append_assoc]
    dsimp only at step
    rw [layout,empty] at step
    exact step
  have decoded := prepassImported_schedulerEditDispatch_empty_online front post finish remove erase birth n m T ε G S ω q frontLen.symm live running empty
  dsimp only at decoded
  rw [frontLen] at decoded
  have parser : front ++ code.map .core ++ post = P := by simp [front,P,List.append_assoc]
  change (onlineStep (front++code.map .core++post) n m 0 T ε G false S ω)^[2] q = _ at decoded
  rw [parser] at decoded
  change advance^[4] s = _
  rw [show (4 : ℕ) = 2+2 by decide,Function.iterate_add_apply advance,setup,show advance^[2] q = _ from decoded]
  have reg8 : Function.update regs 8 0 = regs := by
    funext j
    by_cases h : j = 8 <;> simp [regs,h]
  change ({s with machine := {s.machine with pc := finish, nr := Function.update regs 8 0},
                  work := s.work+2+2} : InteractionState) = _
  rw [reg8]

set_option maxHeartbeats 1100000 in

private theorem prepassChecked_schedulerCountedDispatch_online (P pre post : OnlineProgram) (finish remove erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) {kind : ℕ}
    (tagEq : e.id = kind) (tag : kind ≤ 2)
    (hasBirth : kind = 2 → ∃ dims, (readOutput (activeChildState s.machine childPC))[i+1]? = some dims) :
    let ticks := (2+(if kind = 2 then 14 else 8)+(if kind = 0 then 4 else if kind = 1 then 6 else 10))+2
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = (if kind = 0 then remove else if kind = 1 then erase else birth) ∧
    t.machine.nr 50 = s.machine.nr 60 ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (kind < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine childPC))[i+1]? = some dims → kind = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  subst P
  subst kind
  let front := pre ++ rememberRemaining.map OnlineInstruction.core
  let code := schedulerEditDispatchCode (pre.length+2) finish remove erase birth
  let P := pre ++ (rememberRemaining ++ code).map OnlineInstruction.core ++ post
  let advance := onlineStep P n m 0 T ε G false S ω
  let ticks := 2+(if e.id = 2 then 14 else 8)+(if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
  let regs := Function.update (Function.update s.machine.nr 8 0) 50 (s.machine.nr 60)
  let q := {s with machine := {s.machine with pc := pre.length+2,nr := regs},work := s.work+2}
  have frontLen : front.length = pre.length+2 := by simp [front,rememberRemaining]
  have setup : advance^[2] s = q := by
    have run := prepassImported_schedulerRememberRemaining_online pre (code.map .core ++ post) n m T ε G S ω s pc live running
    have layout : pre ++ rememberRemaining.map .core ++ (code.map .core ++ post) = P := by
      simp [P,List.append_assoc]
    dsimp only at run
    rw [layout] at run
    exact run
  have raw : readOutput (activeChildState q.machine childPC) = readOutput (activeChildState s.machine childPC) := rfl
  have parsed := prepassImported_schedulerEditDispatch_online front post finish remove erase birth childPC i n m T ε G S ω q
    frontLen.symm live running more cursor stride (by rwa [raw]) tag (by rwa [raw])
  dsimp only at parsed
  rw [frontLen] at parsed
  have layout : front ++ code.map .core ++ post = P := by simp [front,P,List.append_assoc]
  change ((onlineStep (front++code.map .core++post) n m 0 T ε G false S ω)^[ticks] q = _) ∧ _ at parsed
  rw [layout] at parsed
  let t := advance^[ticks] q
  obtain ⟨state,target,alive,key,edge,nat,real,short,long,keep⟩ := parsed
  dsimp only
  change let result := advance^[ticks+2] s; _
  dsimp only
  rw [Function.iterate_add_apply advance ticks 2,setup]
  refine ⟨?_,alive,target,keep 50 (by decide),key,edge,nat,real,short,?_,?_⟩
  · change t = {s with machine := t.machine,work := s.work+(ticks+2)}
    have same : t = {q with machine := t.machine,work := q.work+ticks} := state
    rw [same]
    simp [q,Nat.add_assoc,Nat.add_comm]
  · intro dims stored birthTag
    exact long dims (by rwa [raw]) birthTag
  · intro j preserved
    have j8 : j ≠ 8 := by intro eq; subst j; exact preserved (by decide)
    have j50 : j ≠ 50 := by intro eq; subst j; exact preserved (by decide)
    have fewer : j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at preserved ⊢
      tauto
    exact (keep j fewer).trans (by simp [q,regs,j8,j50])

set_option maxHeartbeats 1300000 in

private theorem prepassChecked_schedulerPrepass_mark (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 0) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+52
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if s.machine.nm (pieceContextAddress s.machine e.u) = 0 then pre.length else retire) ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 60) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 27 = e.u ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let base := pre.length
  let parser := schedulerEditDispatchCode (base+2) (base+86) (base+28) base (base+70)
  let second := pre ++ (rememberRemaining ++ parser).map OnlineInstruction.core
  let mark := markRemoval (base+28) base retire
  let tail : List ArithmeticInstruction := skipBirthPayloadCode.map (relocateBranch (base+70)) ++
    [ArithmeticInstruction.jump base] ++ contextFrameStartCode.map (relocateBranch (base+86)) ++
    [ArithmeticInstruction.jump replay]
  let suffix := tail.map OnlineInstruction.core ++ post
  let P := pre ++ (schedulerFramePrepassCode base retire replay).map .core ++ post
  let advance := onlineStep P n m 0 T ε G false S ω
  have secondLen : second.length = base+28 := by
    simp [second,base,rememberRemaining,show parser.length = 26 from rfl,Nat.add_assoc]
  have layout : P = second ++ mark.map .core ++ suffix := by
    simp [P,schedulerFramePrepassCode,second,parser,mark,suffix,tail,List.append_assoc,Nat.add_assoc]
  have parserLink : P = second ++ (mark.map .core++suffix) := by
    rw [layout]
    exact List.append_assoc second (mark.map .core) suffix
  have parsed := prepassChecked_schedulerCountedDispatch_online P pre (mark.map .core++suffix) (base+86) (base+28) base (base+70)
    childPC i n m T ε G S ω s parserLink pc live running more cursor stride row
    tag (by decide) (by intro invalid; contradiction)
  dsimp only at parsed
  let u := advance^[16] s
  obtain ⟨state,alive,atMark,rank,key,_,nat,real,counts,_,control⟩ := parsed
  obtain ⟨rows,cursor'⟩ := counts (by decide)
  have ctrl (j : ℕ) (h : j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ)) : u.machine.nr j = s.machine.nr j := control j h
  have uBits : u.machine.nr 2 = s.machine.nr 2 := ctrl 2 (by decide)
  have uFloor : u.machine.nr 56 = s.machine.nr 56 := ctrl 56 (by decide)
  have uStride : u.machine.nr 12 = 2*2^u.machine.nr 2 := by
    rw [ctrl 12 (by decide),uBits]; exact stride
  have uRank : u.machine.nr 50 = s.machine.nr 60 := rank
  have uKey : u.machine.nr 27 = e.u := key
  have directory : u.machine.nm (pieceContextAddress u.machine (u.machine.nr 27)) =
      s.machine.nm (pieceContextAddress s.machine e.u) := by
    have uNat : u.machine.nm = s.machine.nm := nat
    rw [uNat,uKey,pieceContextAddress,pieceDirectoryAddress,uBits,uFloor]
    rfl
  have uDone : u.done = false := (congrArg InteractionState.done state).trans running
  have markLink : P = second ++ (markRemoval second.length base retire).map .core ++ suffix := by
    rw [secondLen]
    exact layout
  have markRun := prepassImported_schedulerMarkRemoval_online P second suffix base retire n m T ε G S ω u markLink
    (atMark.trans secondLen.symm) alive uDone uStride
  dsimp only at markRun
  rw [uBits] at markRun
  let t := advance^[8*s.machine.nr 2+36] u
  obtain ⟨last,donePC,stillAlive,keyPreserved,recorded,real',_,slot',bits',preserved⟩ := markRun
  dsimp only
  change let t := advance^[8*s.machine.nr 2+52] s; _
  dsimp only
  have runs : advance^[8*s.machine.nr 2+52] s = t := by
    rw [show 8*s.machine.nr 2+52 = (8*s.machine.nr 2+36)+16 by omega,
      Function.iterate_add_apply advance (8*s.machine.nr 2+36)] <;> rfl
  rw [runs]
  refine ⟨?_,?_,stillAlive,?_,?_,?_,real'.trans real,slot'.trans (ctrl 1 (by decide)),
    bits',?_,?_,?_,?_⟩
  · exact prepassChecked_administrative_work (a := 16) (b := 8*s.machine.nr 2+36) state last
  · rw [show t.machine.pc = _ from donePC,directory]
  · exact (preserved 60 (by decide) (by decide) (by decide) (by decide)).trans rows
  · exact (preserved 28 (by decide) (by decide) (by decide) (by decide)).trans cursor'
  · change t.machine.nm = _
    rw [show t.machine.nm = _ from recorded,uFloor,uKey,uRank,show u.machine.nm = s.machine.nm from nat]
  · exact (preserved 12 (by decide) (by decide) (by decide) (by decide)).trans (ctrl 12 (by decide))
  · exact (preserved 56 (by decide) (by decide) (by decide) (by decide)).trans uFloor
  · exact keyPreserved.trans uKey
  · intro j safe
    have h (j : ℕ) (safe : j ∈ ([38,40,41,57,58,59,61,63] : List ℕ)) :
        j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) ∧ j > 8 ∧
        j ≠ 26 ∧ j ≠ 27 ∧ j ≠ 49 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have checks := h j safe
    exact (preserved j (by omega) (by omega) (by omega) (by omega)).trans (ctrl j checks.1)

private theorem prepassChecked_schedulerPrepass_remove_absent (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 0)
    (absent : s.machine.nm (pieceContextAddress s.machine e.u) = 0) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+52
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length ∧ t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 60) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    t.machine.nr 56 = s.machine.nr 56 := by
  obtain ⟨work,target,alive,count,advanced,nat,real,slot,width,step,floor,_,_⟩ :=
    prepassChecked_schedulerPrepass_mark pre post retire replay childPC i n m T ε G S ω s pc live running more cursor stride row tag
  exact ⟨work,by simpa [absent] using target,alive,count,advanced,nat,real,slot,width,step,floor⟩



private theorem prepassChecked_schedulerPrepass_erase_online (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[18] s
    t = {s with machine := t.machine,work := s.work+18} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j) := by
  let base := pre.length
  let parser := rememberRemaining ++ schedulerEditDispatchCode (base+2) (base+86) (base+28) base (base+70)
  let tail : List ArithmeticInstruction := markRemoval (base+28) base retire ++
    skipBirthPayloadCode.map (relocateBranch (base+70)) ++ [.jump base] ++
    contextFrameStartCode.map (relocateBranch (base+86)) ++ [.jump replay]
  let rest := tail.map OnlineInstruction.core ++ post
  let P := pre ++ (schedulerFramePrepassCode base retire replay).map .core ++ post
  have layout : pre ++ parser.map .core ++ rest = P := by
    simp [P,schedulerFramePrepassCode,parser,rest,tail,List.append_assoc,Nat.add_assoc]
  have parsed := prepassChecked_schedulerCountedDispatch_online P pre rest (base+86) (base+28) base (base+70)
    childPC i n m T ε G S ω s layout.symm pc live running more cursor stride row
    tag (by decide) (by intro impossible; contradiction)
  dsimp only at parsed
  obtain ⟨state,stillLive,returned,_,_,_,nat,real,counts,_,keep⟩ := parsed
  obtain ⟨remaining,next⟩ := counts (by decide)
  exact ⟨state,returned,stillLive,remaining,next,nat,real,keep⟩


private theorem prepassChecked_schedulerSkipBirth_online (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre skipBirthPayloadCode (.core (.jump again) :: post))
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j) := by
  subst P
  let P := embedCoreBlock pre skipBirthPayloadCode (.core (.jump again) :: post)
  let advance := onlineStep P n m 0 T ε G false S ω
  let start := {s with machine := {s.machine with pc := 0}}
  let ticks := 4*s.machine.nr 2+12
  let q := (arithmeticStep skipBirthPayloadCode)^[ticks] start.machine
  obtain ⟨pos,alive,cursor,nat,real,_,regs⟩ := prepassImported_skipBirthPayload_correct start.machine rfl live
  have atStart : {start with machine := shiftPC pre.length start.machine} = s := by
    change {s with machine := {s.machine with pc := pre.length+0}} = s
    rw [Nat.add_zero,← pc]
  have run := prepassImported_embedCoreBlock_liveRun pre skipBirthPayloadCode (.core (.jump again) :: post)
    n m 0 T ε G false S ω start ticks running alive
  rw [atStart] at run
  let t := {s with machine := shiftPC pre.length q,work := s.work+ticks}
  have executed : advance^[ticks] s = t := run
  have atJump : t.machine.pc = pre.length+15 := congrArg (pre.length+·) pos
  have fetch : P[t.machine.pc]? = some (.core (.jump again)) := by
    rw [atJump]
    unfold P embedCoreBlock
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    have words : skipBirthPayloadCode.length = 15 := rfl
    rw [List.getElem?_append_right (by simp [words]),List.length_map,words,Nat.sub_self] <;> rfl
  have coreFetch : (onlineCoreCode P)[t.machine.pc]? = some (.jump again) := by
    rw [onlineCoreCode,List.getElem?_map,fetch]
    rfl
  have jump : advance t = {t with machine := {t.machine with pc := again},work := t.work+1} := by
    have step := prepassImported_onlineStep_core_fetch P n m 0 T ε G false S ω t (.jump again) running alive fetch
    change onlineStep P n m 0 T ε G false S ω t = _
    rw [step]
    have halted : t.machine.halted = false := alive
    simp [arithmeticStep,halted,coreFetch]
  dsimp only
  change let z := advance^[4*s.machine.nr 2+13] s; _
  dsimp only
  rw [show 4*s.machine.nr 2+13 = 1+ticks by omega,Function.iterate_add_apply advance 1,Function.iterate_one,executed,jump]
  refine ⟨?_,rfl,alive,cursor,regs 60 (by decide) (by decide),nat,real,regs⟩
  simp [t,ticks,Nat.add_assoc] <;> omega


set_option maxHeartbeats 1000000 in

private theorem prepassChecked_schedulerPrepass_birth_online (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims) :
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 4*s.machine.nr 2+41
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)+(dims.id+dims.u)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58 := by
  let base := pre.length
  let parser := rememberRemaining ++ schedulerEditDispatchCode (base+2) (base+86) (base+28) base (base+70)
  let mark := markRemoval (base+28) base retire
  let front := pre ++ (parser++mark).map OnlineInstruction.core
  let tail := (contextFrameStartCode.map (relocateBranch (base+86)) ++ [ArithmeticInstruction.jump replay]).map
    OnlineInstruction.core ++ post
  let P := pre ++ (schedulerFramePrepassCode base retire replay).map .core ++ post
  let advance := onlineStep P n m 0 T ε G false S ω
  have frontLen : front.length = base+70 := by
    rw [show front.length = base+(parser++mark).length by simp only [front,base,List.length_append,List.length_map]]
    rfl
  have layout : P = embedCoreBlock front skipBirthPayloadCode (.core (.jump base) :: tail) := by
    unfold embedCoreBlock
    rw [frontLen]
    simp [P,front,parser,mark,tail,schedulerFramePrepassCode,List.append_assoc,Nat.add_assoc]
  let rest := mark.map OnlineInstruction.core ++ (skipBirthPayloadCode.map (relocateBranch (base+70))).map OnlineInstruction.core ++
    (.core (.jump base) :: tail)
  have parserLink : pre ++ parser.map .core ++ rest = P := by
    rw [layout]
    unfold embedCoreBlock
    rw [frontLen]
    simp [front,rest,List.append_assoc]
  have parsed := prepassChecked_schedulerCountedDispatch_online P pre rest (base+86) (base+28) base (base+70)
    childPC i n m T ε G S ω s parserLink.symm pc live running more cursor stride row tag (by decide)
    (fun _ => ⟨dims,dimensions⟩)
  dsimp only at parsed
  let u := advance^[28] s
  obtain ⟨state,alive,atSkip,_,_,_,nat,real,_,payload,controls⟩ := parsed
  obtain ⟨labels,edges,remaining,atPayload⟩ := payload dims dimensions rfl
  have uBits : u.machine.nr 2 = s.machine.nr 2 := controls 2 (by decide)
  have uDone : u.done = false := (congrArg InteractionState.done state).trans running
  have run := prepassChecked_schedulerSkipBirth_online P front tail base n m T ε G S ω u layout
    (atSkip.trans frontLen.symm) alive uDone
  dsimp only at run
  rw [uBits] at run
  obtain ⟨last,arrives,stillAlive,next,restCount,nat',real',keep⟩ := run
  dsimp only
  change let t := advance^[4*s.machine.nr 2+41] s; _
  dsimp only
  let t := advance^[4*s.machine.nr 2+13] u
  have runs : advance^[4*s.machine.nr 2+41] s = t := by
    rw [show 4*s.machine.nr 2+41 = (4*s.machine.nr 2+13)+28 by omega,
      Function.iterate_add_apply advance (4*s.machine.nr 2+13)] <;> rfl
  rw [runs]
  refine ⟨?_,arrives,stillAlive,restCount.trans remaining,?_,nat'.trans nat,real'.trans real,?_,?_,?_,?_,?_,?_⟩
  · exact prepassChecked_administrative_work (a := 28) (b := 4*s.machine.nr 2+13) state last
  · rw [show t.machine.nr 28 = _ from next,show u.machine.nr 28 = _ from atPayload,
      show u.machine.nr 10 = _ from labels,show u.machine.nr 11 = _ from edges]
  all_goals first
    | exact (keep 1 (by decide) (by decide)).trans (controls 1 (by decide))
    | exact (keep 2 (by decide) (by decide)).trans uBits
    | exact (keep 12 (by decide) (by decide)).trans (controls 12 (by decide))
    | exact (keep 56 (by decide) (by decide)).trans (controls 56 (by decide))
    | exact (keep 57 (by decide) (by decide)).trans (controls 57 (by decide))
    | exact ⟨(keep 59 (by decide) (by decide)).trans (controls 59 (by decide)),
        (keep 41 (by decide) (by decide)).trans (controls 41 (by decide)),
        (keep 63 (by decide) (by decide)).trans (controls 63 (by decide)),
        (keep 58 (by decide) (by decide)).trans (controls 58 (by decide))⟩
    | exact (keep 59 (by decide) (by decide)).trans (controls 59 (by decide))
    | exact (keep 41 (by decide) (by decide)).trans (controls 41 (by decide))
    | exact (keep 63 (by decide) (by decide)).trans (controls 63 (by decide))
    | exact (keep 58 (by decide) (by decide)).trans (controls 58 (by decide))



private theorem prepassChecked_schedulerReopenFrame_online (pre post : OnlineProgram) (replay childPC n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let code := contextFrameStartCode.map (relocateBranch pre.length) ++ [ArithmeticInstruction.jump replay]
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 8*s.machine.nr 2+21
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = replay ∧ t.machine.halted = false ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.machine.nr j = s.machine.nr j) := by
  have reopened := prepassImported_schedulerReopenFrame_correct pre.length replay childPC s.machine pc live
  simp only [List.append_assoc] at reopened
  obtain ⟨target,alive,rows,cursor,stride,nat,real,reals,controls⟩ := reopened
  dsimp only
  rw [prepassImported_schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target,alive,rows,cursor,stride,nat,real,reals,controls⟩

private theorem prepassChecked_frameCursor_advance {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s t : InteractionState}
    (atHeader : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (buffer : readOutput (activeChildState t.machine childPC) = rows)
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1)) :
    SchedulerFrameCursor entry childPC bits root floor rows rest t := by
  obtain ⟨fuel,decodes⟩ := atHeader.decodes
  have total : frameRecordCount (edit::rest) ≤ rows.length := by
    have length := prepassImported_pieceEditRecords_sum_of_decode decodes
    rw [List.length_drop] at length
    change frameRecordCount (edit::rest) = _ at length
    omega
  have remaining : frameRecordCount (edit::rest) = pieceEditRecords edit+frameRecordCount rest := rfl
  have next : rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit =
      rows.length-frameRecordCount rest := by omega
  refine ⟨pc,live,running,buffer,slot.trans atHeader.slot,width.trans atHeader.width,
    offset.trans atHeader.offset,stride.trans atHeader.stride,?_,?_,?_⟩
  · rw [count,atHeader.count,remaining]; omega
  · rw [cursor,next,physicalChildCell,physicalChildCell,slot,width,offset]
  · cases fuel with
    | zero =>
      cases eq : rows.drop (rows.length-frameRecordCount (edit::rest)) <;> simp [decodeEdits,eq] at decodes
    | succ fuel =>
      have rest := (prepassImported_decodeEdits_frame_at decodes).1
      rw [next] at rest
      exact ⟨fuel,rest⟩

private theorem prepassChecked_SchedulerFirstScan_start (entry childPC bits root floor : ℕ) (rows : Graph)
    (edits : List PieceEdit) (s : InteractionState) (empty : SchedulerEmptyLedger s.machine)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = root) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits) :
    SchedulerFirstScan entry childPC bits root floor rows ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s := by
  have size : frameRecordCount edits = rows.length := prepassImported_pieceEditRecords_sum_of_decode decoded
  have start : rows.length-frameRecordCount edits = 0 := by rw [size,Nat.sub_self]
  refine ⟨⟨pc,live,running,buffer,slot,width,offset,stride,count.trans size.symm,?_,?_⟩,
    rfl,rfl,(prepassImported_SchedulerEmptyLedger_directory empty),?_⟩
  · simpa only [start,show 3*0+1 = 1 by decide] using cursor
  · exact ⟨rows.length,by simpa only [start,List.drop_zero] using decoded⟩
  · intro key
    rw [← width,← offset]
    exact prepassImported_SchedulerEmptyLedger_removal empty key

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable

theorem solution :
  (∀ {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}),
    t = {s with machine := t.machine,work := s.work+(b+a)}) ∧
  (∀ (pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false)
    (running : s.done = false) (empty : s.machine.nr 60 = 0),
    let code := rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 0
    let machine := {s.machine with pc := finish, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[4] s = {s with machine := machine,work := s.work+4}) ∧
  (∀ (P pre post : OnlineProgram) (finish remove erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (rememberRemaining ++ schedulerEditDispatchCode (pre.length+2) finish remove erase birth).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) {kind : ℕ}
    (tagEq : e.id = kind) (tag : kind ≤ 2)
    (hasBirth : kind = 2 → ∃ dims, (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let ticks := (2+(if kind = 2 then 14 else 8)+(if kind = 0 then 4 else if kind = 1 then 6 else 10))+2
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = (if kind = 0 then remove else if kind = 1 then erase else birth) ∧
    t.machine.nr 50 = s.machine.nr 60 ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (kind < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine childPC))[i+1]? = some dims → kind = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+52
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if s.machine.nm (pieceContextAddress s.machine e.u) = 0 then pre.length else retire) ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 60) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    t.machine.nr 56 = s.machine.nr 56 ∧ t.machine.nr 27 = e.u ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 0)
    (absent : s.machine.nm (pieceContextAddress s.machine e.u) = 0),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*s.machine.nr 2+52
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length ∧ t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 60) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 12 = s.machine.nr 12 ∧
    t.machine.nr 56 = s.machine.nr 56) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[18] s
    t = {s with machine := t.machine,work := s.work+18} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧ t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,50,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre skipBirthPayloadCode (.core (.jump again) :: post))
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 4*s.machine.nr 2+41
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)+(dims.id+dims.u)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (replay childPC n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let code := contextFrameStartCode.map (relocateBranch pre.length) ++ [ArithmeticInstruction.jump replay]
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 8*s.machine.nr 2+21
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = replay ∧ t.machine.halted = false ∧
    t.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length ∧
    t.machine.nr 28 = physicalChildCell s.machine 1 ∧ t.machine.nr 12 = 2*2^s.machine.nr 2 ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (entry childPC bits root floor : ℕ) (rows : Graph)
    (edits : List PieceEdit) (s : InteractionState) (empty : SchedulerEmptyLedger s.machine)
    (pc : s.machine.pc = entry) (live : s.machine.halted = false) (running : s.done = false)
    (buffer : readOutput (activeChildState s.machine childPC) = rows)
    (slot : s.machine.nr 1 = root) (width : s.machine.nr 2 = bits) (offset : s.machine.nr 56 = floor)
    (stride : s.machine.nr 12 = 2*2^bits) (count : s.machine.nr 60 = rows.length)
    (cursor : s.machine.nr 28 = physicalChildCell s.machine 1)
    (decoded : decodeEdits rows.length rows = some edits),
    SchedulerFirstScan entry childPC bits root floor rows ⟨frameRecordCount edits,(fun _ => 0),[]⟩ edits s) ∧
  (∀ {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s t : InteractionState}
    (atHeader : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (buffer : readOutput (activeChildState t.machine childPC) = rows)
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1)),
    SchedulerFrameCursor entry childPC bits root floor rows rest t) :=
  ⟨@prepassChecked_administrative_work, @prepassChecked_schedulerCountedDispatch_empty_online, @prepassChecked_schedulerCountedDispatch_online, @prepassChecked_schedulerPrepass_mark, @prepassChecked_schedulerPrepass_remove_absent, @prepassChecked_schedulerPrepass_erase_online, @prepassChecked_schedulerSkipBirth_online, @prepassChecked_schedulerPrepass_birth_online, @prepassChecked_schedulerReopenFrame_online, @prepassChecked_SchedulerFirstScan_start, @prepassChecked_frameCursor_advance⟩

#print axioms solution
