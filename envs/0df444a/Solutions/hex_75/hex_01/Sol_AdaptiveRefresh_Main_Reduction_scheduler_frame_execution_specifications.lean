-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_frame_execution_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T08:42:16.242924+00:00
-- url     : https://prove2.me/submissions/ead47712-1990-4479-b11e-9293b216754c

import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Theorems.hex_54.hex_05.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_table_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

private theorem frameExecutionImported_storedChildOutput
    {regs : List (Bool × ℕ)} {s q : ArithmeticState} (parked : StoredChild regs s q) :
    readOutput (activeChildState s q.pc) = readOutput q :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.1 parked

private theorem frameExecutionImported_rememberRemaining_correct : (∀ (base : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false),
    let code := List.replicate base .halt ++ rememberRemaining
    (arithmeticStep code)^[2] s =
      {s with pc := base+2, nr := Function.update (Function.update s.nr 8 0) 50 (s.nr 60)}) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.2.2.2.1

private theorem frameExecutionImported_markRemoval_correct : (∀ (s : ArithmeticState) (base again retire : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2),
    let code := List.replicate base .halt ++ markRemoval base again retire
    let t := (arithmeticStep code)^[8*s.nr 2+36] s
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    t.pc = (if s.nm (pieceContextAddress s (s.nr 27)) = 0 then again else retire) ∧
    t.halted = false ∧ t.nr 27 = s.nr 27 ∧
    t.nm = Function.update s.nm address (s.nr 50) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧
    (∀ j, 8 < j → j ≠ 26 → j ≠ 49 → j ≠ 27 → t.nr j = s.nr j)) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem frameExecutionImported_replayRemoval_correct : (∀ (s : ArithmeticState) (base again : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2)
    (bound : s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)) ≤ s.nr 50),
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    let last := s.nm address = s.nr 50
    let ticks := if last then 8*s.nr 2+40 else 4*s.nr 2+20
    let t := (arithmeticStep (List.replicate base .halt ++ replayRemoval base again))^[ticks] s
    t.pc = again ∧ t.halted = false ∧
      t.nm = (if last then Function.update s.nm address 0 else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j)) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem frameExecutionImported_replayIfSurvives_correct : (∀ (s : ArithmeticState) (base skip handler : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2),
    let mark := s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27))
    let ticks := 4*s.nr 2+18+(if mark = 0 then 2 else 3)
    let code := List.replicate base .halt ++ replayIfSurvives base skip handler
    let t := (arithmeticStep code)^[ticks] s
    t.pc = (if 0 < mark ∧ mark < s.nr 50 then skip else handler) ∧ t.halted = false ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j) :=
  scheduler_frame_table_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem frameExecutionImported_schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem frameExecutionImported_contextFrameStart_correct : (∀ (s : ArithmeticState) (pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 4*s.nr 2+6
    let t := (arithmeticStep contextFrameStartCode)^[2*ticks+8] s
    t.pc = 26 ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s pc)).length ∧
      t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j)) :=
  scheduler_edit_dispatch_specifications.2.1

private theorem frameExecutionImported_schedulerParkCode_length : (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (schedulerParkCode base regs).length = 14*regs.length+24) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem frameExecutionImported_schedulerPark_correct : (∀ (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s : ArithmeticState) (childPC : ℕ) (hp : s.pc = pre.length) (hl : s.halted = false)
    (fits : s.nr 1 < 2^s.nr 2) (supported : RegistersSupported regs (activeChildState s childPC))
    (prefixRoom : metadataHead s+9 ≤ s.nr 56),
    let P := pre ++ schedulerParkCode pre.length regs ++ post
    let ticks := regs.length*(4*s.nr 2+11)+24
    let t := (arithmeticStep P)^[ticks] s
    t.pc = pre.length+14*regs.length+24 ∧ t.halted = false ∧
      StoredChild regs t (activeChildState s childPC) ∧
      (∀ j : Fin 9, t.nm (metadataHead s+j.val) = s.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → t.nr j = s.nr j) ∧
      (∀ i < s.nr 56, i < metadataHead s ∨ metadataHead s+9 ≤ i → t.nm i = s.nm i ∧ t.rm i = s.rm i) ∧
      (∀ i, 0 < s.nr 1 → (∀ k, i ≠ 8*k+5) →
        contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i ∧
        contextBankView t.rm (s.nr 56) (s.nr 2) 0 i = contextBankView s.rm (s.nr 56) (s.nr 2) 0 i) ∧
      (∀ i, 0 < s.nr 1 → let a := contextAddress (s.nr 2) 0 (s.nr 56+8*i+5)
        a < s.nr 40 → t.nm a = s.nm a) ∧
      (∀ ctx < 2^s.nr 2, ctx ≠ s.nr 1 → 0 < ctx → ∀ i,
        contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
        contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i) ∧
      t.rr 62 = s.rr 62) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem frameExecutionImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem frameExecutionChecked_schedulerRememberRemaining_online (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let P := pre ++ rememberRemaining.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 (s.machine.nr 60)
    let machine := {s.machine with pc := pre.length+2, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[2] s = {s with machine := machine,work := s.work+2} := by
  have init := frameExecutionImported_rememberRemaining_correct pre.length s.machine pc live
  have endpoint : ((arithmeticStep (List.replicate pre.length .halt ++ rememberRemaining))^[2]
      s.machine).halted = false := by rw [init]; exact live
  dsimp only
  rw [frameExecutionImported_schedulerAbsoluteCore_run pre post rememberRemaining n m T ε G S ω s 2 running endpoint,init]

private theorem frameExecutionChecked_schedulerMarkRemoval_online (P pre post : OnlineProgram) (again retire n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (markRemoval pre.length again retire).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) :
    let ticks := 8*s.machine.nr 2+36
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = 0 then again else retire) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = s.machine.nr 27 ∧
    t.machine.nm = Function.update s.machine.nm address (s.machine.nr 50) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧
    (∀ j, 8 < j → j ≠ 26 → j ≠ 49 → j ≠ 27 → t.machine.nr j = s.machine.nr j) := by
  subst P
  obtain ⟨target,alive,key,nat,real,reals,slot,bits,controls⟩ :=
    frameExecutionImported_markRemoval_correct s.machine pre.length again retire pc live stride
  dsimp only
  rw [frameExecutionImported_schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target,alive,key,nat,real,reals,slot,bits,controls⟩

private theorem frameExecutionChecked_schedulerReplayGuard_online (P pre post : OnlineProgram) (skip handler n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (replayIfSurvives pre.length skip handler).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) :
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27))
    let ticks := 4*s.machine.nr 2+18+(if mark = 0 then 2 else 3)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 50 then skip else handler) ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j := by
  subst P
  obtain ⟨target,alive,nat,real,reals,controls⟩ := frameExecutionImported_replayIfSurvives_correct s.machine pre.length skip handler pc live stride
  dsimp only
  rw [frameExecutionImported_schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target,alive,nat,real,reals,controls⟩

private theorem frameExecutionChecked_schedulerReplayRemoval_online (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (replayRemoval pre.length again).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2)
    (bound : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)) ≤
      s.machine.nr 50) :
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)
    let last := s.machine.nm address = s.machine.nr 50
    let ticks := if last then 8*s.machine.nr 2+40 else 4*s.machine.nr 2+20
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nm = (if last then Function.update s.machine.nm address 0 else s.machine.nm) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j := by
  subst P
  obtain ⟨target,alive,nat,real,reals,controls⟩ := frameExecutionImported_replayRemoval_correct s.machine pre.length again pc live stride bound
  dsimp only
  rw [frameExecutionImported_schedulerAbsoluteCore_run pre post _ n m T ε G S ω s _ running alive]
  exact ⟨rfl,target,alive,nat,real,reals,controls⟩

private theorem frameExecutionChecked_schedulerDecompositionCallback_ready (pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (dispatch childPC n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (hp : s.machine.pc = pre.length) (live : s.machine.halted = false)
    (running : s.done = false) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56) :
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
    t.machine.rr 62 = s.machine.rr 62 := by
  let P := pre ++ schedulerDecompositionCallback pre.length dispatch regs ++ post
  let advance := onlineStep P n m 0 T ε G false S ω
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  let park := schedulerParkCode pre.length regs
  let lead := pre ++ park.map OnlineInstruction.core
  let finish : List ArithmeticInstruction := [.natConst 8 0,.natAdd 61 12 8,.jump dispatch]
  let endFrame := lead ++ coreAt lead.length contextFrameStartCode
  let parkTime := regs.length*(4*s.machine.nr 2+11)+24
  let frameTime := 2*(4*s.machine.nr 2+6)+8
  let q := (arithmeticStep (pad++park))^[parkTime] s.machine
  let parked := {s with machine := q, work := s.work+parkTime}
  have leadLen : lead.length = pre.length+14*regs.length+24 := by
    simp [lead,park,frameExecutionImported_schedulerParkCode_length,Nat.add_assoc]
  have pPC : s.machine.pc = pad.length := by simpa [pad] using hp
  obtain ⟨qPC,qLive,stored,parkMeta,parkReg,parkLow,parkBanks,_,parkOthers,parkStrength⟩ :=
    frameExecutionImported_schedulerPark_correct pad [] regs s.machine childPC pPC live fits supported room
  simp only [List.append_nil,show pad.length = pre.length by simp [pad]] at qPC qLive stored parkMeta parkReg parkLow parkBanks parkOthers parkStrength
  change StoredChild regs q (activeChildState s.machine childPC) at stored
  change ∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → q.nr j = s.machine.nr j at parkReg
  have parkedAt : q.pc = lead.length := by rw [leadLen]; exact qPC
  have parkRun : advance^[parkTime] s = parked := by
    let rest := coreAt lead.length contextFrameStartCode ++ finish.map OnlineInstruction.core ++ post
    have run := frameExecutionImported_schedulerAbsoluteCore_run pre rest park n m T ε G S ω s parkTime running qLive
    have link : pre ++ park.map OnlineInstruction.core ++ rest = P := by
      simp [rest,lead,park,finish,P,schedulerDecompositionCallback,List.append_assoc]
    rw [link] at run
    exact run
  let localInput := {q with pc := 0}
  let frame := (arithmeticStep contextFrameStartCode)^[frameTime] localInput
  obtain ⟨fPC,fLive,count,cursor,stride,natMem,realMem,realRegs,frameReg⟩ :=
    frameExecutionImported_contextFrameStart_correct localInput childPC rfl qLive
  have bits : localInput.nr 2 = s.machine.nr 2 := parkReg 2 (by simp)
  simp only [bits] at fPC fLive count cursor stride natMem realMem realRegs frameReg
  let scanned := {parked with machine := shiftPC lead.length frame, work := parked.work+frameTime}
  have enter : {parked with machine := shiftPC lead.length localInput} = parked := by
    rw [← parkedAt]
    simp [parked,shiftPC,localInput]
  have scanRun : advance^[frameTime] parked = scanned := by
    have run := frameExecutionImported_embedCoreBlock_liveRun lead contextFrameStartCode (finish.map .core++post) n m 0 T ε G false S ω
      ({parked with machine := localInput} : InteractionState) frameTime running fLive
    have link : embedCoreBlock lead contextFrameStartCode (finish.map .core++post) = P := by
      simp [P,embedCoreBlock,coreAt,schedulerDecompositionCallback,lead,park,finish,List.append_assoc]
    rw [link] at run
    simpa only [advance,scanned,enter] using run
  have hFrameWords : contextFrameStartCode.length = 26 := rfl
  have scanPC : scanned.machine.pc = endFrame.length := by
    change lead.length + frame.pc = endFrame.length
    rw [show frame.pc = 26 from fPC]
    simp [endFrame,coreAt,hFrameWords]
  let resultRegs := Function.update (Function.update scanned.machine.nr 8 0) 61 (scanned.machine.nr 12)
  let result := {scanned.machine with pc := dispatch, nr := resultRegs}
  have endLink : P = endFrame ++ finish.map OnlineInstruction.core ++ post := by
    simp [P,endFrame,lead,park,finish,schedulerDecompositionCallback,List.append_assoc]
  have finishRun : advance^[3] scanned = {scanned with machine := result, work := scanned.work+3} := by
    let code := List.replicate endFrame.length ArithmeticInstruction.halt ++ finish
    have fetch (j : ℕ) : code[endFrame.length+j]? = finish[j]? := by
      unfold code
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left]
    have fetchFirst : code[endFrame.length]? = some (.natConst 8 0) := by simpa [finish] using fetch 0
    have fetchSecond : code[endFrame.length+1]? = some (.natAdd 61 12 8) := by simpa [finish] using fetch 1
    have fetchThird : code[endFrame.length+2]? = some (.jump dispatch) := by simpa [finish] using fetch 2
    have scannedLive : scanned.machine.halted = false := fLive
    have executed : (arithmeticStep code)^[3] scanned.machine = result := by
      simp [Function.iterate_succ_apply',arithmeticStep,scannedLive,scanPC,fetchFirst,fetchSecond,fetchThird,
        Nat.add_assoc,result,resultRegs]
    have ready : ((arithmeticStep code)^[3] scanned.machine).halted = false := by
      rw [executed]; exact scannedLive
    have run := frameExecutionImported_schedulerAbsoluteCore_run endFrame post finish n m T ε G S ω scanned 3 running ready
    change (onlineStep (endFrame++finish.map .core++post) n m 0 T ε G false S ω)^[3] scanned =
      {scanned with machine := (arithmeticStep code)^[3] scanned.machine, work := scanned.work+3} at run
    rw [← endLink,executed] at run
    exact run
  have sameAddress : result.nr 1 = q.nr 1 ∧ result.nr 2 = q.nr 2 ∧ result.nr 56 = q.nr 56 := by
    exact ⟨frameReg 1 (by simp) (by decide) (by decide),frameReg 2 (by simp) (by decide) (by decide),
      frameReg 56 (by omega) (by decide) (by decide)⟩
  have nn : result.nm = q.nm := natMem
  have rr : result.rm = q.rm := realMem
  have storedResult : StoredChild regs result (activeChildState s.machine childPC) := by
    obtain ⟨n1,n2,n56⟩ := sameAddress
    refine ⟨stored.supported,?_,?_,?_,?_,stored.live⟩
    · simpa only [slotAddressOfRegister,n1,n2,n56,nn] using stored.natReg
    · simpa only [slotAddressOfRegister,n1,n2,n56,rr] using stored.realReg
    · simpa only [activeChildState,contextBankView,n1,n2,n56,nn] using stored.natMem
    · simpa only [activeChildState,contextBankView,n1,n2,n56,rr] using stored.realMem
  dsimp only
  change let t := advance^[parkTime+frameTime+3] s; _
  dsimp only
  rw [show parkTime+frameTime+3 = 3+(frameTime+parkTime) by omega,
    Function.iterate_add_apply advance 3,Function.iterate_add_apply advance frameTime,parkRun,scanRun,finishRun]
  refine ⟨?_,rfl,fLive,storedResult,?_,?_,stride,stride,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [scanned,parked,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · have output := frameExecutionImported_storedChildOutput (s := q) stored
    exact count.trans (congrArg List.length output)
  · change frame.nr 28 = _
    change frame.nr 28 = physicalChildCell q 1 at cursor
    simpa only [physicalChildCell,parkReg 1 (by simp),parkReg 2 (by simp),parkReg 56 (by omega)] using cursor
  · exact sameAddress.1.trans (parkReg 1 (by simp))
  · exact sameAddress.2.1.trans (parkReg 2 (by simp))
  · exact sameAddress.2.2.trans (parkReg 56 (by omega))
  · intro i below allowed
    change result.nm i = _ ∧ result.rm i = _
    rw [nn,rr]
    exact parkLow i below allowed
  · intro i active allowed
    change contextBankView result.nm _ _ 0 i = _ ∧ contextBankView result.rm _ _ 0 i = _
    rw [nn,rr]
    exact parkBanks i active allowed
  · intro j safe
    have keep : 17 ≤ j ∧ j ≠ 8 ∧ j ≠ 28 ∧ j ≠ 60 ∧ j ≠ 61 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      omega
    have eq := frameReg j (by omega) keep.2.2.1 keep.2.2.2.1
    have resultRegister : result.nr j = frame.nr j := by
      change Function.update (Function.update scanned.machine.nr 8 0) 61
        (scanned.machine.nr 12) j = frame.nr j
      rw [Function.update_of_ne keep.2.2.2.2,Function.update_of_ne keep.2.1]
      rfl
    exact resultRegister.trans (eq.trans (parkReg j (by omega)))
  · intro j
    rw [show result.nm = q.nm from nn]
    exact parkMeta j
  · intro ctx small different positive i
    rw [show result.nm = q.nm from nn,show result.rm = q.rm from rr]
    exact parkOthers ctx small different positive i
  · have stable : result.rr 62 = q.rr 62 := congrFun realRegs 62
    exact stable.trans parkStrength

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable

theorem solution :
  (∀ (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ rememberRemaining.map OnlineInstruction.core ++ post
    let regs := Function.update (Function.update s.machine.nr 8 0) 50 (s.machine.nr 60)
    let machine := {s.machine with pc := pre.length+2, nr := regs}
    (onlineStep P n m 0 T ε G false S ω)^[2] s = {s with machine := machine,work := s.work+2}) ∧
  (∀ (P pre post : OnlineProgram) (again retire n m T : ℕ)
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
    (∀ j, 8 < j → j ≠ 26 → j ≠ 49 → j ≠ 27 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (skip handler n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (replayIfSurvives pre.length skip handler).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2),
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27))
    let ticks := 4*s.machine.nr 2+18+(if mark = 0 then 2 else 3)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 50 then skip else handler) ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (replayRemoval pre.length again).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2)
    (bound : s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)) ≤
      s.machine.nr 50),
    let address := frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27)
    let last := s.machine.nm address = s.machine.nr 50
    let ticks := if last then 8*s.machine.nr 2+40 else 4*s.machine.nr 2+20
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nm = (if last then Function.update s.machine.nm address 0 else s.machine.nm) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j) ∧
  (∀ (pre post : OnlineProgram) (regs : List (Bool × ℕ))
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
  ⟨@frameExecutionChecked_schedulerRememberRemaining_online, @frameExecutionChecked_schedulerMarkRemoval_online, @frameExecutionChecked_schedulerReplayGuard_online, @frameExecutionChecked_schedulerReplayRemoval_online, @frameExecutionChecked_schedulerDecompositionCallback_ready⟩

#print axioms solution
