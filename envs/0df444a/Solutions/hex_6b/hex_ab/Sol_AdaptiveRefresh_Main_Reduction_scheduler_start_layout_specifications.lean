-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_start_layout_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T06:41:12.187898+00:00
-- url     : https://prove2.me/submissions/c008721c-54eb-4d4b-86cc-cb2788de344a

import Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_6e.hex_41.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_configuration_specifications
import Theorems.hex_74.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_store_log_specifications
import Theorems.hex_4d.hex_09.Thm_AdaptiveRefresh_Main_Reduction_scheduler_decomposer_input_specifications
import Theorems.hex_8a.hex_1a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_start_specifications
import Theorems.hex_a2.hex_d0.Thm_AdaptiveRefresh_Main_Reduction_scheduler_arena_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_06.hex_80.Thm_AdaptiveRefresh_Main_Reduction_child_memory_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initializedFront coreAt from Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
open private moveOnlineProgram from Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart
open private decomposerDimensions writeUnitWeights from Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs

private theorem startupRelocateOnline_add (x y : ℕ) (op : OnlineInstruction) :
    relocateOnline x (relocateOnline y op) = relocateOnline (x+y) op :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.2.1 x y op

private theorem moveOnlineProgram_eq_map (base : ℕ) (program : OnlineProgram) :
    moveOnlineProgram base program = program.map (relocateOnline base) := by
  unfold moveOnlineProgram
  apply List.map_congr_left
  intro op _
  cases op with
  | core op => cases op <;> rfl
  | inputNat | inputReal | updateNat | updateReal | uniform | yield => rfl

private theorem startLayout (C K : ℕ) (continuation : OnlineProgram) :
    unweightedSchedulerProgram (schedulerParameterProgram C K continuation) =
      initializedFront C K ++ continuation.map (relocateOnline 121) := by
  simp [initializedFront,unweightedSchedulerProgram,moveOnlineProgram_eq_map,schedulerParameterProgram,
    embedCoreBlock,List.map_map,Function.comp_def,startupRelocateOnline_add,List.append_assoc]

private theorem scheduler_start_layout (C K d : ℕ) (continuation : OnlineProgram) :
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      schedulerInitializedPrefix C K d ++ continuation.map
        (relocateOnline (schedulerInitializedPrefix C K d).length) := by
  unfold denseSchedulerWithArena
  rw [startLayout]
  have fl : (initializedFront C K).length = 121 := rfl
  have zero (op : ArithmeticInstruction) : relocateBranch 0 op = op := by
    cases op <;> simp [relocateBranch]
  have core (op : ArithmeticInstruction) :
      relocateOnline 121 (.core op) = .core (relocateBranch 121 op) := rfl
  simp [schedulerInitializedPrefix,embedCoreBlock,fl,List.map_map,Function.comp_def,
    startupRelocateOnline_add,List.append_assoc,zero,core]

private theorem scheduler_start_absolute (C K d : ℕ) (suffix : OnlineProgram)
    (targets : ∀ op ∈ suffix, SchedulerTargetsAtLeast (schedulerInitializedPrefix C K d).length op) :
    let front := schedulerInitializedPrefix C K d
    let continuation := suffix.map (relativeSchedulerInstruction front.length)
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = front ++ suffix := by
  dsimp only
  rw [scheduler_start_layout,List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id suffix]
  apply List.map_congr_left
  intro op h
  have valid := targets op h
  cases op with
  | core ins =>
    cases ins <;> simp_all [relativeSchedulerInstruction,relocateOnline,relocateBranch,
      SchedulerTargetsAtLeast]
  | _ => rfl

private theorem coreAt_targets {lower base : ℕ} (places : lower ≤ base)
    (code : List ArithmeticInstruction) :
    ∀ op ∈ coreAt base code, SchedulerTargetsAtLeast lower op := by
  intro op h
  obtain ⟨ins,_,rfl⟩ := List.mem_map.mp h
  cases ins <;> simp [SchedulerTargetsAtLeast,relocateBranch] <;> omega

private theorem storeLogArenaCode_length : storeLogArenaCode.length = 28 := rfl

private theorem schedulerBootCode_length (base K entry : ℕ) : (schedulerBootCode base K entry).length = 80 := by
  simp [schedulerBootCode,samplingStrengthCode,coreAt,storeLogArenaCode_length,decomposerInputSetup,
    decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights]

private theorem decomposerInput_targets (lower base : ℕ) (safe : lower ≤ base) :
    ∀ op ∈ decomposerInputSetup base, SchedulerTargetsAtLeast lower op := by
  intro op belongs
  simp only [decomposerInputSetup,List.mem_append] at belongs
  rcases belongs with (((((h|h)|h)|h)|h)|h)
  · simp only [decomposerDimensions,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · obtain ⟨ins,member,rfl⟩ := List.mem_map.mp h
    simp only [allocateChildInputCode,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> trivial
  · simp only [copyDecomposerNatCode,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;> omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> trivial
  · simp only [writeUnitWeights,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [SchedulerTargetsAtLeast] <;> omega

private theorem schedulerBoot_targets (base K entry : ℕ) (safe : base ≤ entry) :
    ∀ op ∈ schedulerBootCode base K entry, SchedulerTargetsAtLeast base op := by
  intro op h
  simp only [schedulerBootCode,List.mem_append,List.mem_singleton] at h
  rcases h with ((strength|log)|setup)|rfl
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp strength
    simp [samplingStrengthCode] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> trivial
  · exact coreAt_targets (by omega) _ op log
  · exact decomposerInput_targets _ _ (by omega) op setup
  · exact safe


open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem bootImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem bootImported_samplingStrengthCode_correct : (∀ (s : ArithmeticState) (K bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (hb : s.rr 2 = (bits : ℝ)),
    let t := (arithmeticStep (samplingStrengthCode K))^[4] s
    t.pc = 4 ∧ t.halted = false ∧ t.rr 62 = (10000*(K*bits^2) : ℕ) ∧ t.rr 63 = 0 ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm) :=
  scheduler_sampler_configuration_specifications.1

private theorem bootImported_storeLogArena_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 42 ≤ j → t.nr j = s.nr j)) :=
  scheduler_store_log_specifications.2.2.1

private theorem bootImported_DecomposerInputLayout_preserve : (∀ {base edges : ℕ} {s t : ArithmeticState}
    (layout : DecomposerInputLayout base edges s)
    (registers : ∀ j, 17 ≤ j → j ≤ 22 → t.nr j = s.nr j),
    DecomposerInputLayout base edges t) :=
  scheduler_decomposer_input_specifications.2.2.2.1

private theorem bootImported_decomposerInputSetup_correct : (∀ (pre post : OnlineProgram) (n m T : ℕ)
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
    bootImported_samplingStrengthCode_correct q.machine samplingK bits rfl live hBits
  have first := bootImported_embedCoreBlock_liveRun pre start (coreAt front.length storeLogArenaCode ++ rest)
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
  have log := bootImported_storeLogArena_correct ready.machine rfl uLive
  have ready2 : ready.machine.nr 2 = s.machine.nr 2 := congrFun holdNatural 2
  dsimp only at log
  rw [ready2] at log
  obtain ⟨vPC,vLive,vSlot,vBits,vFloor,logAddress,empty,vStride,nat,real,rr,naturalFrame⟩ := log
  have second := bootImported_embedCoreBlock_liveRun front storeLogArenaCode rest n m 0 T ε G false S ω ready ticks running vLive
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
  have result := bootImported_decomposerInputSetup_correct front (branch ++ post) n m T ε G S ω q qPos qLive qRun unit qRoom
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
    exact bootImported_DecomposerInputLayout_preserve copied (fun _ _ _ => rfl)
  · intro below
    change u.machine.rm (u.machine.nr 57) = s.machine.rr 7
    rw [uNReg 57 (by decide)]
    exact (uAccuracy (by rwa [metadata,buffer])).trans (qRReg 7 (by decide))
  · change u.machine.nr 38 = ledgerLogAddress (u.machine.nr 2) (u.machine.nr 56) 0
    rw [uNReg 38 (by decide),uNReg 2 (by decide),uNReg 56 (by decide)]
    exact logBase

private theorem firstActivationImported_unweightedScheduler_parameters_ready : (∀ (C K : ℕ) (continuation : OnlineProgram)
    {n m T : ℕ} (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (hn : 0 < n) (hm : n < m),
    let t := interaction (unweightedSchedulerProgram (schedulerParameterProgram C K continuation))
      n m 0 T ε G false S ω (5 * capacityBits m + 28)
    t.machine.pc = 121 ∧ t.work = 5 * capacityBits m + 28 ∧
      t.done = false ∧ t.machine.halted = false ∧
      t.machine.rr 6 = schedulerConductance K m ∧
      t.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.G = G ∧ t.outputs = [] ∧ t.machine.nr 2 = capacityBits m ∧
      t.machine.rr 2 = (capacityBits m : ℝ) ∧
      t.machine.nm = (fun _ => 0) ∧ t.machine.rm = (fun _ => 0) ∧
      t.history = ([],[],[]) ∧ (∀ j, 63 ≤ j → t.machine.nr j = 0 ∧ t.machine.rr j = 0)) :=
  scheduler_dense_start_specifications.2.2.2.2

private theorem firstActivationImported_schedulerArenaCode_correct : (∀ (d : ℕ) (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let bits := (d+1)*s.nr 2
    let stride := 2^bits
    let t := (arithmeticStep (schedulerArenaCode d))^[d+4+(4*bits+6)+8] s
    t.pc = (schedulerArenaCode d).length ∧ t.halted = false ∧
      t.nr 1 = 1 ∧ t.nr 2 = bits ∧ t.nr 59 = 2 ∧ t.nr 57 = 8*stride ∧
      t.nr 58 = 18*stride ∧ t.nr 56 = 32*stride ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr) :=
  scheduler_arena_specifications.2

private theorem firstActivationImported_schedulerArena_high_registers : (∀ (d ticks j : ℕ) (s : ArithmeticState) (high : 63 ≤ j),
    let t := (arithmeticStep (schedulerArenaCode d))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) :=
  scheduler_arena_specifications.1

private theorem firstActivationImported_capacity_lt_two_pow_bits : (∀ (capacity : ℕ),
    capacity < 2 ^ capacityBits capacity) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.1

private theorem firstActivationImported_le_contextAddress : (∀ (bits context address : ℕ),
    address ≤ contextAddress bits context address) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

private theorem firstActivationImported_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem firstActivationImported_activeChildState_initial : (∀ (s : ArithmeticState) (live : s.halted = false)
    (registers : ∀ j, 64 ≤ j → s.nr j = 0 ∧ s.rr j = 0)
    (memory : ∀ i, s.nr 56 ≤ i → s.nm i = 0 ∧ s.rm i = 0),
    activeChildState s 0 = ({} : ArithmeticState)) :=
  child_memory_specifications.2.2.2.1

private theorem scheduler_start_ready (C K d : ℕ) (continuation : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m) :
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
      s.history = ([],[],[]) ∧ (∀ j, 63 ≤ j → s.machine.nr j = 0 ∧ s.machine.rr j = 0) := by
  let arena := schedulerArenaCode d
  let tailCode := continuation.map (relocateOnline arena.length)
  let code := embedCoreBlock [] arena tailCode
  let P := unweightedSchedulerProgram (schedulerParameterProgram C K code)
  let b := capacityBits m
  let bits := (d+1)*b
  let ticks := d+4+(4*bits+6)+8
  let init := 5*b+28
  let s := interaction P n m 0 T ε G false S ω init
  obtain ⟨pc,w,hd,hl,hφ,hη,g,outs,bitReg,realBits,natStart,realStart,transcript,highStart⟩ :=
    firstActivationImported_unweightedScheduler_parameters_ready C K code ε G S ω hn hm (T := T)
  change s.machine.nr 2 = b at bitReg
  let z := {s with machine := {s.machine with pc := 0}}
  let v := (arithmeticStep arena)^[ticks] z.machine
  have checked := firstActivationImported_schedulerArenaCode_correct d z.machine rfl hl
  dsimp only at checked
  rw [show z.machine.nr 2 = b from bitReg] at checked
  obtain ⟨vp,live,slot,stride,free,metadataBase,buf,base,natArena,realArena,rr⟩ := checked
  let front := initializedFront C K
  have fl : front.length = 121 := rfl
  have layout : P = embedCoreBlock front arena (tailCode.map (relocateOnline 121)) := by
    rw [show P = _ from startLayout C K code]
    simp [code,embedCoreBlock,fl,List.map_map,Function.comp_def,relocateOnline,relocateBranch,List.append_assoc,front]
    intro a _
    cases a <;> rfl
  have run := bootImported_embedCoreBlock_liveRun front arena (tailCode.map (relocateOnline 121))
    n m 0 T ε G false S ω z ticks hd live
  have start : {z with machine := shiftPC front.length z.machine} = s := by
    change s.machine.pc = 121 at pc
    simp [z,shiftPC,fl,← pc]
  rw [← layout,start] at run
  let f := onlineStep P n m 0 T ε G false S ω
  have all : interaction P n m 0 T ε G false S ω (init+ticks) =
      {z with machine := shiftPC front.length v,work := z.work+ticks} := by
    change f^[init+ticks] {G := G} = _
    rw [Nat.add_comm init ticks,Function.iterate_add_apply]
    exact run
  dsimp only
  rw [all]
  refine ⟨?_,?_,hd,live,slot,stride,free,metadataBase,buf,base,?_,?_,?_,g,outs,
    natArena.trans natStart,realArena.trans realStart,transcript,?_⟩
  · exact congrArg₂ Nat.add fl vp
  · exact congrArg (·+ticks) w
  · exact (congrFun rr 6).trans hφ
  · exact (congrFun rr 7).trans hη
  · exact (congrFun rr 2).trans realBits
  · intro j hj
    have h := firstActivationImported_schedulerArena_high_registers d ticks j z.machine hj
    exact ⟨h.1.trans (highStart j hj).1,h.2.trans (highStart j hj).2⟩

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
    exact (firstActivationImported_capacity_lt_two_pow_bits m).trans_le (Nat.pow_le_pow_right (by decide) bitGrow)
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
  have stateZero := firstActivationImported_activeChildState_initial t.machine tLive initialRegisters initialMemory
  have ledger : SchedulerEmptyLedger t.machine := by
    constructor
    · exact (tNat 0 (Or.inl (by rw [buffer]; positivity))).trans (congrFun nat 0)
    · intro i _
      change t.machine.nm (contextAddress (t.machine.nr 2) 0 (t.machine.nr 56+i)) = 0
      exact (initialMemory _ (firstActivationImported_ledger_address_outside_io (by omega))).1
    · exact (tNReg 59 (by decide)).trans allocation
    · intro ctx _ _ i
      exact initialMemory _ ((Nat.le_add_right _ _).trans (firstActivationImported_le_contextAddress _ _ _))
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

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (C K d : ℕ) (continuation : OnlineProgram),
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      schedulerInitializedPrefix C K d ++ continuation.map
        (relocateOnline (schedulerInitializedPrefix C K d).length)) ∧
  (∀ (C K d : ℕ) (suffix : OnlineProgram)
    (targets : ∀ op ∈ suffix, SchedulerTargetsAtLeast (schedulerInitializedPrefix C K d).length op),
    let front := schedulerInitializedPrefix C K d
    let continuation := suffix.map (relativeSchedulerInstruction front.length)
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = front ++ suffix) ∧
  (∀ (base K entry : ℕ),
    (schedulerBootCode base K entry).length = 80) ∧
  (∀ (base K entry : ℕ) (safe : base ≤ entry),
    ∀ op ∈ schedulerBootCode base K entry, SchedulerTargetsAtLeast base op) ∧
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
  (∀ (C K d : ℕ) (continuation : OnlineProgram)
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
      s.history = ([],[],[]) ∧ (∀ j, 63 ≤ j → s.machine.nr j = 0 ∧ s.machine.rr j = 0)) ∧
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
      t.machine.rr 62 = (10000*(samplingK*b^2) : ℕ)) :=
  ⟨@scheduler_start_layout,
    @scheduler_start_absolute,
    @schedulerBootCode_length,
    @schedulerBoot_targets,
    @schedulerBoot_prologue_ready,
    @schedulerBoot_ready,
    @scheduler_start_ready,
    @SchedulerEmptyLedger.directory,
    @SchedulerEmptyLedger.removal,
    @scheduler_first_activation_from_layout⟩

#print axioms solution
