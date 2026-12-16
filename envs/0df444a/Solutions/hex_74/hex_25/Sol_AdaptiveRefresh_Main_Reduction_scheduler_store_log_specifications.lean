-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_store_log_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T23:05:04.522018+00:00
-- url     : https://prove2.me/submissions/6bf24bd9-0e4c-45ae-bcef-93f5739a3b37

import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_06.hex_80.Thm_AdaptiveRefresh_Main_Reduction_child_memory_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private logPointerSetup encodeLoggedStore from Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1

private theorem storeLogImported_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

private theorem storeLogImported_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

private theorem storeLogImported_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

private theorem storeLogImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem storeLogImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem storeLogImported_schedulerEmbeddedCore_pc_interval : (∀ (pre post : OnlineProgram) (block : List ArithmeticInstruction)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (ticks : ℕ) (pc : s.machine.pc = pre.length) (running : s.done = false)
    (live : ((arithmeticStep block)^[ticks] {s.machine with pc := 0}).halted = false)
    (i : ℕ) (inside : i < ticks),
    let q := (onlineStep (embedCoreBlock pre block post) n m b T ε G dec S ω)^[i] s
    pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+block.length) :=
  child_memory_specifications.1

private theorem storeLogImported_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

theorem ledgerLogAddress_succ (b offset i : ℕ) :
    ledgerLogAddress b offset (i+1) = ledgerLogAddress b offset i + 8*2^b := by
  unfold ledgerLogAddress contextAddress
  ring

theorem ledgerLogAddress_injective (b offset : ℕ) : Function.Injective (ledgerLogAddress b offset) := by
  intro i j eq
  have pos : 0 < 2^b := by positivity
  have h := (storeLogImported_contextAddress_injective pos pos eq).2
  omega

theorem storeLogArena_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 42 ≤ j → t.nr j = s.nr j) := by
  let f := arithmeticStep storeLogArenaCode
  let ticks := 4*s.nr 2+6
  let front : List ArithmeticInstruction := [.natConst 0 1]
  let tail := logPointerSetup ++ contextAddressCode.map (relocateBranch 16) ++
    [.natSub 38 4 1] ++ resetStoreLogCode
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 0 1}
  have first : f s = shiftPC 1 u := by
    simp [f,storeLogArenaCode,u,shiftPC,arithmeticStep,hp,hl]
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  obtain ⟨pos,live,addr,nat,real,_,rr⟩ := storeLogImported_contextAddressCode_correct [] u rfl hl
  simp only [List.append_nil,show u.nr 2 = s.nr 2 by simp [u]] at pos live addr nat real rr
  change v.pc = 9 at pos
  change v.halted = false at live
  have regs (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 7 ≤ j) : v.nr j = s.nr j := by
    have h0 : j ≠ 0 := by omega
    simpa [u,h0] using (storeLogImported_contextAddressCode_registers u ticks j (by omega)).1
  have physical : v.nr 4 = 2^s.nr 2+s.nr 1 := by
    change v.nr 4 = _ at addr
    rw [addr]
    simp [u,contextAddress]
  have calcStride := storeLogImported_relocateBranch_liveRun front contextAddressCode tail u ticks live
  change f^[ticks] (shiftPC 1 u) = shiftPC 1 v at calcStride
  let w : ArithmeticState := {v with
    pc := 0
    nr := Function.update (Function.update v.nr 41 (8*2^s.nr 2)) 0 (s.nr 56+5)}
  have setup : f^[6] (shiftPC 1 v) = shiftPC 16 w := by
    have stride : v.nr 4 - v.nr 1 = 2^s.nr 2 := by rw [physical,regs 1 (by simp),Nat.add_sub_cancel]
    have g0 : storeLogArenaCode[10]? = some (.natSub 41 4 1) := rfl
    have g1 : storeLogArenaCode[11]? = some (.natAdd 41 41 41) := rfl
    have g2 : storeLogArenaCode[12]? = some (.natAdd 41 41 41) := rfl
    have g3 : storeLogArenaCode[13]? = some (.natAdd 41 41 41) := rfl
    have g4 : storeLogArenaCode[14]? = some (.natConst 0 5) := rfl
    have g5 : storeLogArenaCode[15]? = some (.natAdd 0 56 0) := rfl
    simp [f,w,shiftPC,arithmeticStep,Function.iterate_succ_apply',
      pos,live,stride,regs 56 (by omega),g0,g1,g2,g3,g4,g5]
    funext j
    by_cases h0 : j = 0 <;> by_cases h41 : j = 41 <;> simp [h0,h41] <;> ring
  let before := front ++ contextAddressCode.map (relocateBranch 1) ++ logPointerSetup
  let after : List ArithmeticInstruction := [.natSub 38 4 1] ++ resetStoreLogCode
  let z := (arithmeticStep contextAddressCode)^[ticks] w
  have wb : w.nr 2 = s.nr 2 := by simp [w,regs 2 (by simp)]
  obtain ⟨pz,lz,az,nz,rz,_,rrz⟩ := storeLogImported_contextAddressCode_correct [] w rfl live
  simp only [List.append_nil,wb] at pz lz az nz rz rrz
  change z.pc = 9 at pz
  change z.halted = false at lz
  have stored (j : ℕ) (safe : j < 3 ∨ 7 ≤ j) : z.nr j = w.nr j := by
    simpa only [wb] using (storeLogImported_contextAddressCode_registers w (4*w.nr 2+6) j safe).1
  have value : z.nr 4-z.nr 1 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 := by
    have h : z.nr 4 = contextAddress (s.nr 2) (w.nr 1) (w.nr 0) := az
    rw [h,stored 1 (by omega)]
    simp [ledgerLogAddress,w,contextAddress]
  have calcPointer := storeLogImported_relocateBranch_liveRun before contextAddressCode after w ticks lz
  change f^[ticks] (shiftPC 16 w) = shiftPC 16 z at calcPointer
  let destination := ledgerLogAddress (s.nr 2) (s.nr 56) 0
  have finish : f^[3] (shiftPC 16 z) = {z with
      pc := 28
      nr := Function.update (Function.update (Function.update z.nr 38 destination) 8 0) 40 destination} := by
    have g0 : storeLogArenaCode[25]? = some (.natSub 38 4 1) := rfl
    have g1 : storeLogArenaCode[26]? = some (.natConst 8 0) := rfl
    have g2 : storeLogArenaCode[27]? = some (.natAdd 40 38 8) := rfl
    simp [f,arithmeticStep,shiftPC,pz,lz,Function.iterate_succ_apply',value,destination,g0,g1,g2]
  change let t := f^[2*ticks+10] s; _
  dsimp only
  rw [show 2*ticks+10 = 3+(ticks+(6+(ticks+1))) by omega,
    Function.iterate_add_apply f 3 (ticks+(6+(ticks+1))),
    Function.iterate_add_apply f ticks (6+(ticks+1)),Function.iterate_add_apply f 6 (ticks+1),
    Function.iterate_add_apply f ticks 1,Function.iterate_one,first,calcStride,setup,calcPointer,finish]
  refine ⟨rfl,lz,?_,?_,?_,by simp [destination],by simp,?_,nz.trans nat,rz.trans real,rrz.trans rr,?_⟩
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · intro j hj
    simp only [Function.update_of_ne (by omega : j ≠ 38),Function.update_of_ne (by omega : j ≠ 8),
      Function.update_of_ne (by omega : j ≠ 40),stored j (by omega)]
    simp [w,Function.update_of_ne (by omega : j ≠ 41),Function.update_of_ne (by omega : j ≠ 0),regs j (by omega)]

theorem ChildLogConfigured.preserve {s t : ArithmeticState}
    (ready : ChildLogConfigured s) (h : ChildRunFrame s t) : ChildLogConfigured t := by
  obtain ⟨i,base⟩ := ready.cursor
  obtain ⟨j,advance⟩ := h.cursor
  refine ⟨by simpa [h.control 1 (by simp)] using ready.active,
    by simpa [h.control 2 (by simp),h.control 41 (by simp)] using ready.stride,⟨i+j,?_⟩⟩
  rw [advance,base,ready.stride,h.control 2 (by simp),h.control 56 (by simp)]
  unfold ledgerLogAddress contextAddress
  ring

theorem ledgerLogAddress_strictMono (b offset : ℕ) : StrictMono (ledgerLogAddress b offset) := by
  intro i j h
  unfold ledgerLogAddress contextAddress
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  omega

theorem ledgerLogAddress_add (b offset first count : ℕ) :
    ledgerLogAddress b offset (first+count) = ledgerLogAddress b offset first+count*(8*2^b) := by
  unfold ledgerLogAddress contextAddress
  ring

theorem ChildLogSegment.preserve {s t u : ArithmeticState} {log : List (Bool × ℕ)}
    (segment : ChildLogSegment s t log) (cursor : u.nr 40 = t.nr 40)
    (copies : ∀ i, ledgerLogAddress (s.nr 2) (s.nr 56) i < t.nr 40 →
      u.nm (ledgerLogAddress (s.nr 2) (s.nr 56) i) = t.nm (ledgerLogAddress (s.nr 2) (s.nr 56) i)) :
    ChildLogSegment s u log := by
  obtain ⟨first,start,finish,read⟩ := segment
  refine ⟨first,start,cursor.trans finish,?_⟩
  intro i
  have before : ledgerLogAddress (s.nr 2) (s.nr 56) (first+i.val) < t.nr 40 := by
    rw [finish]
    exact ledgerLogAddress_strictMono _ _ (Nat.add_lt_add_left i.isLt first)
  exact (copies _ before).trans (read i)

theorem ChildLogSegment.empty {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (cursor : t.nr 40 = s.nr 40) : ChildLogSegment s t [] := by
  obtain ⟨i,first⟩ := ready.cursor
  refine ⟨i,first,by simpa using cursor.trans first,?_⟩
  intro j
  exact Fin.elim0 j

theorem ChildLogSegment.single {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (bank : Bool) (address : ℕ) (cursor : t.nr 40 = s.nr 40+s.nr 41)
    (written : t.nm (s.nr 40) = 2*address+(if bank then 1 else 0)) :
    ChildLogSegment s t [(bank,address)] := by
  obtain ⟨i,first⟩ := ready.cursor
  refine ⟨i,first,?_ ,?_⟩
  · rw [cursor,first,ready.stride]
    exact (ledgerLogAddress_succ (s.nr 2) (s.nr 56) i).symm
  · intro j
    have val : j.val = 0 := by have h : j.val < 1 := j.isLt; omega
    simpa [encodeLoggedStore,val,← first] using written

theorem ChildLogSegment.append {s t u : ArithmeticState} {old new : List (Bool × ℕ)}
    (left : ChildLogSegment s t old) (right : ChildLogSegment t u new)
    (frame : ChildRunFrame s t) (later : ChildRunFrame t u) (ready : ChildLogConfigured s) :
    ChildLogSegment s u (old ++ new) := by
  obtain ⟨begin,start,paused,first⟩ := left
  obtain ⟨next,after,finish,last⟩ := right
  have bits := frame.control 2 (by simp)
  have offset := frame.control 56 (by simp)
  have whereNext : next = begin+old.length := by
    rw [bits,offset,paused] at after
    exact (ledgerLogAddress_injective _ _ after).symm
  subst next
  refine ⟨begin,start,by simpa only [bits,offset,List.length_append,Nat.add_assoc] using finish,?_⟩
  intro i
  change u.nm (ledgerLogAddress (s.nr 2) (s.nr 56) (begin+i.val)) =
    encodeLoggedStore ((old ++ new)[i.val]'i.isLt)
  by_cases previous : i.val < old.length
  · rw [List.getElem_append_left previous]
    have beforeCursor : ledgerLogAddress (s.nr 2) (s.nr 56) (begin+i.val) < t.nr 40 := by
      rw [paused]
      unfold ledgerLogAddress contextAddress
      have positive : 0 < 2^s.nr 2 := by positivity
      simpa only [Nat.add_zero] using
        (Nat.mul_lt_mul_of_pos_right (by omega : s.nr 56+8*(begin+i.val)+5 <
          s.nr 56+8*(begin+old.length)+5) positive)
    have keep := later.previousLog (begin+i.val)
    rw [bits,offset,frame.control 1 (by simp)] at keep
    exact (keep ready.active beforeCursor).trans (first ⟨i.val,previous⟩)
  · have index : i.val-old.length < new.length := by
      have hi := i.isLt
      have len : (old ++ new).length = old.length + new.length := List.length_append
      omega
    have hit := last ⟨i.val-old.length,index⟩
    change u.nm (ledgerLogAddress (t.nr 2) (t.nr 56) (begin+old.length+(i.val-old.length))) = _ at hit
    rw [bits,offset,show begin+old.length+(i.val-old.length)=begin+i.val by omega] at hit
    rw [List.getElem_append_right (Nat.le_of_not_gt previous)]
    exact hit

theorem appendStoreLog_correct (s : ArithmeticState) (bank : Bool) (address i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2) :
    let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) (i+1) ∧
      t.nm = Function.update s.nm (s.nr 40) (2*s.nr (childReg address)+(if bank then 1 else 0)) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 40 → j ≠ 42 → j ≠ 43 → t.nr j = s.nr j) := by
  simp [appendStoreLogCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,
    cursor,stride,ledgerLogAddress_succ,Nat.two_mul]
  intro j c p b
  simp [c,p,b]

theorem ledgerLogAddress_disjoint_active {b offset i ctx cell : ℕ}
    (positive : 0 < ctx) (fits : ctx < 2^b) :
    ledgerLogAddress b offset i ≠ contextAddress b ctx (offset+cell) := by
  intro eq
  have zeroFit : 0 < 2^b := by positivity
  exact (Nat.ne_of_gt positive) (storeLogImported_contextAddress_injective zeroFit fits eq).1.symm

theorem appendStoreLog_activeChild (s : ArithmeticState) (bank : Bool) (address i pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (positive : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2) :
    let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
    activeChildState t pc = activeChildState s pc := by
  let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
  obtain ⟨_,live,_,nat,real,rr,registers⟩ := appendStoreLog_correct s bank address i hp hl cursor stride
  have keep (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 56 ≤ j) : t.nr j = s.nr j :=
    registers j (by omega) (by omega) (by omega)
  change t.nm = _ at nat
  change t.rm = s.rm at real
  change t.rr = s.rr at rr
  change t.halted = false at live
  have regs : (fun j => t.nr (childReg j)) = fun j => s.nr (childReg j) := by
    funext j
    apply keep
    exact Or.inr (Or.inr (by unfold childReg; omega))
  have cell (j : ℕ) :
      Function.update s.nm (s.nr 40) (2*s.nr (childReg address)+(if bank then 1 else 0))
        (contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell j)) =
      s.nm (contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell j)) := by
    rw [cursor,Function.update_of_ne (Ne.symm (ledgerLogAddress_disjoint_active positive fits))]
  change activeChildState t pc = activeChildState s pc
  simp [activeChildState,virtualState,regs,rr,nat,real,live,hl,keep 1 (by simp),keep 2 (by simp),
    keep 56 (by omega),contextBankView,cell]

theorem appendStoreLog_frame (s : ArithmeticState) (bank : Bool) (address i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2) :
    ChildRunFrame s ((arithmeticStep (appendStoreLogCode bank address))^[5] s) := by
  let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
  obtain ⟨_,_,_,nat,real,_,regs⟩ := appendStoreLog_correct s bank address i hp hl cursor stride
  change t.nm = _ at nat
  change t.rm = s.rm at real
  have cursorStep : t.nr 40 = s.nr 40+s.nr 41 := by
    have h := (appendStoreLog_correct s bank address i hp hl cursor stride).2.2.1
    change t.nr 40 = _ at h
    rw [h,cursor,stride,ledgerLogAddress_succ]
  refine ⟨fun j h => regs j (by omega) (by omega) (by omega),
    ⟨1,by change t.nr 40 = s.nr 40+1*s.nr 41; rw [Nat.one_mul,cursorStep]⟩,
    ?_,?_,fun _ _ => congrFun real _,?_⟩
  · intro i _ below
    change t.nm _ = _
    rw [nat,Function.update_of_ne (Nat.ne_of_lt below)]
  · intro a inside
    have out : s.nr 56 ≤ s.nr 40 := by
      rw [cursor]
      exact storeLogImported_ledger_address_outside_io (by omega)
    rw [nat,Function.update_of_ne (by omega : a ≠ s.nr 40)]
  · intro ctx small _ cell quiet
    have ne : contextAddress (s.nr 2) ctx (s.nr 56+cell) ≠ s.nr 40 := by
      intro eq
      rw [cursor] at eq
      have pos : 0 < 2^s.nr 2 := by positivity
      have h := storeLogImported_contextAddress_injective small pos eq
      rcases quiet with live | reserved
      · exact live h.1
      · exact reserved i (by
          have loc : s.nr 56+cell = s.nr 56+8*i+5 := h.2
          omega)
    change t.nm _ = s.nm _ ∧ t.rm _ = s.rm _
    exact ⟨by rw [nat,Function.update_of_ne ne],by rw [real]⟩

theorem appendStoreLog_online (pre post : OnlineProgram) (bank : Bool) (address i pc n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (positive : 0 < s.machine.nr 1) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (cursor : s.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) :
    let P := embedCoreBlock pre (appendStoreLogCode bank address) post
    let t := (onlineStep P n m b T ε G dec S ω)^[5] s
    t = {s with machine := t.machine,work := s.work+5} ∧
      t.machine.pc = pre.length+5 ∧
      t.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) (i+1) ∧
      t.machine.nm = Function.update s.machine.nm (s.machine.nr 40)
        (2*s.machine.nr (childReg address)+(if bank then 1 else 0)) ∧
      activeChildState t.machine pc = activeChildState s.machine pc ∧ ChildRunFrame s.machine t.machine ∧
      (∀ j < 5, let q := (onlineStep P n m b T ε G dec S ω)^[j] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+5) := by
  let init := {s with machine := {s.machine with pc := 0}}
  let out := (arithmeticStep (appendStoreLogCode bank address))^[5] init.machine
  obtain ⟨pos,live,next,mem,_,_,_⟩ := appendStoreLog_correct init.machine bank address i rfl hl cursor stride
  have restored := appendStoreLog_activeChild init.machine bank address i pc rfl hl positive fits cursor stride
  have frame := appendStoreLog_frame init.machine bank address i rfl hl cursor stride
  have run := storeLogImported_embedCoreBlock_liveRun pre (appendStoreLogCode bank address) post n m b T ε G dec S ω init 5 hd live
  have enter : {init with machine := shiftPC pre.length init.machine} = s := by
    simp [init,shiftPC,← hp]
  rw [enter] at run
  dsimp only
  rw [run]
  change out.pc = 5 at pos
  exact ⟨rfl,congrArg (pre.length+·) pos,next,mem,restored,
    ⟨frame.control,frame.cursor,frame.previousLog,frame.natCell,frame.realCell,frame.privateCell⟩,
    by simpa [appendStoreLogCode] using
      storeLogImported_schedulerEmbeddedCore_pc_interval pre post (appendStoreLogCode bank address) n m b T ε G dec S ω s 5 hp hd live⟩

theorem ChildStoreTrace.append {s t u : ArithmeticState} {first second : List (Bool × ℕ)}
    (left : ChildStoreTrace s first t) (right : ChildStoreTrace t second u) :
    ChildStoreTrace s (first ++ second) u := by
  induction left with
  | nil => exact right
  | noStore hn hr _ ih => exact .noStore hn hr (ih right)
  | natural a v hn hr _ ih => exact .natural a v hn hr (ih right)
  | real a v hn hr _ ih => exact .real a v hn hr (ih right)

theorem ChildStoreTrace.retarget {s t u : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (nat : u.nm = t.nm) (real : u.rm = t.rm) :
    ChildStoreTrace s log u := by
  simpa using trace.append (.noStore nat real (.nil u) : ChildStoreTrace t [] u)

theorem ChildStoreTrace.for_arithmetic_step (code : List ArithmeticInstruction)
    (s : ArithmeticState) (op : ArithmeticInstruction)
    (live : s.halted = false) (fetch : code[s.pc]? = some op) :
    ChildStoreTrace s (childStoreAt op s) (arithmeticStep code s) := by
  let t := arithmeticStep code s
  change ChildStoreTrace s (childStoreAt op s) t
  cases op with
  | natStore addr value =>
    exact .natural (s.nr addr) (s.nr value) (by simp [t,arithmeticStep,live,fetch])
      (by simp [t,arithmeticStep,live,fetch]) (.nil t)
  | realStore addr value =>
    exact .real (s.nr addr) (s.rr value) (by simp [t,arithmeticStep,live,fetch])
      (by simp [t,arithmeticStep,live,fetch]) (.nil t)
  | _ =>
    exact .noStore (by simp [t,arithmeticStep,live,fetch]) (by simp [t,arithmeticStep,live,fetch]) (.nil t)

theorem ChildStoreTrace.outside {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (a : ℕ) :
    ((false,a) ∉ log → t.nm a = s.nm a) ∧
    ((true,a) ∉ log → t.rm a = s.rm a) := by
  induction h with
  | nil => simp
  | noStore nat real _ ih => simpa [nat,real] using ih
  | natural i v nat real _ ih =>
    constructor
    · intro outside
      have ne : a ≠ i := by
        intro eq
        subst i
        exact outside (by simp)
      rw [ih.1 (fun h => outside (List.mem_cons_of_mem _ h)),nat,Function.update_of_ne ne]
    · intro outside
      rw [ih.2 (fun h => outside (List.mem_cons_of_mem _ h)),real]
  | real i v nat real _ ih =>
    constructor
    · intro outside
      rw [ih.1 (fun h => outside (List.mem_cons_of_mem _ h)),nat]
    · intro outside
      have ne : a ≠ i := by
        intro eq
        subst i
        exact outside (by simp)
      rw [ih.2 (fun h => outside (List.mem_cons_of_mem _ h)),real,Function.update_of_ne ne]

theorem ChildStoreTrace.row_unchanged {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (i : ℕ) (existsAtBoth : i < s.nm 0 ↔ i < t.nm 0)
    (id : (false,3*i+1) ∉ log) (u : (false,3*i+2) ∉ log)
    (v : (false,3*i+3) ∉ log) (weight : (true,i) ∉ log) :
    (readOutput s)[i]? = (readOutput t)[i]? := by
  by_cases inside : i < s.nm 0
  · simp [readOutput,inside,existsAtBoth.mp inside,(h.outside _).1 id,
      (h.outside _).1 u,(h.outside _).1 v,(h.outside _).2 weight]
  · have absent : ¬ i < t.nm 0 := fun ht => inside (existsAtBoth.mpr ht)
    simp [readOutput,inside,absent]

theorem ChildStoreTrace.unchanged_off_log {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (i : ℕ) (quiet : i ∉ changedChildRows (s.nm 0) (t.nm 0) log) :
    (readOutput s)[i]? = (readOutput t)[i]? := by
  have lengths : i < s.nm 0 ↔ i < t.nm 0 := by
    have hBound (low : min (s.nm 0) (t.nm 0) ≤ i) (high : i < max (s.nm 0) (t.nm 0)) : False := by
      apply quiet
      apply List.mem_append_left
      apply List.mem_range'_1.mpr
      exact ⟨low,by omega⟩
    constructor
    · intro old
      by_contra absent
      exact hBound (by omega) (by omega)
    · intro new
      by_contra absent
      exact hBound (by omega) (by omega)
  have noRecord (record : Bool × ℕ) (marks : markedChildRow record = some i) : record ∉ log := by
    intro present
    apply quiet
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨record,present,marks⟩
  refine h.row_unchanged i lengths (noRecord _ ?_) (noRecord _ ?_) (noRecord _ ?_) (noRecord _ ?_)
  all_goals simp [markedChildRow] <;> omega

private theorem replayTouchedRows_apply {α : Type*} (old next : ℕ → Option α) (rows : List ℕ) (i : ℕ) :
    (rows.foldl (fun state row => Function.update state row (next row)) old) i =
      if i ∈ rows then next i else old i := by
  induction rows generalizing old with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldl_cons,ih,List.mem_cons,Function.update_apply]
    by_cases same : i = j
    · subst j; simp
    · simp [same]

theorem ChildStoreTrace.replay_projected_rows {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (project : Edge → Option Edge) :
    let rows := changedChildRows (s.nm 0) (t.nm 0) log
    let old i := (readOutput s)[i]?.bind project
    let next i := (readOutput t)[i]?.bind project
    rows.foldl (fun state row => Function.update state row (next row)) old = next := by
  dsimp only
  funext i
  rw [replayTouchedRows_apply]
  split
  · rfl
  · rw [trace.unchanged_off_log i (by assumption)]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (b offset i : ℕ),
    ledgerLogAddress b offset (i+1) = ledgerLogAddress b offset i + 8*2^b) ∧
  (∀ (b offset : ℕ),
    Function.Injective (ledgerLogAddress b offset)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 42 ≤ j → t.nr j = s.nr j)) ∧
  (∀ {s t : ArithmeticState}
    (ready : ChildLogConfigured s) (h : ChildRunFrame s t),
    ChildLogConfigured t) ∧
  (∀ (b offset : ℕ),
    StrictMono (ledgerLogAddress b offset)) ∧
  (∀ (b offset first count : ℕ),
    ledgerLogAddress b offset (first+count) = ledgerLogAddress b offset first+count*(8*2^b)) ∧
  (∀ {s t u : ArithmeticState} {log : List (Bool × ℕ)}
    (segment : ChildLogSegment s t log) (cursor : u.nr 40 = t.nr 40)
    (copies : ∀ i, ledgerLogAddress (s.nr 2) (s.nr 56) i < t.nr 40 →
      u.nm (ledgerLogAddress (s.nr 2) (s.nr 56) i) = t.nm (ledgerLogAddress (s.nr 2) (s.nr 56) i)),
    ChildLogSegment s u log) ∧
  (∀ {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (cursor : t.nr 40 = s.nr 40),
    ChildLogSegment s t []) ∧
  (∀ {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (bank : Bool) (address : ℕ) (cursor : t.nr 40 = s.nr 40+s.nr 41)
    (written : t.nm (s.nr 40) = 2*address+(if bank then 1 else 0)),
    ChildLogSegment s t [(bank,address)]) ∧
  (∀ {s t u : ArithmeticState} {old new : List (Bool × ℕ)}
    (left : ChildLogSegment s t old) (right : ChildLogSegment t u new)
    (frame : ChildRunFrame s t) (later : ChildRunFrame t u) (ready : ChildLogConfigured s),
    ChildLogSegment s u (old ++ new)) ∧
  (∀ (s : ArithmeticState) (bank : Bool) (address i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2),
    let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) (i+1) ∧
      t.nm = Function.update s.nm (s.nr 40) (2*s.nr (childReg address)+(if bank then 1 else 0)) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 40 → j ≠ 42 → j ≠ 43 → t.nr j = s.nr j)) ∧
  (∀ {b offset i ctx cell : ℕ}
    (positive : 0 < ctx) (fits : ctx < 2^b),
    ledgerLogAddress b offset i ≠ contextAddress b ctx (offset+cell)) ∧
  (∀ (s : ArithmeticState) (bank : Bool) (address i pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (positive : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2),
    let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
    activeChildState t pc = activeChildState s pc) ∧
  (∀ (s : ArithmeticState) (bank : Bool) (address i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2),
    ChildRunFrame s ((arithmeticStep (appendStoreLogCode bank address))^[5] s)) ∧
  (∀ (pre post : OnlineProgram) (bank : Bool) (address i pc n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (positive : 0 < s.machine.nr 1) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (cursor : s.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let P := embedCoreBlock pre (appendStoreLogCode bank address) post
    let t := (onlineStep P n m b T ε G dec S ω)^[5] s
    t = {s with machine := t.machine,work := s.work+5} ∧
      t.machine.pc = pre.length+5 ∧
      t.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) (i+1) ∧
      t.machine.nm = Function.update s.machine.nm (s.machine.nr 40)
        (2*s.machine.nr (childReg address)+(if bank then 1 else 0)) ∧
      activeChildState t.machine pc = activeChildState s.machine pc ∧ ChildRunFrame s.machine t.machine ∧
      (∀ j < 5, let q := (onlineStep P n m b T ε G dec S ω)^[j] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+5)) ∧
  (∀ {s t u : ArithmeticState} {first second : List (Bool × ℕ)}
    (left : ChildStoreTrace s first t) (right : ChildStoreTrace t second u),
    ChildStoreTrace s (first ++ second) u) ∧
  (∀ {s t u : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (nat : u.nm = t.nm) (real : u.rm = t.rm),
    ChildStoreTrace s log u) ∧
  (∀ (code : List ArithmeticInstruction)
    (s : ArithmeticState) (op : ArithmeticInstruction)
    (live : s.halted = false) (fetch : code[s.pc]? = some op),
    ChildStoreTrace s (childStoreAt op s) (arithmeticStep code s)) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (a : ℕ),
    ((false,a) ∉ log → t.nm a = s.nm a) ∧
    ((true,a) ∉ log → t.rm a = s.rm a)) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (i : ℕ) (existsAtBoth : i < s.nm 0 ↔ i < t.nm 0)
    (id : (false,3*i+1) ∉ log) (u : (false,3*i+2) ∉ log)
    (v : (false,3*i+3) ∉ log) (weight : (true,i) ∉ log),
    (readOutput s)[i]? = (readOutput t)[i]?) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (h : ChildStoreTrace s log t) (i : ℕ) (quiet : i ∉ changedChildRows (s.nm 0) (t.nm 0) log),
    (readOutput s)[i]? = (readOutput t)[i]?) ∧
  (∀ {s t : ArithmeticState} {log : List (Bool × ℕ)}
    (trace : ChildStoreTrace s log t) (project : Edge → Option Edge),
    let rows := changedChildRows (s.nm 0) (t.nm 0) log
    let old i := (readOutput s)[i]?.bind project
    let next i := (readOutput t)[i]?.bind project
    rows.foldl (fun state row => Function.update state row (next row)) old = next) :=
  ⟨@ledgerLogAddress_succ,
    @ledgerLogAddress_injective,
    @storeLogArena_correct,
    @ChildLogConfigured.preserve,
    @ledgerLogAddress_strictMono,
    @ledgerLogAddress_add,
    @ChildLogSegment.preserve,
    @ChildLogSegment.empty,
    @ChildLogSegment.single,
    @ChildLogSegment.append,
    @appendStoreLog_correct,
    @ledgerLogAddress_disjoint_active,
    @appendStoreLog_activeChild,
    @appendStoreLog_frame,
    @appendStoreLog_online,
    @ChildStoreTrace.append,
    @ChildStoreTrace.retarget,
    @ChildStoreTrace.for_arithmetic_step,
    @ChildStoreTrace.outside,
    @ChildStoreTrace.row_unchanged,
    @ChildStoreTrace.unchanged_off_log,
    @ChildStoreTrace.replay_projected_rows⟩

#print axioms solution
