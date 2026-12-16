-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_frame_table_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T08:19:12.244088+00:00
-- url     : https://prove2.me/submissions/2c4360e8-b444-4e03-b10e-6a087a869ff1

import Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_b9.hex_8c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_directory_specifications
import Theorems.hex_20.hex_a8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_output_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
universe bundle_u2

namespace AdaptiveRefresh.Main.Reduction
open private removalKeyCode from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private removalAccessTail from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private skipBirthInput from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private skipBirthTail from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem frameTableImported_contextFrameStart_correct : (∀ (s : ArithmeticState) (pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false),
    let ticks := 4*s.nr 2+6
    let t := (arithmeticStep contextFrameStartCode)^[2*ticks+8] s
    t.pc = 26 ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s pc)).length ∧
      t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j)) :=
  scheduler_edit_dispatch_specifications.2.1

private theorem frameTableImported_pieceDirectoryCode_correct : (∀ (s : ArithmeticState) (store : Bool)
    (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep (pieceDirectoryCode store))^[4*s.nr 2+10] s
    let a := pieceDirectoryAddress s (s.nr 27)
    t.pc = 13 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 4 = a ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 8 < j → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm a (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm a)) :=
  scheduler_directory_specifications.2.2.2

private theorem frameTableImported_ledgerOwnerPointer_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep ledgerOwnerPointerCode)^[4*s.nr 2+13] s
    t.pc = 16 ∧ t.halted = false ∧
      t.nr 4 = ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) :=
  scheduler_ledger_output_specifications.{0, 0, 0}.1

private theorem frameTableImported_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

private theorem frameTableImported_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

private theorem frameTableImported_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

private theorem frameTableImported_contextBankView_store : (∀ {A : Type bundle_u2} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits),
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other) :=
  scheduler_memory_kernel_specifications.{0, bundle_u2, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.1

private theorem frameTableImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem frameTableChecked_frameRemovalAddress_injective (bits base : ℕ) :
    Function.Injective (frameRemovalAddress bits base) := by
  intro a b eq
  have pos : 0 < 2^bits := by positivity
  have h := (frameTableImported_contextAddress_injective pos pos eq).2
  change base+8*a+7 = base+8*b+7 at h
  omega

private theorem frameTableChecked_frameRemovalAddress_ne_directory (s : ArithmeticState) (key index : ℕ) :
    frameRemovalAddress (s.nr 2) (s.nr 56) key ≠ pieceDirectoryAddress s index := by
  intro collision
  have positive : 0 < 2^(s.nr 2) := by positivity
  have eq := (frameTableImported_contextAddress_injective positive positive collision).2
  change s.nr 56+8*key+7 = s.nr 56+2*index at eq
  omega

private theorem frameTableChecked_frameRemovalAddress_separate (s : ArithmeticState) (key nodeSlot row field i ctx cell : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2) :
    let a := frameRemovalAddress (s.nr 2) (s.nr 56) key
    a ≠ pieceDirectoryAddress s i ∧
    a ≠ ledgerRowAddress (s.nr 2) (s.nr 56) nodeSlot row field ∧
    a ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ ledgerLogAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ contextAddress (s.nr 2) ctx (s.nr 56+cell) := by
  have pos : 0 < 2^s.nr 2 := by positivity
  dsimp only
  refine ⟨frameTableChecked_frameRemovalAddress_ne_directory s key i,?_,?_,?_,?_⟩
  · intro collision
    have eq := (frameTableImported_contextAddress_injective pos pos collision).2
    change s.nr 56+8*key+7 = s.nr 56+32*contextAddress (s.nr 2) nodeSlot row+8*field+1 at eq
    omega
  · intro collision
    have eq := (frameTableImported_contextAddress_injective pos pos collision).2
    change s.nr 56+8*key+7 = s.nr 56+8*i+3 at eq
    omega
  · intro collision
    have eq := (frameTableImported_contextAddress_injective pos pos collision).2
    change s.nr 56+8*key+7 = s.nr 56+8*i+5 at eq
    omega
  · intro collision
    have eq := (frameTableImported_contextAddress_injective pos fits collision).1
    omega

private theorem frameTableChecked_frameRemoval_store_directory (s : ArithmeticState) (key value index : ℕ) :
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value (pieceContextAddress s index) =
      s.nm (pieceContextAddress s index) :=
  Function.update_of_ne (frameTableChecked_frameRemovalAddress_ne_directory s key (2*index)).symm _ _

private theorem frameTableChecked_frameRemoval_store_marks (s : ArithmeticState) (key value : ℕ) (marks : ℕ → ℕ)
    (same : ∀ index, s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) index) = marks index)
    (index : ℕ) :
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value
        (frameRemovalAddress (s.nr 2) (s.nr 56) index) = Function.update marks key value index := by
  by_cases eq : index = key
  · subst index
    simp
  · have distinct := (frameTableChecked_frameRemovalAddress_injective (s.nr 2) (s.nr 56)).ne eq
    rw [Function.update_of_ne distinct,Function.update_of_ne eq,same]

private theorem frameTableChecked_frameRemoval_store_context (s : ArithmeticState) (key value ctx : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2) :
    contextBankView (Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
      (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx := by
  unfold frameRemovalAddress
  rw [Nat.add_assoc,frameTableImported_contextBankView_store s.nm value (by positivity : 0 < 2^s.nr 2) fits,
    if_neg (Nat.ne_of_gt active)]

private theorem frameTableChecked_frameRemoval_store_output {s t : ArithmeticState} (key value pc : ℕ)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (active : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2) :
    readOutput (activeChildState t pc) = readOutput (activeChildState s pc) := by
  have natView : (activeChildState t pc).nm = (activeChildState s pc).nm := by
    simp only [activeChildState,nat,slot,bits,floor,frameTableChecked_frameRemoval_store_context s key value (s.nr 1) active fits]
  have realView : (activeChildState t pc).rm = (activeChildState s pc).rm := by
    simp only [activeChildState,real,slot,bits,floor]
  exact congrArg₂ (fun n r => readOutput ({nm := n,rm := r} : ArithmeticState)) natView realView

private theorem frameTableChecked_frameRemovalAccess_correct (s : ArithmeticState) (store : Bool)
    (pc : s.pc = 0) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2) :
    let t := (arithmeticStep (frameRemovalAccessCode store))^[4*s.nr 2+18] s
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    t.pc = 21 ∧ t.halted = false ∧ t.nr 4 = address ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm address (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm address) := by
  let f := arithmeticStep (frameRemovalAccessCode store)
  let regs := Function.update (Function.update s.nr 8 0) 0 (s.nr 27)
  let v := {s with pc := 0, nr := regs}
  have setup : f^[2] s = shiftPC 2 v := by
    simp [f,frameRemovalAccessCode,removalKeyCode,arithmeticStep,pc,live,Function.iterate_succ_apply',shiftPC,v,regs]
  let ticks := 4*s.nr 2+13
  let w := (arithmeticStep ledgerOwnerPointerCode)^[ticks] v
  obtain ⟨pos,alive,pointer,natural,real,realRegs,keep⟩ := frameTableImported_ledgerOwnerPointer_correct v rfl live
  change w.pc = 16 at pos
  change w.halted = false at alive
  change w.nr 4 = ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nr 27) at pointer
  have natural' : w.nm = s.nm := natural
  have real' : w.rm = s.rm := real
  have realRegs' : w.rr = s.rr := realRegs
  have restore (j : ℕ) (ok : j = 1 ∨ j = 2 ∨ 8 < j) : w.nr j = s.nr j :=
    (keep j ok).trans (by simp [v,regs,Function.update_of_ne (by omega : j ≠ 8),Function.update_of_ne (by omega : j ≠ 0)])
  have advance := frameTableImported_relocateBranch_liveRun removalKeyCode ledgerOwnerPointerCode (removalAccessTail store) v ticks alive
  change f^[ticks] (shiftPC 2 v) = shiftPC 2 w at advance
  have address : w.nr 4+w.nr 12+w.nr 12 = frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27) := by
    rw [pointer,restore 12 (by decide),stride]
    unfold ledgerOwnerAddress frameRemovalAddress contextAddress
    ring
  have g0 : (frameRemovalAccessCode store)[18]? = some (.natAdd 4 4 12) := rfl
  have g1 : (frameRemovalAccessCode store)[19]? = some (.natAdd 4 4 12) := rfl
  have g2 : (frameRemovalAccessCode store)[20]? = some (if store then .natStore 4 26 else .natLoad 26 4) := rfl
  dsimp only
  change let t := f^[4*s.nr 2+18] s; _
  dsimp only
  rw [show 4*s.nr 2+18 = 3+(ticks+2) by omega,Function.iterate_add_apply f 3 (ticks+2),
    Function.iterate_add_apply f ticks 2,setup,advance]
  cases store <;> simp [f,Function.iterate_succ_apply',arithmeticStep,shiftPC,pos,alive,
    g0,g1,g2,address,natural',real',realRegs',restore 26 (by decide)]
  all_goals
    refine ⟨restore 1 (by decide),restore 2 (by decide),?_⟩
    intro j ok distinct
    simp [distinct,Function.update_of_ne (by omega : j ≠ 4),restore j (by omega)]

#print axioms frameTableChecked_frameRemovalAccess_correct

private theorem frameTableChecked_skipBirthPayload_correct (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false) :
    let t := (arithmeticStep skipBirthPayloadCode)^[4*s.nr 2+12] s
    t.pc = 15 ∧ t.halted = false ∧ t.nr 28 = s.nr 28+(s.nr 10+s.nr 11)*(3*(2*2^s.nr 2)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.nr j = s.nr j := by
  let f := arithmeticStep skipBirthPayloadCode
  let count := s.nr 10+s.nr 11
  let regs := Function.update (Function.update s.nr 8 (2*count)) 0 (6*count)
  let u := {s with pc := 0, nr := regs}
  have initial : f^[4] s = shiftPC 4 u := by
    simp [f,skipBirthPayloadCode,skipBirthInput,arithmeticStep,Function.iterate_succ_apply',pc,live,
      u,regs,shiftPC,count]
    funext j
    simp only [Function.update_apply]
    split_ifs <;> omega
  let ticks := 4*s.nr 2+6
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  obtain ⟨pos,alive,addr,hn,hr,_,hrr⟩ := frameTableImported_contextAddressCode_correct [] u rfl live
  simp only [List.append_nil,show u.nr 2 = s.nr 2 from rfl] at pos alive addr hn hr hrr
  change v.pc = 9 at pos
  change v.halted = false at alive
  have distance : v.nr 4-s.nr 1 = count*(3*(2*2^s.nr 2)) := by
    change v.nr 4 = _ at addr
    rw [addr]
    change (6*count*2^s.nr 2+s.nr 1)-s.nr 1 = _
    rw [Nat.add_sub_cancel]
    ring
  have keep (j : ℕ) (ok : j = 1 ∨ j = 2 ∨ 8 < j) : v.nr j = s.nr j :=
    ((frameTableImported_contextAddressCode_registers u ticks j (by omega)).1).trans
      (by simp [u,regs,Function.update_of_ne (by omega : j ≠ 8),Function.update_of_ne (by omega : j ≠ 0)])
  have advance := frameTableImported_relocateBranch_liveRun skipBirthInput contextAddressCode skipBirthTail u ticks alive
  change f^[ticks] (shiftPC 4 u) = shiftPC 4 v at advance
  have g0 : skipBirthPayloadCode[13]? = some (.natSub 4 4 1) := rfl
  have g1 : skipBirthPayloadCode[14]? = some (.natAdd 28 28 4) := rfl
  have natBank : v.nm = s.nm := hn
  have realBank : v.rm = s.rm := hr
  have realRegs : v.rr = s.rr := hrr
  dsimp only
  change let t := f^[4*s.nr 2+12] s; _
  dsimp only
  rw [show 4*s.nr 2+12 = 2+(ticks+4) by omega,Function.iterate_add_apply f 2 (ticks+4),
    Function.iterate_add_apply f ticks 4,initial,advance]
  simp [f,Function.iterate_succ_apply',arithmeticStep,shiftPC,pos,alive,g0,g1,keep 1 (by decide),
    keep 28 (by decide),distance,natBank,realBank,realRegs,count]
  refine ⟨keep 2 (by decide),?_⟩
  intro j ok distinct
  simp [distinct,Function.update_of_ne (by omega : j ≠ 4),keep j (by omega)]

#print axioms frameTableChecked_skipBirthPayload_correct

private theorem frameTableChecked_rememberRemaining_correct (base : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false) :
    let code := List.replicate base .halt ++ rememberRemaining
    (arithmeticStep code)^[2] s =
      {s with pc := base+2, nr := Function.update (Function.update s.nr 8 0) 50 (s.nr 60)} := by
  let code := List.replicate base ArithmeticInstruction.halt ++ rememberRemaining
  have fetch (i : ℕ) : code[base+i]? = rememberRemaining[i]? := by
    unfold code
    rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left]
  have first : code[base]? = some (.natConst 8 0) := by simpa [rememberRemaining] using fetch 0
  have second : code[base+1]? = some (.natAdd 50 60 8) := by simpa [rememberRemaining] using fetch 1
  change (arithmeticStep code)^[2] s = _
  simp [arithmeticStep,Function.iterate_succ_apply',pc,live,first,second]

private theorem frameTableChecked_markRemoval_correct (s : ArithmeticState) (base again retire : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2) :
    let code := List.replicate base .halt ++ markRemoval base again retire
    let t := (arithmeticStep code)^[8*s.nr 2+36] s
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    t.pc = (if s.nm (pieceContextAddress s (s.nr 27)) = 0 then again else retire) ∧
    t.halted = false ∧ t.nr 27 = s.nr 27 ∧
    t.nm = Function.update s.nm address (s.nr 50) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧
    (∀ j, 8 < j → j ≠ 26 → j ≠ 49 → j ≠ 27 → t.nr j = s.nr j) := by
  let pad := List.replicate base ArithmeticInstruction.halt
  let code := pad ++ markRemoval base again retire
  let f := arithmeticStep code
  let front : List ArithmeticInstruction := pad ++ [.natConst 8 0,.natAdd 26 50 8]
  let middle : List ArithmeticInstruction := [.natConst 8 0,.natAdd 49 27 8,.natAdd 27 27 27]
  let final : List ArithmeticInstruction := [.natConst 8 0,.natAdd 27 49 8,.natBranch 26 8 again retire]
  let v := {s with pc := 0,nr := Function.update (Function.update s.nr 8 0) 26 (s.nr 50)}
  have fetch (i : ℕ) : code[base+i]? = (markRemoval base again retire)[i]? := by
    unfold code pad
    rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left]
  have start : f^[2] s = shiftPC (base+2) v := by
    have word0 : (markRemoval base again retire)[0]? = some (.natConst 8 0) := rfl
    have a : code[base]? = some (.natConst 8 0) := by simpa only [Nat.add_zero,word0] using fetch 0
    have b : code[base+1]? = some (.natAdd 26 50 8) := fetch 1
    simp [f,arithmeticStep,Function.iterate_succ_apply',pc,live,a,b,v,shiftPC,Nat.add_assoc]
  let aTime := 4*s.nr 2+18
  let q := (arithmeticStep (frameRemovalAccessCode true))^[aTime] v
  obtain ⟨pos,alive,_,real,realRegs,keep,natural⟩ := frameTableChecked_frameRemovalAccess_correct v true rfl live stride
  change q.pc = 21 at pos
  change q.halted = false at alive
  let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
  have written : q.nm = Function.update s.nm address (s.nr 50) := natural
  have aRun := frameTableImported_relocateBranch_liveRun front (frameRemovalAccessCode true)
    (middle ++ (pieceDirectoryCode false).map (relocateBranch (base+26)) ++ final) v aTime alive
  have frontLen : front.length = base+2 := by simp [front,pad]
  have aShape : front ++ (frameRemovalAccessCode true).map (relocateBranch front.length) ++
      (middle ++ (pieceDirectoryCode false).map (relocateBranch (base+26)) ++ final) = code := by
    simp [code,frontLen,front,middle,final,markRemoval,List.append_assoc]
  rw [aShape,frontLen] at aRun
  have preserve (j : ℕ) (ok : j = 1 ∨ j = 2 ∨ 8 < j) (notValue : j ≠ 26) : q.nr j = s.nr j :=
    (keep j ok notValue).trans (by simp [v,notValue,Function.update_of_ne (by omega : j ≠ 8)])
  let regs := Function.update (Function.update (Function.update q.nr 8 0) 49 (s.nr 27)) 27 (2*s.nr 27)
  let u := {q with pc := 0,nr := regs}
  have middleRun : f^[3] (shiftPC (base+2) q) = shiftPC (base+26) u := by
    have a : code[base+23]? = some (.natConst 8 0) := fetch 23
    have b : code[base+24]? = some (.natAdd 49 27 8) := fetch 24
    have c : code[base+25]? = some (.natAdd 27 27 27) := fetch 25
    simp [f,arithmeticStep,Function.iterate_succ_apply',shiftPC,pos,alive,a,b,c,u,regs,
      preserve 27 (by decide) (by decide),Nat.two_mul,Nat.add_assoc]
  let dTime := 4*s.nr 2+10
  let w := (arithmeticStep (pieceDirectoryCode false))^[dTime] u
  have same (j : ℕ) (ok : j = 1 ∨ j = 2 ∨ 8 < j) (h₀ : j ≠ 26) (h₁ : j ≠ 49) (h₂ : j ≠ 27) :
      u.nr j = s.nr j := by
    simp [u,regs,h₁,h₂,Function.update_of_ne (by omega : j ≠ 8),preserve j ok h₀]
  obtain ⟨wpc,wlive,wSlot,wBits,_,_,wReal,wRealRegs,wKeep,wNat,wValue⟩ := frameTableImported_pieceDirectoryCode_correct u false rfl alive
  simp only [same 2 (by decide) (by decide) (by decide) (by decide)] at wpc wlive wSlot wBits wReal wRealRegs wKeep wNat wValue
  change w.pc = 13 at wpc
  change w.halted = false at wlive
  have directory : pieceDirectoryAddress u (u.nr 27) = pieceContextAddress s (s.nr 27) := by
    simp [pieceContextAddress,pieceDirectoryAddress,u,regs,
      preserve 2 (by decide) (by decide),preserve 56 (by decide) (by decide)]
  have separate : address ≠ pieceContextAddress s (s.nr 27) :=
    frameTableChecked_frameRemovalAddress_ne_directory s (s.nr 27) (2*s.nr 27)
  have lookup : w.nr 26 = s.nm (pieceContextAddress s (s.nr 27)) := by
    change w.nr 26 = q.nm (pieceDirectoryAddress u (u.nr 27)) at wValue
    rw [wValue,directory,written,Function.update_of_ne separate.symm]
  let beforeDir := front ++ (frameRemovalAccessCode true).map (relocateBranch (base+2)) ++ middle
  have dirLen : beforeDir.length = base+26 := by
    simp [beforeDir,frontLen,middle,show (frameRemovalAccessCode true).length = 21 from rfl,Nat.add_assoc]
  have dRun := frameTableImported_relocateBranch_liveRun beforeDir (pieceDirectoryCode false) final u dTime wlive
  have dShape : beforeDir ++ (pieceDirectoryCode false).map (relocateBranch beforeDir.length) ++ final = code := by
    rw [dirLen]
    simp [beforeDir,code,front,middle,final,markRemoval,List.append_assoc]
  rw [dShape,dirLen] at dRun
  have wn : w.nm = q.nm := wNat
  have wr : w.rm = s.rm := wReal.trans real
  have wrr : w.rr = s.rr := wRealRegs.trans realRegs
  have keyAt : w.nr 49 = s.nr 27 := by
    have keepKey : w.nr 49 = u.nr 49 := wKeep 49 (by decide) (by decide)
    rw [keepKey]
    simp [u,regs]
  have tail0 : code[base+39]? = some (.natConst 8 0) := fetch 39
  have tail1 : code[base+40]? = some (.natAdd 27 49 8) := fetch 40
  have tail2 : code[base+41]? = some (.natBranch 26 8 again retire) := fetch 41
  dsimp only
  change let t := f^[8*s.nr 2+36] s; _
  dsimp only
  rw [show 8*s.nr 2+36 = 3+(dTime+(3+(aTime+2))) by omega,
    Function.iterate_add_apply f 3,Function.iterate_add_apply f dTime,
    Function.iterate_add_apply f 3,Function.iterate_add_apply f aTime,start,
    show f^[aTime] (shiftPC (base+2) v) = shiftPC (base+2) q from aRun,middleRun,
    show f^[dTime] (shiftPC (base+26) u) = shiftPC (base+26) w from dRun]
  simp [f,arithmeticStep,Function.iterate_succ_apply',shiftPC,wpc,wlive,tail0,tail1,tail2,lookup,keyAt,wn,written,wr,wrr,
    address,Nat.add_assoc]
  refine ⟨wSlot.trans (same 1 (by decide) (by decide) (by decide) (by decide)),wBits,?_⟩
  intro j high notValue notKey notEditKey
  simp only [Function.update_of_ne notEditKey,Function.update_of_ne (by omega : j ≠ 8)]
  exact (wKeep j high notValue).trans (same j (by omega) notValue notKey notEditKey)

private theorem frameTableChecked_schedulerReopenFrame_correct (base replay childPC : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false) :
    let code := List.replicate base .halt ++ contextFrameStartCode.map (relocateBranch base) ++ [.jump replay]
    let t := (arithmeticStep code)^[8*s.nr 2+21] s
    t.pc = replay ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s childPC)).length ∧
    t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j) := by
  let pad := List.replicate base ArithmeticInstruction.halt
  let final : List ArithmeticInstruction := [.jump replay]
  let code := pad ++ contextFrameStartCode.map (relocateBranch base) ++ final
  let f := arithmeticStep code
  let start := {s with pc := 0}
  let ticks := 2*(4*s.nr 2+6)+8
  let q := (arithmeticStep contextFrameStartCode)^[ticks] start
  obtain ⟨pos,alive,count,cursor,stride,nat,real,realRegs,controls⟩ := frameTableImported_contextFrameStart_correct start childPC rfl live
  change q.pc = 26 at pos
  change q.halted = false at alive
  have length : pad.length = base := List.length_replicate
  have atEntry : shiftPC base start = s := by
    change {s with pc := base+0} = s
    rw [Nat.add_zero,← pc]
  have ready := frameTableImported_relocateBranch_liveRun pad contextFrameStartCode final start ticks alive
  simp only [length,atEntry] at ready
  change f^[ticks] s = shiftPC base q at ready
  have words : contextFrameStartCode.length = 26 := rfl
  have fetch : code[base+26]? = some (.jump replay) := by
    unfold code
    rw [List.getElem?_append_right (by simp [length,words]),List.length_append,List.length_map,length,words,Nat.sub_self]
    rfl
  have jump : f (shiftPC base q) = {q with pc := replay} := by
    simp [f,arithmeticStep,shiftPC,pos,alive,fetch]
  dsimp only
  change let t := f^[8*s.nr 2+21] s; _
  dsimp only
  rw [show 8*s.nr 2+21 = 1+ticks by omega,Function.iterate_add_apply f 1,Function.iterate_one,ready,jump]
  exact ⟨rfl,alive,count,cursor,stride,nat,real,realRegs,controls⟩

private theorem frameTableChecked_replayRemoval_correct (s : ArithmeticState) (base again : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2)
    (bound : s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)) ≤ s.nr 50) :
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    let last := s.nm address = s.nr 50
    let ticks := if last then 8*s.nr 2+40 else 4*s.nr 2+20
    let t := (arithmeticStep (List.replicate base .halt ++ replayRemoval base again))^[ticks] s
    t.pc = again ∧ t.halted = false ∧
      t.nm = (if last then Function.update s.nm address 0 else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j) := by
  let pad := List.replicate base ArithmeticInstruction.halt
  let code := pad ++ replayRemoval base again
  let f := arithmeticStep code
  let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
  let mark := s.nm address
  let aTime := 4*s.nr 2+18
  let start := {s with pc := 0}
  let q := shiftPC base ((arithmeticStep (frameRemovalAccessCode false))^[aTime] start)
  obtain ⟨pos₀,alive,_,real,realRegs,keep,natural,markEq⟩ := frameTableChecked_frameRemovalAccess_correct start false rfl live stride
  have pos : q.pc = base+21 := congrArg (base+·) pos₀
  change q.halted = false at alive
  change q.nr 26 = mark at markEq
  change mark ≤ s.nr 50 at bound
  let check : List ArithmeticInstruction :=
    [.natBranch 26 50 (base+22) again,.natBranch 50 26 (base+23) again,.natConst 26 0]
  let updated := (frameRemovalAccessCode true).map (relocateBranch (base+24))
  have first := frameTableImported_relocateBranch_liveRun pad (frameRemovalAccessCode false) (check ++ updated ++ [.jump again]) start aTime alive
  have length : pad.length = base := List.length_replicate
  have rebase : shiftPC base start = s := by
    change {s with pc := base+0} = s
    rw [Nat.add_zero,← pc]
  have load : f^[aTime] s = q := by
    simpa only [length,rebase,q,f,code,replayRemoval,check,updated,List.append_assoc] using first
  have localFetch (i : ℕ) : code[base+i]? = (replayRemoval base again)[i]? := by
    rw [List.getElem?_append_right (show pad.length ≤ base+i by rw [length]; omega),length,Nat.add_sub_cancel_left]
  have a : code[base+21]? = some (.natBranch 26 50 (base+22) again) := (localFetch 21).trans rfl
  have b : code[base+22]? = some (.natBranch 50 26 (base+23) again) := (localFetch 22).trans rfl
  have c : code[base+23]? = some (.natConst 26 0) := (localFetch 23).trans rfl
  have qty : q.nr 50 = s.nr 50 := keep 50 (by decide) (by decide)
  have test : f q = {q with pc := base+22} := by
    simp [f,arithmeticStep,pos,alive,a,markEq,qty,bound]
  by_cases last : mark = s.nr 50
  · have yes : f {q with pc := base+22} = {q with pc := base+23} := by
      simp [f,arithmeticStep,alive,b,markEq,qty,last]
    let u := {q with pc := 0,nr := Function.update q.nr 26 0}
    have zero : f {q with pc := base+23} = shiftPC (base+24) u := by
      simp [f,arithmeticStep,alive,c,u,shiftPC,Nat.add_assoc]
    have reg (j : ℕ) (ok : j = 1 ∨ j = 2 ∨ 8 < j) (h : j ≠ 26) : u.nr j = s.nr j := by
      change Function.update q.nr 26 0 j = _
      rw [Function.update_of_ne h]
      exact keep j ok h
    have localStride : u.nr 12 = 2*2^u.nr 2 := by rw [reg 12 (by decide) (by decide),reg 2 (by decide) (by decide),stride]
    let w := (arithmeticStep (frameRemovalAccessCode true))^[aTime] u
    obtain ⟨endPC,endLive,_,wReal,wRealRegs,wKeep,wNat⟩ := frameTableChecked_frameRemovalAccess_correct u true rfl alive localStride
    simp only [reg 2 (by decide) (by decide)] at endPC endLive wReal wRealRegs wNat wKeep
    let before := pad ++ (frameRemovalAccessCode false).map (relocateBranch base) ++ check
    have beforeLen : before.length = base+24 := by
      simp [before,length,show (frameRemovalAccessCode false).length = 21 from rfl,check,Nat.add_assoc]
    have store : f^[aTime] (shiftPC (base+24) u) = shiftPC (base+24) w := by
      have placed := frameTableImported_relocateBranch_liveRun before (frameRemovalAccessCode true) [.jump again] u aTime endLive
      rw [beforeLen] at placed
      simpa only [before,w,f,code,replayRemoval,check,List.append_assoc] using placed
    have endFetch : code[base+45]? = some (.jump again) := (localFetch 45).trans rfl
    have finished : f (shiftPC (base+24) w) = {w with pc := again} := by
      simp [f,arithmeticStep,shiftPC,show w.pc = 21 from endPC,show w.halted = false from endLive,endFetch,Nat.add_assoc]
    have changeNat : w.nm = Function.update s.nm address 0 := by
      have qNat : q.nm = s.nm := natural
      change w.nm = Function.update q.nm (frameRemovalAddress (s.nr 2) (u.nr 56) (u.nr 27)) 0 at wNat
      rw [wNat,qNat,reg 56 (by decide) (by decide),reg 27 (by decide) (by decide)]
    dsimp only
    change let t := f^[if mark = s.nr 50 then 8*s.nr 2+40 else 4*s.nr 2+20] s; _
    dsimp only
    rw [if_pos last,show 8*s.nr 2+40 = 1+(aTime+(1+(1+(1+aTime)))) by omega,
      Function.iterate_add_apply f 1,Function.iterate_add_apply f aTime,
      Function.iterate_add_apply f 1,Function.iterate_add_apply f 1,Function.iterate_add_apply f 1,
      Function.iterate_one,load,test,yes,zero,store,finished]
    refine ⟨rfl,endLive,?_,wReal.trans real,wRealRegs.trans realRegs,fun j ok h => (wKeep j ok h).trans (reg j ok h)⟩
    change w.nm = (if mark = s.nr 50 then Function.update s.nm address 0 else s.nm)
    rw [if_pos last]
    exact changeNat
  · have no : f {q with pc := base+22} = {q with pc := again} := by
      simp [f,arithmeticStep,alive,b,markEq,qty,show ¬ s.nr 50 ≤ mark by omega]
    dsimp only
    change let t := f^[if mark = s.nr 50 then 8*s.nr 2+40 else 4*s.nr 2+20] s; _
    dsimp only
    rw [if_neg last,show 4*s.nr 2+20 = 1+(1+aTime) by omega,Function.iterate_add_apply f 1,
      Function.iterate_add_apply f 1,Function.iterate_one,load,test,no]
    refine ⟨rfl,alive,?_,real,realRegs,keep⟩
    change q.nm = (if mark = s.nr 50 then Function.update s.nm address 0 else s.nm)
    rw [if_neg last]
    exact natural

private theorem frameTableChecked_replayIfSurvives_correct (s : ArithmeticState) (base skip handler : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2) :
    let mark := s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27))
    let ticks := 4*s.nr 2+18+(if mark = 0 then 2 else 3)
    let code := List.replicate base .halt ++ replayIfSurvives base skip handler
    let t := (arithmeticStep code)^[ticks] s
    t.pc = (if 0 < mark ∧ mark < s.nr 50 then skip else handler) ∧ t.halted = false ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j := by
  let pad := List.replicate base ArithmeticInstruction.halt
  let code := pad ++ replayIfSurvives base skip handler
  let f := arithmeticStep code
  let mark := s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27))
  let ticks := 4*s.nr 2+18
  let start := {s with pc := 0}
  let state := (arithmeticStep (frameRemovalAccessCode false))^[ticks] start
  let q := shiftPC base state
  obtain ⟨localPC,alive,_,real,realRegs,keep,natural,markEq⟩ := frameTableChecked_frameRemovalAccess_correct start false rfl live stride
  have pos : q.pc = base+21 := congrArg (base+·) localPC
  change q.halted = false at alive
  change q.nr 26 = mark at markEq
  let tail : List ArithmeticInstruction := [.natConst 8 0,.natBranch 26 8 handler (base+23),.natBranch 50 26 handler skip]
  have first := frameTableImported_relocateBranch_liveRun pad (frameRemovalAccessCode false) tail start ticks alive
  have length : pad.length = base := List.length_replicate
  have shape : pad ++ (frameRemovalAccessCode false).map (relocateBranch base) ++ tail = code := by
    simp [code,replayIfSurvives,tail,List.append_assoc]
  have placed : shiftPC base start = s := by
    change {s with pc := base+0} = s
    rw [Nat.add_zero,← pc]
  rw [length,shape,placed] at first
  have fetch (i : ℕ) : code[base+i]? = (replayIfSurvives base skip handler)[i]? := by
    unfold code pad
    rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left]
  have f0 : code[base+21]? = some (.natConst 8 0) := fetch 21
  have f1 : code[base+22]? = some (.natBranch 26 8 handler (base+23)) := fetch 22
  have f2 : code[base+23]? = some (.natBranch 50 26 handler skip) := fetch 23
  let tested := {q with pc := base+22,nr := Function.update q.nr 8 0}
  have guard (j : ℕ) (pass : j = 1 ∨ j = 2 ∨ 8 < j) (different : j ≠ 26) : tested.nr j = s.nr j := by
    change Function.update q.nr 8 0 j = _
    rw [Function.update_of_ne (by omega)]
    exact keep j pass different
  have prepare : f q = tested := by simp [f,arithmeticStep,pos,alive,f0,tested,Nat.add_assoc]
  have testedMark : tested.nr 26 = mark := markEq
  have testedQty : tested.nr 50 = s.nr 50 := guard 50 (by decide) (by decide)
  have testedLive : tested.halted = false := alive
  have testedPC : tested.pc = base+22 := rfl
  have zeroReg : tested.nr 8 = 0 := by simp [tested]
  dsimp only
  change let t := f^[ticks+(if mark = 0 then 2 else 3)] s; _
  dsimp only
  rw [Nat.add_comm ticks,Function.iterate_add_apply f,show f^[ticks] s = q from first]
  by_cases zero : mark = 0
  · have jump : f tested = {tested with pc := handler} := by
      simp [f,arithmeticStep,testedPC,testedLive,f1,testedMark,zeroReg,zero]
    rw [if_pos zero,Function.iterate_succ_apply',Function.iterate_one,prepare,jump]
    refine ⟨?_,testedLive,natural,real,realRegs,guard⟩
    change handler = (if 0 < mark ∧ mark < s.nr 50 then skip else handler)
    rw [if_neg (by omega)]
  · have active : 0 < mark := by omega
    let next := {tested with pc := base+23}
    have check : f tested = next := by
      simp [f,arithmeticStep,testedPC,testedLive,f1,testedMark,zeroReg,show ¬ mark ≤ 0 by omega,next]
    have finish : f next = {tested with pc := if s.nr 50 ≤ mark then handler else skip} := by
      simp [f,arithmeticStep,next,testedLive,f2,testedMark,testedQty]
    rw [if_neg zero,Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_one,prepare,check,finish]
    refine ⟨?_,testedLive,natural,real,realRegs,guard⟩
    change (if s.nr 50 ≤ mark then handler else skip) = (if 0 < mark ∧ mark < s.nr 50 then skip else handler)
    by_cases after : mark < s.nr 50
    · rw [if_neg (by omega),if_pos ⟨active,after⟩]
    · rw [if_pos (by omega),if_neg (by omega)]

set_option maxRecDepth 2048 in
private theorem frameTableChecked_schedulerFramePrepassCode_length (base retire replay : ℕ) :
    (schedulerFramePrepassCode base retire replay).length = 113 := rfl

set_option maxRecDepth 2048 in
private theorem frameTableChecked_schedulerFrameReplayCode_length (base publish erase birth : ℕ) :
    (schedulerFrameReplayCode base publish erase birth).length = 138 := rfl

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private removalKeyCode from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private removalAccessTail from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private skipBirthInput from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private skipBirthTail from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private rememberRemaining from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private markRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayRemoval from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private replayIfSurvives from Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

theorem solution :
  (∀ (bits base : ℕ),
    Function.Injective (frameRemovalAddress bits base)) ∧
  (∀ (s : ArithmeticState) (key index : ℕ),
    frameRemovalAddress (s.nr 2) (s.nr 56) key ≠ pieceDirectoryAddress s index) ∧
  (∀ (s : ArithmeticState) (key nodeSlot row field i ctx cell : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2),
    let a := frameRemovalAddress (s.nr 2) (s.nr 56) key
    a ≠ pieceDirectoryAddress s i ∧
    a ≠ ledgerRowAddress (s.nr 2) (s.nr 56) nodeSlot row field ∧
    a ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ ledgerLogAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ contextAddress (s.nr 2) ctx (s.nr 56+cell)) ∧
  (∀ (s : ArithmeticState) (key value index : ℕ),
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value (pieceContextAddress s index) =
      s.nm (pieceContextAddress s index)) ∧
  (∀ (s : ArithmeticState) (key value : ℕ) (marks : ℕ → ℕ)
    (same : ∀ index, s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) index) = marks index)
    (index : ℕ),
    Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value
        (frameRemovalAddress (s.nr 2) (s.nr 56) index) = Function.update marks key value index) ∧
  (∀ (s : ArithmeticState) (key value ctx : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2),
    contextBankView (Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
      (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx) ∧
  (∀ {s t : ArithmeticState} (key value pc : ℕ)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (active : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2),
    readOutput (activeChildState t pc) = readOutput (activeChildState s pc)) ∧
  (∀ (s : ArithmeticState) (store : Bool)
    (pc : s.pc = 0) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2),
    let t := (arithmeticStep (frameRemovalAccessCode store))^[4*s.nr 2+18] s
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    t.pc = 21 ∧ t.halted = false ∧ t.nr 4 = address ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm address (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm address)) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep skipBirthPayloadCode)^[4*s.nr 2+12] s
    t.pc = 15 ∧ t.halted = false ∧ t.nr 28 = s.nr 28+(s.nr 10+s.nr 11)*(3*(2*2^s.nr 2)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.nr j = s.nr j) ∧
  (∀ (base : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false),
    let code := List.replicate base .halt ++ rememberRemaining
    (arithmeticStep code)^[2] s =
      {s with pc := base+2, nr := Function.update (Function.update s.nr 8 0) 50 (s.nr 60)}) ∧
  (∀ (s : ArithmeticState) (base again retire : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2),
    let code := List.replicate base .halt ++ markRemoval base again retire
    let t := (arithmeticStep code)^[8*s.nr 2+36] s
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    t.pc = (if s.nm (pieceContextAddress s (s.nr 27)) = 0 then again else retire) ∧
    t.halted = false ∧ t.nr 27 = s.nr 27 ∧
    t.nm = Function.update s.nm address (s.nr 50) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧
    (∀ j, 8 < j → j ≠ 26 → j ≠ 49 → j ≠ 27 → t.nr j = s.nr j)) ∧
  (∀ (base replay childPC : ℕ) (s : ArithmeticState)
    (pc : s.pc = base) (live : s.halted = false),
    let code := List.replicate base .halt ++ contextFrameStartCode.map (relocateBranch base) ++ [.jump replay]
    let t := (arithmeticStep code)^[8*s.nr 2+21] s
    t.pc = replay ∧ t.halted = false ∧ t.nr 60 = (readOutput (activeChildState s childPC)).length ∧
    t.nr 28 = physicalChildCell s 1 ∧ t.nr 12 = 2*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 16 ≤ j) → j ≠ 28 → j ≠ 60 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (base again : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2)
    (bound : s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)) ≤ s.nr 50),
    let address := frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27)
    let last := s.nm address = s.nr 50
    let ticks := if last then 8*s.nr 2+40 else 4*s.nr 2+20
    let t := (arithmeticStep (List.replicate base .halt ++ replayRemoval base again))^[ticks] s
    t.pc = again ∧ t.halted = false ∧
      t.nm = (if last then Function.update s.nm address 0 else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (base skip handler : ℕ)
    (pc : s.pc = base) (live : s.halted = false) (stride : s.nr 12 = 2*2^s.nr 2),
    let mark := s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) (s.nr 27))
    let ticks := 4*s.nr 2+18+(if mark = 0 then 2 else 3)
    let code := List.replicate base .halt ++ replayIfSurvives base skip handler
    let t := (arithmeticStep code)^[ticks] s
    t.pc = (if 0 < mark ∧ mark < s.nr 50 then skip else handler) ∧ t.halted = false ∧
    t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    ∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.nr j = s.nr j) ∧
  (∀ (base retire replay : ℕ),
    (schedulerFramePrepassCode base retire replay).length = 113) ∧
  (∀ (base publish erase birth : ℕ),
    (schedulerFrameReplayCode base publish erase birth).length = 138) :=
  ⟨@frameTableChecked_frameRemovalAddress_injective, @frameTableChecked_frameRemovalAddress_ne_directory, @frameTableChecked_frameRemovalAddress_separate, @frameTableChecked_frameRemoval_store_directory, @frameTableChecked_frameRemoval_store_marks, @frameTableChecked_frameRemoval_store_context, @frameTableChecked_frameRemoval_store_output, @frameTableChecked_frameRemovalAccess_correct, @frameTableChecked_skipBirthPayload_correct, @frameTableChecked_rememberRemaining_correct, @frameTableChecked_markRemoval_correct, @frameTableChecked_schedulerReopenFrame_correct, @frameTableChecked_replayRemoval_correct, @frameTableChecked_replayIfSurvives_correct, @frameTableChecked_schedulerFramePrepassCode_length, @frameTableChecked_schedulerFrameReplayCode_length⟩

#print axioms solution
