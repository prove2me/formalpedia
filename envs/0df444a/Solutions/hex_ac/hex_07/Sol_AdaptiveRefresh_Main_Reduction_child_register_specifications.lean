-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.child_register_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T21:09:58.519049+00:00
-- url     : https://prove2.me/submissions/7210b8af-ad7b-43dc-b4af-97bcd0d1b78a

import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

open private registerLoadPrelude registerLoadTail registerStorePrelude naturalDestination
  realDestination slotAddressOfRegister writeSavedRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

namespace AdaptiveRefresh.Main.Reduction

theorem memory_contextMemoryCode_correct : (∀ (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm)) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.1

theorem blocks_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

theorem savedRegisterCell_ne_data (reg address : ℕ) :
    savedRegisterCell reg ≠ childDataCell address := by
  unfold savedRegisterCell childDataCell
  omega

theorem childDataAddressCode_correct (s : ArithmeticState) (reg : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    let t := (arithmeticStep (childDataAddressCode reg))^[4] s
    t.pc = 4 ∧ t.halted = false ∧
      t.nr 0 = s.nr 56 + childDataCell (s.nr (childReg reg)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      ∀ i, i ≠ 0 → i ≠ 5 → t.nr i = s.nr i := by
  have hc5 : childReg reg ≠ 5 := by unfold childReg; omega
  simp [childDataAddressCode, arithmeticStep, Function.iterate_succ_apply',
    hpc, hh, hc5, childDataCell, Function.update_apply]
  constructor
  · omega
  · intro i hi h5
    simp [hi, h5]

theorem registerLoadCode_correct (realBank : Bool) (reg : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false) :
    let t := (arithmeticStep (registerLoadCode realBank reg))^[4 * s.nr 2 + 11] s
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
    t.pc = 14 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (if realBank then t.rr (childReg reg) = s.rm addr else t.nr (childReg reg) = s.nm addr) := by
  let p := registerLoadCode realBank reg
  let f := arithmeticStep p
  let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
  let localStart : ArithmeticState :=
    {s with pc := 0, nr := Function.update s.nr 0 (s.nr 56 + savedRegisterCell reg)}
  have hPrelude : f^[2] s = shiftPC 2 localStart := by
    have h0 : p[0]? = some (.natConst 0 (savedRegisterCell reg)) := rfl
    have h1 : p[1]? = some (.natAdd 0 0 56) := rfl
    simp [f, Function.iterate_succ_apply', arithmeticStep, h0, h1, hp, hh,
      shiftPC, localStart, Nat.add_comm]
  let cost := 4 * s.nr 2 + 7
  let localEnd := (arithmeticStep (contextMemoryCode realBank false))^[cost] localStart
  have hCore : localEnd.pc = 10 ∧ localEnd.halted = false ∧
      localEnd.nr 7 = (if !realBank then s.nm addr else s.nr 7) ∧
      localEnd.rr 7 = (if realBank then s.rm addr else s.rr 7) ∧
      localEnd.nm = s.nm ∧ localEnd.rm = s.rm := by
    simpa [localEnd, cost, localStart, addr] using
      memory_contextMemoryCode_correct realBank false localStart rfl (show localStart.halted = false from hh)
  obtain ⟨hpCore, hhCore, hnReg, hrReg, hn, hr⟩ := hCore
  have hCoreRun : f^[cost] (shiftPC 2 localStart) = shiftPC 2 localEnd := by
    have h := blocks_relocateBranch_liveRun (registerLoadPrelude reg) (contextMemoryCode realBank false)
      (registerLoadTail realBank reg) localStart cost hhCore
    simpa only [registerLoadPrelude, List.length_cons, List.length_nil, Nat.reduceAdd, f, p,
      registerLoadCode] using h
  have hTail (v : ArithmeticState) (hv : v.pc = 12) (hLv : v.halted = false) :
      let t := f^[2] v
      t.pc = 14 ∧ t.halted = false ∧ t.nm = v.nm ∧ t.rm = v.rm ∧
        (if realBank then t.rr (childReg reg) = v.rr 7 else t.nr (childReg reg) = v.nr 7) := by
    have h12 : p[12]? = some (if realBank then .realConst 5 0 else .natConst 5 0) := by
      cases realBank <;> rfl
    have h13 : p[13]? = some (if realBank then .realAdd (childReg reg) 7 5
        else .natAdd (childReg reg) 7 5) := by
      cases realBank <;> rfl
    cases realBank <;> simp [f, Function.iterate_succ_apply', arithmeticStep, hv, hLv, h12, h13]
  have hWhole : f^[4 * s.nr 2 + 11] s = f^[2] (shiftPC 2 localEnd) := by
    have hTime : 4 * s.nr 2 + 11 = 2 + (cost + 2) := by dsimp [cost]; omega
    rw [hTime, Function.iterate_add_apply, Function.iterate_add_apply, hPrelude, hCoreRun]
  have hReady : (shiftPC 2 localEnd).pc = 12 := by simp [shiftPC, hpCore]
  obtain ⟨hp', hh', hNat, hReal, hReg⟩ :=
    hTail (shiftPC 2 localEnd) hReady (show (shiftPC 2 localEnd).halted = false from hhCore)
  dsimp only
  rw [show (arithmeticStep (registerLoadCode realBank reg))^[4 * s.nr 2 + 11] s =
    f^[2] (shiftPC 2 localEnd) from hWhole]
  refine ⟨hp', hh', hNat.trans hn, hReal.trans hr, ?_⟩
  cases realBank <;> simp [shiftPC] at hReg hnReg hrReg ⊢
  · exact hReg.trans hnReg
  · exact hReg.trans hrReg

theorem registerStoreCode_correct (realBank : Bool) (reg : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false) :
    let t := (arithmeticStep (registerStoreCode realBank reg))^[4 * s.nr 2 + 11] s
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
    t.pc = 14 ∧ t.halted = false ∧
      t.nm = (if realBank then s.nm else Function.update s.nm addr (s.nr (childReg reg))) ∧
      t.rm = (if realBank then Function.update s.rm addr (s.rr (childReg reg)) else s.rm) := by
  let leading := registerStorePrelude realBank reg
  let p := registerStoreCode realBank reg
  let f := arithmeticStep p
  let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
  let ready := f^[4] s
  have hStart : ready.pc = 4 ∧ ready.halted = false ∧
      ready.nr 0 = s.nr 56 + savedRegisterCell reg ∧ ready.nr 1 = s.nr 1 ∧
      ready.nr 2 = s.nr 2 ∧ ready.nm = s.nm ∧ ready.rm = s.rm ∧
      (if realBank then ready.rr 7 = s.rr (childReg reg) else ready.nr 7 = s.nr (childReg reg)) := by
    have h0 : p[0]? = some (.natConst 0 (savedRegisterCell reg)) := rfl
    have h1 : p[1]? = some (.natAdd 0 0 56) := rfl
    have h2 : p[2]? = some (if realBank then .realConst 5 0 else .natConst 5 0) := by
      cases realBank <;> rfl
    have h3 : p[3]? = some (if realBank then .realAdd 7 (childReg reg) 5
        else .natAdd 7 (childReg reg) 5) := by
      cases realBank <;> rfl
    have hChild0 : childReg reg ≠ 0 := by unfold childReg; omega
    have hChild5 : childReg reg ≠ 5 := by unfold childReg; omega
    cases realBank <;>
      simp [ready, f, Function.iterate_succ_apply', arithmeticStep, hp, hh, h0, h1, h2, h3,
        hChild0, hChild5, Nat.add_comm]
  obtain ⟨hpReady, hhReady, haReady, hCtx, hBits, hnReady, hrReady, hValue⟩ := hStart
  let localStart : ArithmeticState := {ready with pc := 0}
  have hReloc : shiftPC leading.length localStart = ready := by
    have hl : leading.length = 4 := by cases realBank <;> rfl
    rw [hl]
    change {ready with pc := 4} = ready
    rw [← hpReady]
  let cost := 4 * s.nr 2 + 7
  let localEnd := (arithmeticStep (contextMemoryCode realBank true))^[cost] localStart
  have hLocal := memory_contextMemoryCode_correct realBank true localStart rfl hhReady
  change ready.nr 0 = _ at haReady
  change ready.nr 1 = _ at hCtx
  change ready.nr 2 = _ at hBits
  have hnValue (hBank : realBank = false) : ready.nr 7 = s.nr (childReg reg) := by
    subst realBank
    exact hValue
  have hrValue (hBank : realBank = true) : ready.rr 7 = s.rr (childReg reg) := by
    subst realBank
    exact hValue
  have hCore : localEnd.pc = 10 ∧ localEnd.halted = false ∧
      localEnd.nm = (if realBank then s.nm else Function.update s.nm addr (s.nr (childReg reg))) ∧
      localEnd.rm = (if realBank then Function.update s.rm addr (s.rr (childReg reg)) else s.rm) := by
    cases realBank <;>
      simpa [localStart, localEnd, cost, haReady, hCtx, hBits, hnReady, hrReady, addr, hnValue, hrValue] using
        (show _ ∧ _ ∧ _ ∧ _ from ⟨hLocal.1, hLocal.2.1, hLocal.2.2.2.2.1, hLocal.2.2.2.2.2⟩)
  obtain ⟨hpCore, hhCore, hn, hr⟩ := hCore
  have hCoreRun := blocks_relocateBranch_liveRun leading (contextMemoryCode realBank true)
    [] localStart cost hhCore
  have hLead : leading.length = 4 := by cases realBank <;> rfl
  rw [hReloc, hLead, List.append_nil] at hCoreRun
  have hRun : f^[cost] ready = shiftPC 4 localEnd := hCoreRun
  have hTime : 4 * s.nr 2 + 11 = cost + 4 := by dsimp [cost]
  change let t := f^[4 * s.nr 2 + 11] s;
    t.pc = 14 ∧ t.halted = false ∧
      t.nm = (if realBank then s.nm else Function.update s.nm addr (s.nr (childReg reg))) ∧
      t.rm = (if realBank then Function.update s.rm addr (s.rr (childReg reg)) else s.rm)
  dsimp only
  rw [hTime, Function.iterate_add_apply, hRun]
  exact ⟨by simp [shiftPC, hpCore], hhCore, hn, hr⟩

private theorem arithmeticRun_preserves_register {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r) :
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r := by
  have hStep (q : ArithmeticState) :
      (arithmeticStep p q).nr r = q.nr r ∧ (arithmeticStep p q).rr r = q.rr r := by
    by_cases hh : q.halted = true
    · simp [arithmeticStep, hh]
    · cases hp : p[q.pc]? with
      | none => simp [arithmeticStep, hh, hp]
      | some ins =>
        have hm := List.mem_of_getElem? hp
        have hn := hN ins hm
        have hr := hR ins hm
        cases ins <;> simp [naturalDestination, realDestination] at hn hr <;>
          simp [arithmeticStep, hh, hp, Function.update_apply, Ne.symm]
        all_goals aesop
  induction ticks with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(hStep _).1.trans ih.1, (hStep _).2.trans ih.2⟩

theorem registerStoreCode_preserves_register {realBank : Bool} {reg r : ℕ}
    (s : ArithmeticState) (ticks : ℕ) (hr : r = 1 ∨ r = 2 ∨ 8 ≤ r) :
    let t := (arithmeticStep (registerStoreCode realBank reg))^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r := by
  have hDest (ins : ArithmeticInstruction) (hI : ins ∈ registerStoreCode realBank reg) :
      naturalDestination ins ≠ some r ∧ realDestination ins ≠ some r := by
    cases realBank <;>
      simp [registerStoreCode, registerStorePrelude, contextMemoryCode, contextAddressCode,
        contextAccess, relocateBranch] at hI
    all_goals
      rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [naturalDestination, realDestination] <;> omega
  exact arithmeticRun_preserves_register ticks (fun ins hi => (hDest ins hi).1)
    (fun ins hi => (hDest ins hi).2)

private theorem writeSavedRegister_agrees {s t : ArithmeticState}
    (h : ∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r → t.nr r = s.nr r ∧ t.rr r = s.rr r) :
    writeSavedRegister t = writeSavedRegister s := by
  funext banks entry
  rcases entry with ⟨realBank, reg⟩
  have hReg := h (childReg reg) (Or.inr (Or.inr (by unfold childReg; omega)))
  simp [writeSavedRegister, slotAddressOfRegister, (h 1 (Or.inl rfl)).1,
    (h 2 (Or.inr (Or.inl rfl))).1, (h 56 (Or.inr (Or.inr (by decide)))).1, hReg.1, hReg.2]

theorem saveChildRegistersCode_correct (leading trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false) :
    let p := leading ++ saveChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * s.nr 2 + 11)] s
    let banks := regs.foldl (writeSavedRegister s) (s.nm, s.rm)
    t.pc = leading.length + 14 * regs.length ∧ t.halted = false ∧
      t.nm = banks.1 ∧ t.rm = banks.2 ∧
      ∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r → t.nr r = s.nr r ∧ t.rr r = s.rr r := by
  induction regs generalizing leading s with
  | nil => simp [hp, hh]
  | cons head rest ih =>
    rcases head with ⟨realBank, reg⟩
    let block := registerStoreCode realBank reg
    let next := leading ++ block.map (relocateBranch leading.length)
    let suffix := saveChildRegistersCode (leading.length + 14) rest ++ trailing
    let p := leading ++ block.map (relocateBranch leading.length) ++ suffix
    let localStart : ArithmeticState := {s with pc := 0}
    let cost := 4 * s.nr 2 + 11
    let localEnd := (arithmeticStep block)^[cost] localStart
    let u := shiftPC leading.length localEnd
    have hBlockLen : block.length = 14 := by cases realBank <;> rfl
    have hNext : next.length = leading.length + 14 := by simp [next, hBlockLen]
    have hStart : shiftPC leading.length localStart = s := by
      change {s with pc := leading.length} = s
      rw [← hp]
    have hBody := registerStoreCode_correct realBank reg localStart rfl hh
    have hLoc :
        localEnd.pc = 14 ∧ localEnd.halted = false ∧
        localEnd.nm = (writeSavedRegister s (s.nm, s.rm) (realBank, reg)).1 ∧
        localEnd.rm = (writeSavedRegister s (s.nm, s.rm) (realBank, reg)).2 := by
      cases realBank <;> simpa [localStart, localEnd, block, cost, writeSavedRegister,
        slotAddressOfRegister] using hBody
    obtain ⟨hpc, hl, hm, hr⟩ := hLoc
    have hRun := blocks_relocateBranch_liveRun leading block suffix localStart cost hl
    rw [hStart] at hRun
    have hSame (r : ℕ) (hhR : r = 1 ∨ r = 2 ∨ 8 ≤ r) : u.nr r = s.nr r ∧ u.rr r = s.rr r :=
      registerStoreCode_preserves_register localStart cost hhR
    have hTail := ih next u (by simp [u, shiftPC, hpc, hNext]) hl
    dsimp only at hTail
    have hP : next ++ saveChildRegistersCode next.length rest ++ trailing = p := by
      rw [hNext]
      simp [next, p, suffix, List.append_assoc]
    have hBanks : (u.nm, u.rm) = writeSavedRegister s (s.nm, s.rm) (realBank, reg) :=
      Prod.ext hm hr
    have hStepCount : 4 * u.nr 2 + 11 = cost := by rw [(hSame 2 (Or.inr (Or.inl rfl))).1]
    rw [hP, hStepCount, hBanks, writeSavedRegister_agrees hSame] at hTail
    obtain ⟨hpcT, hhT, hnT, hrT, hKeep⟩ := hTail
    have hTime : ((realBank, reg) :: rest).length * cost = rest.length * cost + cost := by
      simp [Nat.add_mul]
    have hProgram : leading ++ saveChildRegistersCode leading.length ((realBank, reg) :: rest) ++
        trailing = p := by
      simp [p, block, suffix, saveChildRegistersCode, List.append_assoc]
    dsimp only
    rw [hProgram]
    change let t := (arithmeticStep p)^[((realBank, reg) :: rest).length * cost] s;
      let banks := rest.foldl (writeSavedRegister s)
        (writeSavedRegister s (s.nm, s.rm) (realBank, reg))
      t.pc = leading.length + 14 * ((realBank, reg) :: rest).length ∧ t.halted = false ∧
        t.nm = banks.1 ∧ t.rm = banks.2 ∧
        ∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r → t.nr r = s.nr r ∧ t.rr r = s.rr r
    dsimp only
    rw [hTime, Function.iterate_add_apply, hRun]
    refine ⟨?_, hhT, hnT, hrT, fun r hr' => ?_⟩
    · rw [hpcT, hNext, List.length_cons]
      omega
    · exact ⟨(hKeep r hr').1.trans (hSame r hr').1, (hKeep r hr').2.trans (hSame r hr').2⟩

theorem registerLoadCode_preserves_register {realBank : Bool} {reg r : ℕ}
    (s : ArithmeticState) (ticks : ℕ) (hr : r = 1 ∨ r = 2 ∨ 8 ≤ r) :
    let t := (arithmeticStep (registerLoadCode realBank reg))^[ticks] s
    ((realBank = false → childReg reg ≠ r) → t.nr r = s.nr r) ∧
    ((realBank = true → childReg reg ≠ r) → t.rr r = s.rr r) := by
  have hDest (ins : ArithmeticInstruction) (hI : ins ∈ registerLoadCode realBank reg) :
      ((realBank = false → childReg reg ≠ r) → naturalDestination ins ≠ some r) ∧
      ((realBank = true → childReg reg ≠ r) → realDestination ins ≠ some r) := by
    cases realBank <;>
      simp [registerLoadCode, registerLoadPrelude, registerLoadTail, contextMemoryCode,
        contextAddressCode, contextAccess, relocateBranch] at hI
    all_goals
      rcases hI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [naturalDestination, realDestination] <;> omega
  let p := registerLoadCode realBank reg
  have hStep (q : ArithmeticState) :
      ((realBank = false → childReg reg ≠ r) → (arithmeticStep p q).nr r = q.nr r) ∧
      ((realBank = true → childReg reg ≠ r) → (arithmeticStep p q).rr r = q.rr r) := by
    by_cases hh : q.halted = true
    · simp [arithmeticStep, hh]
    · cases hp : p[q.pc]? with
      | none => simp [arithmeticStep, hh, hp]
      | some ins =>
        have h := hDest ins (List.mem_of_getElem? hp)
        cases ins <;> simp [naturalDestination, realDestination] at h <;>
          simp [arithmeticStep, hh, hp, Function.update_apply, Ne.symm]
        all_goals aesop
  induction ticks with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨fun h => ((hStep _).1 h).trans (ih.1 h), fun h => ((hStep _).2 h).trans (ih.2 h)⟩

theorem restoreChildRegistersCode_length (base : ℕ) (regs : List (Bool × ℕ)) :
    (restoreChildRegistersCode base regs).length = 14*regs.length := by
  induction regs generalizing base with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨real,reg⟩ := entry
    cases real <;> simp [restoreChildRegistersCode,registerLoadCode,registerLoadPrelude,registerLoadTail,
      contextMemoryCode,contextAddressCode,ih] <;> omega

theorem restoreChildRegistersCode_correct (leading trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false) :
    let p := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * s.nr 2 + 11)] s
    t.pc = leading.length + 14 * regs.length ∧ t.halted = false ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r →
        (∀ reg, (false, reg) ∈ regs → childReg reg ≠ r) → t.nr r = s.nr r) ∧
      (∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r →
        (∀ reg, (true, reg) ∈ regs → childReg reg ≠ r) → t.rr r = s.rr r) ∧
      (∀ reg, (false, reg) ∈ regs → t.nr (childReg reg) = s.nm (slotAddressOfRegister s reg)) ∧
      (∀ reg, (true, reg) ∈ regs → t.rr (childReg reg) = s.rm (slotAddressOfRegister s reg)) := by
  induction regs generalizing leading s with
  | nil => simp [hp, hh]
  | cons head rest ih =>
    rcases head with ⟨realBank, reg⟩
    let block := registerLoadCode realBank reg
    let next := leading ++ block.map (relocateBranch leading.length)
    let suffix := restoreChildRegistersCode (leading.length + 14) rest ++ trailing
    let p := leading ++ block.map (relocateBranch leading.length) ++ suffix
    let localStart : ArithmeticState := {s with pc := 0}
    let cost := 4 * s.nr 2 + 11
    let localEnd := (arithmeticStep block)^[cost] localStart
    let u := shiftPC leading.length localEnd
    have hBlockLen : block.length = 14 := by cases realBank <;> rfl
    have hNext : next.length = leading.length + 14 := by simp [next, hBlockLen]
    have hStart : shiftPC leading.length localStart = s := by
      change {s with pc := leading.length} = s
      rw [← hp]
    have hLoc := registerLoadCode_correct realBank reg localStart rfl hh
    obtain ⟨hpc, hl, hm, hr, hValue⟩ := hLoc
    change localEnd.pc = 14 at hpc
    change localEnd.halted = false at hl
    change u.nm = s.nm at hm
    change u.rm = s.rm at hr
    have hRun := blocks_relocateBranch_liveRun leading block suffix localStart cost hl
    rw [hStart] at hRun
    have hPreserve (r : ℕ) (hR : r = 1 ∨ r = 2 ∨ 8 ≤ r) :
        ((realBank = false → childReg reg ≠ r) → u.nr r = s.nr r) ∧
        ((realBank = true → childReg reg ≠ r) → u.rr r = s.rr r) :=
      registerLoadCode_preserves_register localStart cost hR
    have hSetup (r : ℕ) (hR : r < 64) (hKeep : r = 1 ∨ r = 2 ∨ 8 ≤ r) : u.nr r = s.nr r := by
      have hNe : childReg reg ≠ r := by unfold childReg; omega
      exact (hPreserve r hKeep).1 (fun _ => hNe)
    have hBits := hSetup 2 (by decide) (Or.inr (Or.inl rfl))
    have hAddress (r : ℕ) : slotAddressOfRegister u r = slotAddressOfRegister s r := by
      simp [slotAddressOfRegister, hBits,
        hSetup 1 (by decide) (Or.inl rfl), hSetup 56 (by decide) (Or.inr (Or.inr (by decide)))]
    have hTail := ih next u (by simp [u, shiftPC, hpc, hNext]) hl
    have hP : next ++ restoreChildRegistersCode next.length rest ++ trailing = p := by
      rw [hNext]
      simp [next, p, suffix, List.append_assoc]
    dsimp only at hTail
    rw [hP, hBits] at hTail
    obtain ⟨hpcT, hhT, hnT, hrT, hKeepN, hKeepR, hLoadN, hLoadR⟩ := hTail
    have hTime : ((realBank, reg) :: rest).length * cost = rest.length * cost + cost := by
      simp [Nat.add_mul]
    have hProgram : leading ++ restoreChildRegistersCode leading.length ((realBank, reg) :: rest) ++
        trailing = p := by
      simp [p, block, suffix, restoreChildRegistersCode, List.append_assoc]
    have hIndex (r : ℕ) : 8 ≤ childReg r := by unfold childReg; omega
    have hInject {a b : ℕ} (hab : a ≠ b) : childReg a ≠ childReg b := by unfold childReg; omega
    dsimp only
    rw [hProgram]
    change ((arithmeticStep p)^[((realBank, reg) :: rest).length * cost] s).pc = _ ∧ _
    rw [hTime, Function.iterate_add_apply, hRun]
    refine ⟨?_, hhT, hnT.trans hm, hrT.trans hr, ?_, ?_, ?_, ?_⟩
    · rw [hpcT, hNext, List.length_cons]
      omega
    · intro r hR hAbsent
      exact (hKeepN r hR (fun a ha => hAbsent a (List.mem_cons_of_mem _ ha))).trans
        ((hPreserve r hR).1 (fun hb => hAbsent reg (by simp [hb])))
    · intro r hR hAbsent
      exact (hKeepR r hR (fun a ha => hAbsent a (List.mem_cons_of_mem _ ha))).trans
        ((hPreserve r hR).2 (fun hb => hAbsent reg (by simp [hb])))
    · intro r hMem
      by_cases hRest : (false, r) ∈ rest
      · simpa only [hAddress, hm] using hLoadN r hRest
      · have hHead : (false, r) = (realBank, reg) := (List.mem_cons.mp hMem).resolve_right hRest
        injection hHead with hBank hReg
        subst realBank
        subst r
        have hAbsent (a : ℕ) (ha : (false, a) ∈ rest) : childReg a ≠ childReg reg :=
          hInject (fun he => hRest (he ▸ ha))
        exact (hKeepN _ (Or.inr (Or.inr (hIndex _))) hAbsent).trans hValue
    · intro r hMem
      by_cases hRest : (true, r) ∈ rest
      · simpa only [hAddress, hr] using hLoadR r hRest
      · have hHead : (true, r) = (realBank, reg) := (List.mem_cons.mp hMem).resolve_right hRest
        injection hHead with hBank hReg
        subst realBank
        subst r
        have hAbsent (a : ℕ) (ha : (true, a) ∈ rest) : childReg a ≠ childReg reg :=
          hInject (fun he => hRest (he ▸ ha))
        exact (hKeepR _ (Or.inr (Or.inr (hIndex _))) hAbsent).trans hValue

private theorem slotAddressOfRegister_injective (s : ArithmeticState) :
    Function.Injective (slotAddressOfRegister s) := by
  intro i j h
  have hMul := Nat.add_right_cancel h
  have hAddr := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ s.nr 2) hMul
  simp only [savedRegisterCell] at hAddr
  omega

private theorem savedRegisterLookup (s : ArithmeticState) (regs : List (Bool × ℕ))
    (banks : (ℕ → ℕ) × (ℕ → ℝ)) (r : ℕ) :
    let result := regs.foldl (writeSavedRegister s) banks
    let addr := slotAddressOfRegister s r
    result.1 addr = (if (false, r) ∈ regs then s.nr (childReg r) else banks.1 addr) ∧
    result.2 addr = (if (true, r) ∈ regs then s.rr (childReg r) else banks.2 addr) := by
  classical
  induction regs generalizing banks with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨realBank, reg⟩
    have addressEq : slotAddressOfRegister s r = slotAddressOfRegister s reg ↔ r = reg :=
      (slotAddressOfRegister_injective s).eq_iff
    dsimp only [List.foldl_cons]
    rw [(ih (writeSavedRegister s banks (realBank, reg))).1,
      (ih (writeSavedRegister s banks (realBank, reg))).2]
    cases realBank <;> by_cases hReg : r = reg <;>
      by_cases hNat : (false, r) ∈ es <;> by_cases hReal : (true, r) ∈ es <;>
      simp [writeSavedRegister, addressEq, hReg, hNat, hReal]

theorem restoreChildRegistersCode_after_save (leading between trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s u : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false)
    (hu : u.pc = (leading ++ saveChildRegistersCode leading.length regs ++ between).length)
    (huh : u.halted = false)
    (hAddress : ∀ r, slotAddressOfRegister u r = slotAddressOfRegister s r)
    (hNat : ∀ r, (false, r) ∈ regs → u.nm (slotAddressOfRegister s r) =
      ((arithmeticStep (leading ++ saveChildRegistersCode leading.length regs ++ between))^[
        regs.length * (4 * s.nr 2 + 11)] s).nm (slotAddressOfRegister s r))
    (hReal : ∀ r, (true, r) ∈ regs → u.rm (slotAddressOfRegister s r) =
      ((arithmeticStep (leading ++ saveChildRegistersCode leading.length regs ++ between))^[
        regs.length * (4 * s.nr 2 + 11)] s).rm (slotAddressOfRegister s r)) :
    let savePrefix := leading ++ saveChildRegistersCode leading.length regs ++ between
    let p := savePrefix ++ restoreChildRegistersCode savePrefix.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * u.nr 2 + 11)] u
    (∀ r, (false, r) ∈ regs → t.nr (childReg r) = s.nr (childReg r)) ∧
    (∀ r, (true, r) ∈ regs → t.rr (childReg r) = s.rr (childReg r)) := by
  obtain ⟨_, _, hSavedN, hSavedR, _⟩ := saveChildRegistersCode_correct leading between regs s hp hh
  obtain ⟨_, _, _, _, _, _, hRestoredN, hRestoredR⟩ :=
    restoreChildRegistersCode_correct
      (leading ++ saveChildRegistersCode leading.length regs ++ between) trailing regs u hu huh
  dsimp only
  constructor
  · intro r h
    rw [hRestoredN r h, hAddress r, hNat r h, hSavedN]
    simpa only [if_pos h] using (savedRegisterLookup s regs (s.nm, s.rm) r).1
  · intro r h
    rw [hRestoredR r h, hAddress r, hReal r h, hSavedR]
    simpa only [if_pos h] using (savedRegisterLookup s regs (s.nm, s.rm) r).2

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (reg address : ℕ),
    savedRegisterCell reg ≠ childDataCell address) ∧
  (∀ (s : ArithmeticState) (reg : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (childDataAddressCode reg))^[4] s
    t.pc = 4 ∧ t.halted = false ∧
      t.nr 0 = s.nr 56 + childDataCell (s.nr (childReg reg)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      ∀ i, i ≠ 0 → i ≠ 5 → t.nr i = s.nr i) ∧
  (∀ (realBank : Bool) (reg : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (registerLoadCode realBank reg))^[4 * s.nr 2 + 11] s
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
    t.pc = 14 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (if realBank then t.rr (childReg reg) = s.rm addr else t.nr (childReg reg) = s.nm addr)) ∧
  (∀ (realBank : Bool) (reg : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (registerStoreCode realBank reg))^[4 * s.nr 2 + 11] s
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
    t.pc = 14 ∧ t.halted = false ∧
      t.nm = (if realBank then s.nm else Function.update s.nm addr (s.nr (childReg reg))) ∧
      t.rm = (if realBank then Function.update s.rm addr (s.rr (childReg reg)) else s.rm)) ∧
  (∀ {realBank : Bool} {reg r : ℕ}
    (s : ArithmeticState) (ticks : ℕ) (hr : r = 1 ∨ r = 2 ∨ 8 ≤ r),
    let t := (arithmeticStep (registerStoreCode realBank reg))^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r) ∧
  (∀ (leading trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false),
    let p := leading ++ saveChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * s.nr 2 + 11)] s
    let banks := regs.foldl (writeSavedRegister s) (s.nm, s.rm)
    t.pc = leading.length + 14 * regs.length ∧ t.halted = false ∧
      t.nm = banks.1 ∧ t.rm = banks.2 ∧
      ∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r → t.nr r = s.nr r ∧ t.rr r = s.rr r) ∧
  (∀ {realBank : Bool} {reg r : ℕ}
    (s : ArithmeticState) (ticks : ℕ) (hr : r = 1 ∨ r = 2 ∨ 8 ≤ r),
    let t := (arithmeticStep (registerLoadCode realBank reg))^[ticks] s
    ((realBank = false → childReg reg ≠ r) → t.nr r = s.nr r) ∧
    ((realBank = true → childReg reg ≠ r) → t.rr r = s.rr r)) ∧
  (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (restoreChildRegistersCode base regs).length = 14*regs.length) ∧
  (∀ (leading trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false),
    let p := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * s.nr 2 + 11)] s
    t.pc = leading.length + 14 * regs.length ∧ t.halted = false ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r →
        (∀ reg, (false, reg) ∈ regs → childReg reg ≠ r) → t.nr r = s.nr r) ∧
      (∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r →
        (∀ reg, (true, reg) ∈ regs → childReg reg ≠ r) → t.rr r = s.rr r) ∧
      (∀ reg, (false, reg) ∈ regs → t.nr (childReg reg) = s.nm (slotAddressOfRegister s reg)) ∧
      (∀ reg, (true, reg) ∈ regs → t.rr (childReg reg) = s.rm (slotAddressOfRegister s reg))) ∧
  (∀ (leading between trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s u : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false)
    (hu : u.pc = (leading ++ saveChildRegistersCode leading.length regs ++ between).length)
    (huh : u.halted = false)
    (hAddress : ∀ r, slotAddressOfRegister u r = slotAddressOfRegister s r)
    (hNat : ∀ r, (false, r) ∈ regs → u.nm (slotAddressOfRegister s r) =
      ((arithmeticStep (leading ++ saveChildRegistersCode leading.length regs ++ between))^[
        regs.length * (4 * s.nr 2 + 11)] s).nm (slotAddressOfRegister s r))
    (hReal : ∀ r, (true, r) ∈ regs → u.rm (slotAddressOfRegister s r) =
      ((arithmeticStep (leading ++ saveChildRegistersCode leading.length regs ++ between))^[
        regs.length * (4 * s.nr 2 + 11)] s).rm (slotAddressOfRegister s r)),
    let savePrefix := leading ++ saveChildRegistersCode leading.length regs ++ between
    let p := savePrefix ++ restoreChildRegistersCode savePrefix.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * u.nr 2 + 11)] u
    (∀ r, (false, r) ∈ regs → t.nr (childReg r) = s.nr (childReg r)) ∧
    (∀ r, (true, r) ∈ regs → t.rr (childReg r) = s.rr (childReg r))) :=
  ⟨@savedRegisterCell_ne_data,
    @childDataAddressCode_correct,
    @registerLoadCode_correct,
    @registerStoreCode_correct,
    @registerStoreCode_preserves_register,
    @saveChildRegistersCode_correct,
    @registerLoadCode_preserves_register,
    @restoreChildRegistersCode_length,
    @restoreChildRegistersCode_correct,
    @restoreChildRegistersCode_after_save⟩

#print axioms solution
