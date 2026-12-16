-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_child_context_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T07:28:22.360761+00:00
-- url     : https://prove2.me/submissions/f580f359-0a7e-4ac6-a45d-364d2e6a05d4

import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_ac.hex_07.Thm_AdaptiveRefresh_Main_Reduction_child_register_specifications
import Theorems.hex_06.hex_80.Thm_AdaptiveRefresh_Main_Reduction_child_memory_specifications
import Theorems.hex_d3.hex_12.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_metadata_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private destination seedRealRegisterPrefix from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination realDestination writeSavedRegister registerStorePrelude from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u2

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

private theorem switchImported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

private theorem switchImported_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

private theorem switchImported_contextMemoryCode_correct : (∀ (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm)) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.1

private theorem switchImported_contextBankView_store : (∀ {A : Type bundle_u2} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits),
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other) :=
  scheduler_memory_kernel_specifications.{0, bundle_u2, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.1

private theorem switchImported_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem switchImported_savedRegisterCell_ne_data : (∀ (reg address : ℕ),
    savedRegisterCell reg ≠ childDataCell address) :=
  child_register_specifications.1

private theorem switchImported_saveChildRegistersCode_correct : (∀ (leading trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false),
    let p := leading ++ saveChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * s.nr 2 + 11)] s
    let banks := regs.foldl (writeSavedRegister s) (s.nm, s.rm)
    t.pc = leading.length + 14 * regs.length ∧ t.halted = false ∧
      t.nm = banks.1 ∧ t.rm = banks.2 ∧
      ∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r → t.nr r = s.nr r ∧ t.rr r = s.rr r) :=
  child_register_specifications.2.2.2.2.2.1

private theorem switchImported_restoreChildRegistersCode_correct : (∀ (leading trailing : List ArithmeticInstruction)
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
      (∀ reg, (true, reg) ∈ regs → t.rr (childReg reg) = s.rm (slotAddressOfRegister s reg))) :=
  child_register_specifications.2.2.2.2.2.2.2.2.1

private theorem switchImported_ChildRunFrame_parked : (∀ {s t : ArithmeticState} (f : ChildRunFrame s t)
    (ctx : ℕ) (small : ctx < 2^s.nr 2) (other : ctx ≠ s.nr 1) (live : 0 < ctx),
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx) :=
  child_memory_specifications.2.2.2.2.2.1

private theorem switchImported_metadataCode_correct : (∀ (store : Bool) (s : ArithmeticState) (hp : s.pc = 0)
    (hl : s.halted = false),
    let t := (arithmeticStep (metadataCode store))^[24] s
    t.pc = 24 ∧ t.halted = false ∧ t.rr = s.rr ∧ t.rm = s.rm ∧
      (∀ j : Fin 9, let r := childMetadataRegisters[j.val]'(by exact j.isLt)
        if store then t.nm (metadataHead s+j.val) = s.nr r else t.nr r = s.nm (metadataHead s+j.val)) ∧
      (∀ i, i < metadataHead s ∨ metadataHead s+9 ≤ i → t.nm i = s.nm i) ∧
      (∀ r, r ≠ 8 → r ≠ 9 → (store = false → r ∉ childMetadataRegisters) → t.nr r = s.nr r) ∧
      (store = false → t.nm = s.nm)) :=
  scheduler_child_metadata_specifications.2.2.2.1

theorem RegistersSupported.mono {small large : List (Bool × ℕ)} {q : ArithmeticState}
    (h : RegistersSupported small q) (includes : ∀ r ∈ small, r ∈ large) :
    RegistersSupported large q :=
  ⟨fun i absent => h.natural i (fun present => absent (includes _ present)),
   fun i absent => h.real i (fun present => absent (includes _ present))⟩

/-- A piece receives a coefficient through real register 2000. Its
scratch zero can be parked with it even though neither program writes it. -/

theorem switchRegisters_strength_mem (decomposer child : OnlineProgram) :
    (true,2000) ∈ switchRegistersWithStrength decomposer child := by
  simp [switchRegistersWithStrength]

theorem switchRegisters_le_withStrength (decomposer child : OnlineProgram) (r : Bool × ℕ)
    (mem : r ∈ switchRegisters decomposer child) : r ∈ switchRegistersWithStrength decomposer child := by
  simp [switchRegistersWithStrength,mem]

private theorem coreSupport {regs : List (Bool × ℕ)} (ops : List ArithmeticInstruction)
    (q : ArithmeticState) (op : ArithmeticInstruction) (live : q.halted = false)
    (fetch : ops[q.pc]? = some op) (h : RegistersSupported regs q)
    (tracked : ∀ r, writtenRegister op = some r → r ∈ regs) :
    RegistersSupported regs (arithmeticStep ops q) := by
  constructor
  all_goals
    intro i absent
    cases op <;> simp_all [arithmeticStep,writtenRegister,Function.update_apply,h.natural,h.real] <;>
      rintro rfl <;> contradiction

/-- A control register survives any instruction that does not write it.
The statement only needs the instruction fetched on the actual path. -/
theorem onlineStep_control_register
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (r : ℕ)
    («protected» : ∀ op, P[s.machine.pc]? = some op → destination op ≠ some (false,r)) :
    (onlineStep P n m b T ε G dec S ω s).machine.nr r = s.machine.nr r := by
  by_cases stopped : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,stopped]
  have running : s.done = false := by cases h : s.done <;> simp_all
  have live : s.machine.halted = false := by cases h : s.machine.halted <;> simp_all
  cases fetch : P[s.machine.pc]? with
  | none => simp [onlineStep,stopped,fetch]
  | some op =>
    have unused := «protected» op fetch
    cases op with
    | core arith =>
      rw [switchImported_onlineStep_core_fetch P n m b T ε G dec S ω s arith running live fetch]
      have core : (onlineCoreCode P)[s.machine.pc]? = some arith := by simp [onlineCoreCode,fetch]
      cases arith <;> simp_all [arithmeticStep,destination,writtenRegister,Function.update_apply] <;>
        first | (intro equal; exact («protected» equal.symm).elim) | (split <;> rfl)
    | yield =>
      simp only [onlineStep,stopped,if_false,fetch]
      repeat' first | rfl | split
    | _ => simp_all [onlineStep,destination,Function.update_apply] <;>
        (intro equal; exact («protected» equal.symm).elim)

theorem onlineRun_control_register
    (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (r ticks : ℕ)
    («protected» : ∀ i < ticks, let q := (onlineStep P n m b T ε G dec S ω)^[i] s
      ∀ op, P[q.machine.pc]? = some op → destination op ≠ some (false,r)) :
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.nr r = s.machine.nr r := by
  induction ticks with
  | zero => rfl
  | succ ticks ih =>
    rw [Function.iterate_succ_apply']
    exact (onlineStep_control_register P n m b T ε G dec S ω _ r («protected» ticks (by omega))).trans
      (ih fun i hi => «protected» i (by omega))

theorem onlineRun_registers_supported (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (initial : InteractionState) (supported : RegistersSupported regs initial.machine) (k : ℕ) :
    RegistersSupported regs ((onlineStep P n m b T ε G dec S ω)^[k] initial).machine := by
  induction k with
  | zero => exact supported
  | succ k ih =>
    let s := (onlineStep P n m b T ε G dec S ω)^[k] initial
    change RegistersSupported regs (s.machine) at ih
    change RegistersSupported regs ((onlineStep P n m b T ε G dec S ω)^[k+1] initial).machine
    rw [Function.iterate_succ_apply']
    change RegistersSupported regs (onlineStep P n m b T ε G dec S ω s).machine
    by_cases stop : s.done = true ∨ s.machine.halted = true
    · simpa [onlineStep,stop] using ih
    have live : s.machine.halted = false := by cases h : s.machine.halted <;> simp_all
    cases fetch : P[s.machine.pc]? with
    | none =>
      simp only [onlineStep,stop,if_false,fetch]
      exact ⟨ih.natural,ih.real⟩
    | some op =>
      have dest := tracked op (List.mem_of_getElem? fetch)
      cases op with
      | core ins =>
        have core := coreSupport (onlineCoreCode P) s.machine ins live (by simp [onlineCoreCode,fetch]) ih dest
        rw [switchImported_onlineStep_core_fetch P n m b T ε G dec S ω s ins
          (by cases h : s.done <;> simp_all) live fetch]
        exact core
      | yield =>
        simp only [onlineStep,stop,if_false,fetch]
        split <;> (try split) <;> exact ⟨ih.natural,ih.real⟩
      | _ =>
        constructor
        all_goals
          intro i absent
          simp_all [onlineStep,destination,Function.update_apply,ih.natural,ih.real] <;>
            rintro rfl <;> contradiction

theorem interaction_registers_supported (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ) :
    RegistersSupported regs (interaction P n m b T ε G dec S ω k).machine :=
  onlineRun_registers_supported P regs tracked n m b T ε G dec S ω _ ⟨fun _ _ => rfl,fun _ _ => rfl⟩ k

theorem switchRegisters_support (decomposer child P : OnlineProgram)
    (which : P = decomposer ∨ P = child)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ) :
    RegistersSupported (switchRegisters decomposer child) (interaction P n m b T ε G dec S ω k).machine := by
  apply interaction_registers_supported
  intro op h r eq
  simp only [switchRegisters,List.mem_eraseDups,List.mem_filterMap]
  refine ⟨op,?_,eq⟩
  rcases which with rfl | rfl <;> simp [h]


/-- The coordinator can read a parked output without restoring the
registers of the program that produced it. -/
theorem StoredChild.readOutput {regs : List (Bool × ℕ)} {s q : ArithmeticState}
    (parked : StoredChild regs s q) :
    readOutput (activeChildState s q.pc) = readOutput q := by
  exact congrArg₂ (fun nm rm => AdaptiveRefresh.Main.readOutput ({nm := nm,rm := rm} : ArithmeticState))
    parked.natMem parked.realMem

/-- A slot that has never run can use the same restore path as a suspended
child. Its virtual memory and saved registers start at zero. -/
theorem StoredChild.fresh (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (nat : contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0)
    (real : contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0) :
    StoredChild regs s ({} : ArithmeticState) := by
  refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,?_,?_,?_,?_,rfl⟩
  · intro r _
    exact congrFun nat (savedRegisterCell r)
  · intro r _
    exact congrFun real (savedRegisterCell r)
  · funext i
    exact congrFun nat (childDataCell i)
  · funext i
    exact congrFun real (childDataCell i)

/-- A freshly allocated context receives its run-time sampling coefficient
in an ordinary saved register cell. Child data and every other slot remain
untouched. -/
theorem StoredChild.supplyReal {regs : List (Bool × ℕ)} {s q : ArithmeticState}
    (old : StoredChild regs s q) (r : ℕ) (x : ℝ)
    (used : (true,r) ∈ regs) (fits : s.nr 1 < 2^s.nr 2) :
    StoredChild regs {s with rm := Function.update s.rm (slotAddressOfRegister s r) x}
      {q with rr := Function.update q.rr r x} := by
  let t : ArithmeticState := {s with rm := Function.update s.rm (slotAddressOfRegister s r) x}
  have banks := switchImported_contextBankView_store s.rm x (offset := s.nr 56)
    (address := savedRegisterCell r) fits fits
  have bank : contextBankView t.rm (s.nr 56) (s.nr 2) (s.nr 1) =
      Function.update (contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1)) (savedRegisterCell r) x := by
    simpa [t,slotAddressOfRegister] using banks
  refine ⟨⟨old.supported.natural,?_⟩,old.natReg,?_,old.natMem,?_,old.live⟩
  · intro j absent
    have ne : j ≠ r := by intro eq; subst j; exact absent used
    change Function.update q.rr r x j = 0
    rw [Function.update_of_ne ne]
    exact old.supported.real j absent
  · intro j saved
    change contextBankView t.rm (s.nr 56) (s.nr 2) (s.nr 1) (savedRegisterCell j) = _
    rw [bank]
    by_cases eq : j = r
    · subst j
      simp
    · have ne : savedRegisterCell j ≠ savedRegisterCell r := by
        unfold savedRegisterCell
        omega
      simpa only [Function.update_of_ne ne,Function.update_of_ne eq,slotAddressOfRegister,contextBankView]
        using old.realReg j saved
  · change (activeChildState t q.pc).rm = q.rm
    funext i
    change contextBankView t.rm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i) = _
    rw [bank,Function.update_of_ne (switchImported_savedRegisterCell_ne_data r i).symm]
    exact congrFun old.realMem i

theorem seedRealRegister_correct {regs : List (Bool × ℕ)} (r : ℕ) (s q : ArithmeticState)
    (hp : s.pc = 0) (hl : s.halted = false) (old : StoredChild regs s q)
    (used : (true,r) ∈ regs) (fits : s.nr 1 < 2^s.nr 2) :
    let code := seedRealRegisterCode r
    let t := (arithmeticStep code)^[4*s.nr 2+11] s
    t.pc = code.length ∧ t.halted = false ∧
      StoredChild regs t {q with rr := Function.update q.rr r (s.rr 62)} ∧ ChildRunFrame s t ∧
      (∀ j ≥ 64, t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
      t.nm = s.nm ∧ t.rm = Function.update s.rm (slotAddressOfRegister s r) (s.rr 62) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → t.nr j = s.nr j) := by
  let pre := seedRealRegisterPrefix r
  let f := arithmeticStep (seedRealRegisterCode r)
  let u : ArithmeticState := {s with
    pc := 0
    nr := Function.update (Function.update s.nr 8 (savedRegisterCell r)) 0 (s.nr 56+savedRegisterCell r)
    rr := Function.update (Function.update s.rr 5 0) 7 (s.rr 62)}
  have start : f^[4] s = shiftPC pre.length u := by
    simp [f,pre,u,seedRealRegisterCode,seedRealRegisterPrefix,shiftPC,arithmeticStep,
      Function.iterate_succ_apply',hp,hl]
  let ticks := 4*s.nr 2+7
  let v := (arithmeticStep (contextMemoryCode true true))^[ticks] u
  have h := switchImported_contextMemoryCode_correct true true u rfl hl
  simp only [show u.nr 2 = s.nr 2 from rfl] at h
  obtain ⟨pc,live,_,_,nat,real⟩ := h
  change v.pc = 10 at pc
  change v.halted = false at live
  change v.nm = s.nm at nat
  have stored : v.rm = Function.update s.rm (slotAddressOfRegister s r) (s.rr 62) := by
    simpa [u,v,ticks,slotAddressOfRegister] using real
  have run := switchImported_relocateBranch_liveRun pre (contextMemoryCode true true) [] u ticks live
  change f^[ticks] (shiftPC pre.length u) = shiftPC pre.length v at run
  have controls (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 8 < j) : v.nr j = s.nr j := by
    have unwritten (op : ArithmeticInstruction) (h : op ∈ contextMemoryCode true true) :
        naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
      simp [contextMemoryCode,contextAddressCode,contextAccess] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [naturalDestination,realDestination] <;> omega
    have eq := (arithmeticRun_preserves_register (p := contextMemoryCode true true) (s := u) (r := j)
      ticks (fun op h => (unwritten op h).1) (fun op h => (unwritten op h).2)).1
    exact eq.trans (by simp [u,Function.update_of_ne (by omega : j ≠ 0),Function.update_of_ne (by omega : j ≠ 8)])
  have cert := old.supplyReal r (s.rr 62) used fits
  dsimp only
  rw [show 4*s.nr 2+11 = ticks+4 by omega,Function.iterate_add_apply]
  change (f^[ticks] (f^[4] s)).pc = _ ∧ _
  rw [start,run]
  refine ⟨by simp [seedRealRegisterCode,pre,shiftPC,pc,contextMemoryCode,contextAddressCode],live,?_,?_,?_,
    nat,stored,controls⟩
  · refine ⟨cert.supported,?_,?_,?_,?_,cert.live⟩
    · intro j mem
      simpa [shiftPC,slotAddressOfRegister,controls,nat,stored] using cert.natReg j mem
    · intro j mem
      simpa [shiftPC,slotAddressOfRegister,controls,nat,stored] using cert.realReg j mem
    · simpa [shiftPC,activeChildState,contextBankView,controls,nat,stored] using cert.natMem
    · simpa [shiftPC,activeChildState,contextBankView,controls,nat,stored] using cert.realMem
  · refine ⟨fun j h => controls j (by omega),⟨0,by simp [shiftPC,controls 40 (by decide)]⟩,
      fun i _ _ => congrFun nat _,fun i _ => congrFun nat i,?_,?_⟩
    · intro i below
      have high : s.nr 56 ≤ slotAddressOfRegister s r := by
        unfold slotAddressOfRegister contextAddress
        have lower := Nat.le_mul_of_pos_right (s.nr 56+savedRegisterCell r) (show 0 < 2^s.nr 2 by positivity)
        omega
      change v.rm i = s.rm i
      rw [stored,Function.update_of_ne (by omega)]
    · intro ctx small other i _
      refine ⟨by simp only [shiftPC,nat],?_⟩
      change contextBankView v.rm (s.nr 56) (s.nr 2) ctx i = _
      rw [stored,slotAddressOfRegister,switchImported_contextBankView_store s.rm (s.rr 62) fits small,if_neg other]
  · intro j high
    have preserveReal : v.rr j = u.rr j := by
      apply (arithmeticRun_preserves_register (p := contextMemoryCode true true) (s := u) (r := j) ticks ?_ ?_).2
      all_goals
        intro op member
        simp [contextMemoryCode,contextAddressCode,contextAccess] at member
        rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [naturalDestination,realDestination] <;> omega
    exact ⟨controls j (by omega),preserveReal.trans (by simp [u,Function.update_of_ne (by omega : j ≠ 7),
      Function.update_of_ne (by omega : j ≠ 5)])⟩


theorem restore_stored_child (leading trailing : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = leading.length) (hl : s.halted = false)
    (old : RegistersSupported regs (activeChildState s 0)) (saved : StoredChild regs s q) :
    let P := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
    activeChildState t q.pc = q := by
  obtain ⟨_,live,nat,real,nframe,rframe,nreg,rreg⟩ := switchImported_restoreChildRegistersCode_correct leading trailing regs s hp hl
  let P := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
  let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
  have ctrl (j : ℕ) (low : j < 64) (safe : j = 1 ∨ j = 2 ∨ 8 ≤ j) : t.nr j = s.nr j :=
    nframe j safe (by intro r _; unfold childReg; omega)
  have nr : (fun i => t.nr (childReg i)) = q.nr := by
    funext i
    by_cases used : (false,i) ∈ regs
    · exact (nreg i used).trans (saved.natReg i used)
    · have other (r : ℕ) (hr : (false,r) ∈ regs) : childReg r ≠ childReg i := by
        unfold childReg; intro e; exact used ((Nat.add_left_cancel e) ▸ hr)
      exact (nframe _ (Or.inr (Or.inr (by unfold childReg; omega))) other).trans
        ((old.natural i used).trans (saved.supported.natural i used).symm)
  have rr : (fun i => t.rr (childReg i)) = q.rr := by
    funext i
    by_cases used : (true,i) ∈ regs
    · exact (rreg i used).trans (saved.realReg i used)
    · have other (r : ℕ) (hr : (true,r) ∈ regs) : childReg r ≠ childReg i := by
        unfold childReg; intro e; exact used ((Nat.add_left_cancel e) ▸ hr)
      exact (rframe _ (Or.inr (Or.inr (by unfold childReg; omega))) other).trans
        ((old.real i used).trans (saved.supported.real i used).symm)
  change activeChildState t q.pc = q
  change t.nm = _ at nat
  change t.rm = _ at real
  change t.halted = false at live
  simp only [activeChildState,virtualState,nr,rr,nat,real,ctrl 1 (by decide) (by simp),
    ctrl 2 (by decide) (by simp),ctrl 56 (by decide) (by omega),live,← saved.live]
  rw [show (fun i => contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)) = q.nm from saved.natMem,
    show (fun i => contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)) = q.rm from saved.realMem]


theorem StoredChild.same_banks {regs : List (Bool × ℕ)} {s t q : ArithmeticState}
    (stored : StoredChild regs s q)
    (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (nat : t.nm = s.nm) (real : t.rm = s.rm) : StoredChild regs t q := by
  refine ⟨stored.supported,?_,?_,?_,?_,stored.live⟩
  · intro i used
    simpa [slotAddressOfRegister,slot,bits,floor,nat] using stored.natReg i used
  · intro i used
    simpa [slotAddressOfRegister,slot,bits,floor,real] using stored.realReg i used
  · simpa [activeChildState,contextBankView,slot,bits,floor,nat] using stored.natMem
  · simpa [activeChildState,contextBankView,slot,bits,floor,real] using stored.realMem

theorem StoredChild.preserve_bank {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (base : t.nr 56 = s.nr 56) (bits : t.nr 2 = s.nr 2)
    (nat : contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (real : contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx) :
    StoredChild regs (atContext t ctx) q := by
  have cell {α : Type} {bm bn : ℕ → α} (v : ℕ)
      (eq : contextBankView bn (s.nr 56) (s.nr 2) ctx = contextBankView bm (s.nr 56) (s.nr 2) ctx) :
      contextBankView bn ((atContext t ctx).nr 56) ((atContext t ctx).nr 2) ((atContext t ctx).nr 1) v =
        contextBankView bm ((atContext s ctx).nr 56) ((atContext s ctx).nr 2) ((atContext s ctx).nr 1) v := by
    simpa [atContext,base,bits] using congrFun eq v
  refine ⟨saved.supported,fun r hr => (cell (savedRegisterCell r) nat).trans (saved.natReg r hr),
    fun r hr => (cell (savedRegisterCell r) real).trans (saved.realReg r hr),?_,?_,saved.live⟩
  · exact (funext (fun i => cell (childDataCell i) nat)).trans saved.natMem
  · exact (funext (fun i => cell (childDataCell i) real)).trans saved.realMem

theorem StoredChild.after_other_child {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (frame : ChildRunFrame s t)
    (small : ctx < 2^s.nr 2) (other : ctx ≠ s.nr 1) (live : 0 < ctx) :
    StoredChild regs (atContext t ctx) q := by
  obtain ⟨nat,real⟩ := switchImported_ChildRunFrame_parked frame ctx small other live
  exact saved.preserve_bank (frame.control 56 (by simp)) (frame.control 2 (by simp)) nat real



private theorem savedBanks_untouched (s : ArithmeticState) (regs : List (Bool × ℕ))
    (banks : (ℕ → ℕ) × (ℕ → ℝ)) (i : ℕ) (free : ∀ r, i ≠ slotAddressOfRegister s r) :
    let new := regs.foldl (writeSavedRegister s) banks
    new.1 i = banks.1 i ∧ new.2 i = banks.2 i := by
  induction regs generalizing banks with
  | nil => exact ⟨rfl,rfl⟩
  | cons head tail ih =>
    obtain ⟨bank,r⟩ := head
    dsimp only [List.foldl_cons]
    rw [(ih _).1,(ih _).2]
    cases bank <;> simp [writeSavedRegister,free]

theorem save_active_child (leading trailing : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s : ArithmeticState) (pc : ℕ) (hp : s.pc = leading.length) (hl : s.halted = false)
    (hc : s.nr 1 < 2^s.nr 2) (supported : RegistersSupported regs (activeChildState s pc)) :
    let P := leading ++ saveChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
    StoredChild regs t (activeChildState s pc) ∧ ChildRunFrame s t := by
  let P := leading ++ saveChildRegistersCode leading.length regs ++ trailing
  let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
  obtain ⟨_,_,hn,hr,ctrl⟩ := switchImported_saveChildRegistersCode_correct leading trailing regs s hp hl
  change t.nm = _ at hn
  change t.rm = _ at hr
  have reg (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ 8 ≤ j) : t.nr j = s.nr j := (ctrl j hj).1
  have bits := reg 2 (by simp)
  have base := reg 56 (by omega)
  have slot := reg 1 (by simp)
  have unchanged (i : ℕ) (free : ∀ r, i ≠ slotAddressOfRegister s r) :
      t.nm i = s.nm i ∧ t.rm i = s.rm i := by
    rw [hn,hr]; exact savedBanks_untouched s regs (s.nm,s.rm) i free
  have data (i : ℕ) := unchanged (contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell i))
    (fun r he => switchImported_savedRegisterCell_ne_data r i (Nat.add_left_cancel (switchImported_contextAddress_injective hc hc he).2).symm)
  have addr (r : ℕ) : slotAddressOfRegister t r = slotAddressOfRegister s r := by
    simp [slotAddressOfRegister,bits,base,slot]
  have low (i : ℕ) (hi : i < s.nr 56) := unchanged i (fun r he => by
    have pow : 1 ≤ 2^s.nr 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h := Nat.mul_le_mul_left (s.nr 56+savedRegisterCell r) pow
    simp only [Nat.mul_one] at h
    simp only [slotAddressOfRegister,contextAddress] at he
    omega)
  change StoredChild regs t (activeChildState s pc) ∧ ChildRunFrame s t
  refine ⟨⟨supported,?_,?_,?_,?_,hl⟩,⟨fun j hj => reg j (by omega),
    ⟨0,by simp [reg 40 (by omega)]⟩,?_,fun i hi => (low i hi).1,
    fun i hi => (low i hi).2,?_⟩⟩
  · intro r h
    rw [addr,hn]
    simpa [h,activeChildState,virtualState] using (savedRegisterLookup s regs (s.nm,s.rm) r).1
  · intro r h
    rw [addr,hr]
    simpa [h,activeChildState,virtualState] using (savedRegisterLookup s regs (s.nm,s.rm) r).2
  · funext i
    simpa [activeChildState,contextBankView,base,bits,slot] using (data i).1
  · funext i
    simpa [activeChildState,contextBankView,base,bits,slot] using (data i).2
  · intro i positive _
    change t.nm _ = _
    apply (unchanged _ ?_).1
    intro r eq
    have span : 0 < 2^s.nr 2 := by positivity
    exact (Nat.ne_of_gt positive) (switchImported_contextAddress_injective span hc eq).1.symm
  · intro ctx small other i _
    exact unchanged (contextAddress (s.nr 2) ctx (s.nr 56+i))
      (fun r h => other (switchImported_contextAddress_injective small hc h).1)


private theorem saveCodeLength (base : ℕ) (regs : List (Bool × ℕ)) :
    (saveChildRegistersCode base regs).length = 14*regs.length := by
  induction regs generalizing base with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨bank,reg⟩ := r
    cases bank <;> simp [saveChildRegistersCode,ih,registerStoreCode,registerStorePrelude,contextMemoryCode,
      contextAddressCode,Nat.mul_succ,Nat.add_comm] <;> omega

theorem schedulerParkCode_length (base : ℕ) (regs : List (Bool × ℕ)) :
    (schedulerParkCode base regs).length = 14*regs.length+24 := by
  simp only [schedulerParkCode,List.length_append,List.length_map,saveCodeLength] <;> rfl

/-- Suspend the active program and retain its next PC and both input
arrays in the same context. Metadata writes stay below child storage. -/
theorem schedulerPark_correct (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s : ArithmeticState) (childPC : ℕ) (hp : s.pc = pre.length) (hl : s.halted = false)
    (fits : s.nr 1 < 2^s.nr 2) (supported : RegistersSupported regs (activeChildState s childPC))
    (prefixRoom : metadataHead s+9 ≤ s.nr 56) :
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
      t.rr 62 = s.rr 62 := by
  let start := pre ++ saveChildRegistersCode pre.length regs
  let P := pre ++ schedulerParkCode pre.length regs ++ post
  let tail := (metadataCode true).map (relocateBranch (pre.length+14*regs.length)) ++ post
  let q := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
  have shape : P = pre ++ saveChildRegistersCode pre.length regs ++ tail := by
    simp [P,schedulerParkCode,tail,List.append_assoc]
  obtain ⟨pos,live,_,_,reg⟩ := switchImported_saveChildRegistersCode_correct pre tail regs s hp hl
  obtain ⟨saved,saveFrame⟩ := save_active_child pre tail regs s childPC hp hl fits supported
  rw [← shape] at pos live reg saved saveFrame
  change StoredChild regs q (activeChildState s childPC) at saved
  change ChildRunFrame s q at saveFrame
  change q.pc = pre.length+14*regs.length at pos
  change q.halted = false at live
  have len : start.length = pre.length+14*regs.length := by simp [start,saveCodeLength]
  let entered := {q with pc := 0}
  let t := (arithmeticStep (metadataCode true))^[24] entered
  obtain ⟨exit,liveT,registers,rm,snap,outside,regT,_⟩ := switchImported_metadataCode_correct true entered rfl live
  change t.rm = q.rm at rm
  change t.pc = 24 at exit
  have run := switchImported_relocateBranch_liveRun start (metadataCode true) post entered 24 liveT
  have link : start ++ (metadataCode true).map (relocateBranch start.length) ++ post = P := by
    simp [start,len,P,schedulerParkCode,List.append_assoc]
  have entry : shiftPC start.length entered = q := by simp [entered,shiftPC,len,← pos]
  rw [link,entry] at run
  have hReg (j : ℕ) (ok : j = 1 ∨ j = 2 ∨ 17 ≤ j) : t.nr j = s.nr j := by
    have qReg : q.nr j = s.nr j := (reg j (by omega)).1
    exact (regT j (by omega) (by omega) (by intro impossible; cases impossible)).trans qReg
  have head : metadataHead entered = metadataHead s :=
    show q.nr 57 + 9*q.nr 1 = s.nr 57 + 9*s.nr 1 by
      rw [(reg 57 (by omega)).1,(reg 1 (by simp)).1]
  have disjoint (j : ℕ) : s.nr 56 ≤ contextAddress (s.nr 2) (s.nr 1) (s.nr 56+j) := by
    have pow : 1 ≤ 2^s.nr 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have mul := Nat.mul_le_mul_left (s.nr 56+j) pow
    unfold contextAddress
    omega
  have sameN (j : ℕ) : t.nm (contextAddress (s.nr 2) (s.nr 1) (s.nr 56+j)) =
      q.nm (contextAddress (s.nr 2) (s.nr 1) (s.nr 56+j)) :=
    outside _ (Or.inr (by rw [head]; exact prefixRoom.trans (disjoint j)))
  have qReg (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 17 ≤ j) : q.nr j = s.nr j := (reg j (by omega)).1
  have final : StoredChild regs (shiftPC start.length t) (activeChildState s childPC) := by
    have h1 := hReg 1 (by simp)
    have h2 := hReg 2 (by simp)
    have h56 := hReg 56 (by omega)
    refine ⟨saved.supported,?_,?_,?_,?_,saved.live⟩
    · intro r hr
      simpa [slotAddressOfRegister,shiftPC,h1,h2,h56,qReg 1 (by simp),qReg 2 (by simp),qReg 56 (by omega),sameN]
        using saved.natReg r hr
    · intro r hr
      simpa [slotAddressOfRegister,shiftPC,h1,h2,h56,qReg 1 (by simp),qReg 2 (by simp),qReg 56 (by omega),rm]
        using saved.realReg r hr
    · funext i
      simpa [activeChildState,contextBankView,shiftPC,h1,h2,h56,qReg 1 (by simp),qReg 2 (by simp),qReg 56 (by omega),sameN]
        using congrFun saved.natMem i
    · funext i
      simpa [activeChildState,contextBankView,shiftPC,h1,h2,h56,qReg 1 (by simp),qReg 2 (by simp),qReg 56 (by omega),rm]
        using congrFun saved.realMem i
  dsimp only
  rw [show regs.length*(4*s.nr 2+11)+24 = 24+regs.length*(4*s.nr 2+11) by omega,
    Function.iterate_add_apply,run]
  refine ⟨?_,liveT,final,?_,hReg,?_,?_,?_,?_,?_⟩
  · change start.length+t.pc = _
    rw [len,exit]
  · intro j
    have h := snap j
    have above : 17 ≤ childMetadataRegisters[j.val]'j.isLt := by fin_cases j <;> decide
    simpa [shiftPC,head,entered,qReg _ (Or.inr (Or.inr above))] using h
  · intro i below allowed
    exact ⟨(outside i (by rwa [head])).trans (saveFrame.natCell i below),
      (congrFun rm i).trans (saveFrame.realCell i below)⟩
  · intro i active allowed
    have fitsZero : 0 < 2^s.nr 2 := by positivity
    obtain ⟨natBank,realBank⟩ := saveFrame.privateCell 0 fitsZero (by omega) i (Or.inr allowed)
    let address := contextAddress (s.nr 2) 0 (s.nr 56+i)
    have high : s.nr 56 ≤ address := by
      unfold address contextAddress
      have width : 1 ≤ 2^s.nr 2 := by omega
      simpa using (Nat.le_mul_of_pos_right (s.nr 56+i) (by omega : 0 < 2^s.nr 2)).trans' (by omega : s.nr 56 ≤ s.nr 56+i)
    have natCell : t.nm address = q.nm address := outside _ (Or.inr (by rw [head]; exact prefixRoom.trans high))
    exact ⟨natCell.trans natBank,(congrFun rm address).trans realBank⟩
  · intro i active
    let address := contextAddress (s.nr 2) 0 (s.nr 56+8*i+5)
    intro previous
    have high : s.nr 56 ≤ address := by
      unfold address contextAddress
      have powered : 0 < 2^s.nr 2 := by positivity
      have := Nat.le_mul_of_pos_right (s.nr 56+8*i+5) powered
      omega
    exact (outside address (Or.inr (by rw [head]; exact prefixRoom.trans high))).trans
      (saveFrame.previousLog i active previous)
  · intro ctx small other active i
    obtain ⟨natBank,realBank⟩ := saveFrame.privateCell ctx small other i (Or.inl (Nat.ne_of_gt active))
    let address := contextAddress (s.nr 2) ctx (s.nr 56+i)
    have high : s.nr 56 ≤ address := by
      unfold address contextAddress
      have := Nat.le_mul_of_pos_right (s.nr 56+i) (show 0 < 2^s.nr 2 by positivity)
      omega
    have natCell : t.nm address = q.nm address := outside _ (Or.inr (by rw [head]; exact prefixRoom.trans high))
    exact ⟨natCell.trans natBank,(congrFun rm address).trans realBank⟩

  · exact (congrFun registers 62).trans (reg 62 (by decide)).2


/-- Reload the selected program and the pointers to its original inputs.
The caller can then dispatch through the restored continuation register. -/
theorem schedulerMount_correct (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = pre.length) (hl : s.halted = false)
    (parked : StoredChild regs s q) (supported : RegistersSupported regs (activeChildState s 0)) :
    let P := pre ++ schedulerMountCode pre.length regs ++ post
    let t := (arithmeticStep P)^[24+regs.length*(4*s.nr 2+11)] s
    t.pc = pre.length+24+14*regs.length ∧ t.halted = false ∧ activeChildState t q.pc = q ∧
      (∀ j : Fin 9, t.nr (childMetadataRegisters[j.val]'j.isLt) = s.nm (metadataHead s+j.val)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.nr j = s.nr j) ∧
      t.rr 62 = s.rr 62 := by
  let tail := restoreChildRegistersCode (pre.length+24) regs ++ post
  let head := pre ++ (metadataCode false).map (relocateBranch pre.length)
  let P := pre ++ schedulerMountCode pre.length regs ++ post
  let entered := {s with pc := 0}
  let state := (arithmeticStep (metadataCode false))^[24] entered
  let mounted := shiftPC pre.length state
  obtain ⟨pos,live,rr,rm,loaded,_,other,nm⟩ := switchImported_metadataCode_correct false entered rfl hl
  have nat := nm rfl
  have hNat : state.nm = s.nm := nat
  have hReal : state.rm = s.rm := rm
  have hRegs : state.rr = s.rr := rr
  have route := switchImported_relocateBranch_liveRun pre (metadataCode false) tail entered 24 live
  have start : shiftPC pre.length entered = s := by simp [entered,shiftPC,← hp]
  have eq : pre ++ (metadataCode false).map (relocateBranch pre.length) ++ tail = P := by
    simp [tail,P,schedulerMountCode,List.append_assoc]
  rw [eq,start] at route
  have len : head.length = pre.length+24 := by
    simp only [head,List.length_append,List.length_map,show (metadataCode false).length = 24 from rfl]
  have hpc : mounted.pc = head.length := by simp [mounted,shiftPC,len,show state.pc = 24 from pos]
  have ctrl (i : ℕ) (safe : i = 1 ∨ i = 2 ∨ i = 56 ∨ 64 ≤ i) : state.nr i = s.nr i := by
    exact other i (by omega) (by omega) (by intro _; simp [childMetadataRegisters]; omega)
  have hold : StoredChild regs mounted q := by
    have h1 := ctrl 1 (by simp)
    have h2 := ctrl 2 (by simp)
    have h56 := ctrl 56 (by simp)
    refine ⟨parked.supported,?_,?_,?_,?_,parked.live⟩
    · intro r hr
      simpa [mounted,shiftPC,hNat,slotAddressOfRegister,h1,h2,h56] using parked.natReg r hr
    · intro r hr
      simpa [mounted,shiftPC,hReal,slotAddressOfRegister,h1,h2,h56] using parked.realReg r hr
    · simpa [mounted,shiftPC,activeChildState,contextBankView,hNat,h1,h2,h56] using parked.natMem
    · simpa [mounted,shiftPC,activeChildState,contextBankView,hReal,h1,h2,h56] using parked.realMem
  have support : RegistersSupported regs (activeChildState mounted 0) := by
    refine ⟨?_,?_⟩
    · intro i notReg
      change state.nr (childReg i) = 0
      rw [ctrl _ (Or.inr (Or.inr (Or.inr (by unfold childReg; omega))))]
      exact supported.natural i notReg
    · intro i notReg
      change state.rr (childReg i) = 0
      rw [hRegs]
      exact supported.real i notReg
  have view := restore_stored_child head post regs mounted q hpc live support hold
  have run := switchImported_restoreChildRegistersCode_correct head post regs mounted hpc live
  have shape : head ++ restoreChildRegistersCode head.length regs ++ post = P := by
    simp [head,len,P,schedulerMountCode,List.append_assoc]
  have bits : mounted.nr 2 = s.nr 2 := ctrl 2 (by simp)
  dsimp only at view run ⊢
  rw [shape,bits] at view run
  rw [show 24+regs.length*(4*s.nr 2+11) = regs.length*(4*s.nr 2+11)+24 by omega,
    Function.iterate_add_apply,route]
  obtain ⟨exit,alive,natAfter,realAfter,natFrame,realFrame,_,_⟩ := run
  refine ⟨exit.trans (by rw [len]),alive,view,?_,natAfter.trans hNat,realAfter.trans hReal,?_,?_⟩
  · intro j
    let r := childMetadataRegisters[j.val]'j.isLt
    have small : 8 ≤ r ∧ r < 64 := by fin_cases j <;> decide
    have intact := natFrame r (Or.inr (Or.inr small.1)) (fun i _ => by unfold childReg; omega)
    exact intact.trans (loaded j)
  · intro j safe absent
    have restored := natFrame j (by rcases safe with h|h|h <;> omega) (fun i _ => by
      unfold childReg
      rcases safe with h|h|h <;> omega)
    exact restored.trans (other j (by rcases safe with h|h|h <;> omega) (by rcases safe with h|h|h <;> omega) (fun _ => absent))
  · exact (realFrame 62 (by decide) (fun j _ => by unfold childReg; omega)).trans (congrFun hRegs 62)

#print axioms schedulerMount_correct

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ {small large : List (Bool × ℕ)} {q : ArithmeticState}
    (h : RegistersSupported small q) (includes : ∀ r ∈ small, r ∈ large),
    RegistersSupported large q) ∧
  (∀ (decomposer child : OnlineProgram),
    (true,2000) ∈ switchRegistersWithStrength decomposer child) ∧
  (∀ (decomposer child : OnlineProgram) (r : Bool × ℕ)
    (mem : r ∈ switchRegisters decomposer child),
    r ∈ switchRegistersWithStrength decomposer child) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (r : ℕ)
    («protected» : ∀ op, P[s.machine.pc]? = some op → destination op ≠ some (false,r)),
    (onlineStep P n m b T ε G dec S ω s).machine.nr r = s.machine.nr r) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (r ticks : ℕ)
    («protected» : ∀ i < ticks, let q := (onlineStep P n m b T ε G dec S ω)^[i] s
      ∀ op, P[q.machine.pc]? = some op → destination op ≠ some (false,r)),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.nr r = s.machine.nr r) ∧
  (∀ (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (initial : InteractionState) (supported : RegistersSupported regs initial.machine) (k : ℕ),
    RegistersSupported regs ((onlineStep P n m b T ε G dec S ω)^[k] initial).machine) ∧
  (∀ (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ),
    RegistersSupported regs (interaction P n m b T ε G dec S ω k).machine) ∧
  (∀ (decomposer child P : OnlineProgram)
    (which : P = decomposer ∨ P = child)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ),
    RegistersSupported (switchRegisters decomposer child) (interaction P n m b T ε G dec S ω k).machine) ∧
  (∀ {regs : List (Bool × ℕ)} {s q : ArithmeticState}
    (parked : StoredChild regs s q),
    readOutput (activeChildState s q.pc) = readOutput q) ∧
  (∀ (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (nat : contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0)
    (real : contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0),
    StoredChild regs s ({} : ArithmeticState)) ∧
  (∀ {regs : List (Bool × ℕ)} {s q : ArithmeticState}
    (old : StoredChild regs s q) (r : ℕ) (x : ℝ)
    (used : (true,r) ∈ regs) (fits : s.nr 1 < 2^s.nr 2),
    StoredChild regs {s with rm := Function.update s.rm (slotAddressOfRegister s r) x}
      {q with rr := Function.update q.rr r x}) ∧
  (∀ {regs : List (Bool × ℕ)} (r : ℕ) (s q : ArithmeticState)
    (hp : s.pc = 0) (hl : s.halted = false) (old : StoredChild regs s q)
    (used : (true,r) ∈ regs) (fits : s.nr 1 < 2^s.nr 2),
    let code := seedRealRegisterCode r
    let t := (arithmeticStep code)^[4*s.nr 2+11] s
    t.pc = code.length ∧ t.halted = false ∧
      StoredChild regs t {q with rr := Function.update q.rr r (s.rr 62)} ∧ ChildRunFrame s t ∧
      (∀ j ≥ 64, t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
      t.nm = s.nm ∧ t.rm = Function.update s.rm (slotAddressOfRegister s r) (s.rr 62) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → t.nr j = s.nr j)) ∧
  (∀ (leading trailing : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = leading.length) (hl : s.halted = false)
    (old : RegistersSupported regs (activeChildState s 0)) (saved : StoredChild regs s q),
    let P := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
    activeChildState t q.pc = q) ∧
  (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState}
    (stored : StoredChild regs s q)
    (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    StoredChild regs t q) ∧
  (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (base : t.nr 56 = s.nr 56) (bits : t.nr 2 = s.nr 2)
    (nat : contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (real : contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx),
    StoredChild regs (atContext t ctx) q) ∧
  (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (frame : ChildRunFrame s t)
    (small : ctx < 2^s.nr 2) (other : ctx ≠ s.nr 1) (live : 0 < ctx),
    StoredChild regs (atContext t ctx) q) ∧
  (∀ (leading trailing : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s : ArithmeticState) (pc : ℕ) (hp : s.pc = leading.length) (hl : s.halted = false)
    (hc : s.nr 1 < 2^s.nr 2) (supported : RegistersSupported regs (activeChildState s pc)),
    let P := leading ++ saveChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
    StoredChild regs t (activeChildState s pc) ∧ ChildRunFrame s t) ∧
  (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (schedulerParkCode base regs).length = 14*regs.length+24) ∧
  (∀ (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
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
      t.rr 62 = s.rr 62) ∧
  (∀ (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = pre.length) (hl : s.halted = false)
    (parked : StoredChild regs s q) (supported : RegistersSupported regs (activeChildState s 0)),
    let P := pre ++ schedulerMountCode pre.length regs ++ post
    let t := (arithmeticStep P)^[24+regs.length*(4*s.nr 2+11)] s
    t.pc = pre.length+24+14*regs.length ∧ t.halted = false ∧ activeChildState t q.pc = q ∧
      (∀ j : Fin 9, t.nr (childMetadataRegisters[j.val]'j.isLt) = s.nm (metadataHead s+j.val)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.nr j = s.nr j) ∧
      t.rr 62 = s.rr 62) :=
  ⟨@RegistersSupported.mono,
    @switchRegisters_strength_mem,
    @switchRegisters_le_withStrength,
    @onlineStep_control_register,
    @onlineRun_control_register,
    @onlineRun_registers_supported,
    @interaction_registers_supported,
    @switchRegisters_support,
    @StoredChild.readOutput,
    @StoredChild.fresh,
    @StoredChild.supplyReal,
    @seedRealRegister_correct,
    @restore_stored_child,
    @StoredChild.same_banks,
    @StoredChild.preserve_bank,
    @StoredChild.after_other_child,
    @save_active_child,
    @schedulerParkCode_length,
    @schedulerPark_correct,
    @schedulerMount_correct⟩

#print axioms solution
