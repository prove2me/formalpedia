-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_birth_launch_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T09:50:22.492617+00:00
-- url     : https://prove2.me/submissions/339fdd85-fd26-4a28-b0aa-b30a78f2a099

import Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput
import Theorems.hex_e6.hex_47.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_input_specifications
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_ac.hex_07.Thm_AdaptiveRefresh_Main_Reduction_child_register_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing


universe bundle_u2

namespace AdaptiveRefresh.Main.Reduction

open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private coreAt from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private retireHeadTest from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout

private theorem birthLaunchImported_SchedulerBirthInputBlock_preserve : (∀ {base endAt labels : ℕ} {s t : ArithmeticState}
    (block : SchedulerBirthInputBlock base endAt labels s)
    (registers : ∀ j, 17 ≤ j → j ≤ 24 → t.nr j = s.nr j),
    SchedulerBirthInputBlock base endAt labels t) :=
  scheduler_birth_input_specifications.2.1

private theorem birthLaunchImported_schedulerBirthCode_inputArrays : (∀ (pre post : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (parents : List ℕ) (piece : Graph)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece),
    let P := pre ++ schedulerBirthCode pre.length ++ post
    let ticks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(schedulerBirthCode pre.length).length ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[]) ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 27 = s.machine.nr 27 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length piece.length ∧
    (∀ i, s.machine.nr 56 ≤ i → t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ j, j ∈ ([1,2,38,40,41,57,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j ≥ 64, t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j) ∧
    t.machine.nr 28 = s.machine.nr 28+(parents.length+piece.length)*(3*s.machine.nr 12) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    t.machine.nr 19+4+parents.length ≤ t.machine.nr 56 ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length piece.length)
      parents.length t.machine) :=
  scheduler_birth_input_specifications.2.2.2

private theorem birthLaunchImported_arithmeticRun_preserves_register : (∀ {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r),
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r) :=
  scheduler_birth_install_specifications.1

private theorem birthLaunchImported_birthInstall_relocate : (∀ (base : ℕ),
    (birthInstallCode 0).map (relocateBranch base) = birthInstallCode base) :=
  scheduler_birth_install_specifications.2.2.2.2.2.2.1

private theorem birthLaunchImported_birthInstall_correct : (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false),
    let t := (arithmeticStep (birthInstallCode 0))^[12*s.nr 2+45] s
    let slot := s.nr 59
    let head := ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0
    let d := s.nr 41
    let registered := Function.update s.nm (pieceContextAddress s (s.nr 27)) slot
    t.pc = (birthInstallCode 0).length ∧ t.halted = false ∧ t.nr 1 = slot ∧ t.nr 59 = slot+1 ∧ t.nr 45 = head ∧
    t.nm = Function.update (Function.update registered (head+d) head) (head+d+d) head ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
    (∀ j, j = 2 ∨ 8 < j → j ∉ ([9,26,27,45,46,59] : List ℕ) → t.nr j = s.nr j)) :=
  scheduler_birth_install_specifications.2.2.2.2.2.2.2

private theorem birthLaunchImported_StoredChild_fresh : (∀ (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (nat : contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0)
    (real : contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0),
    StoredChild regs s ({} : ArithmeticState)) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.1

private theorem birthLaunchImported_seedRealRegister_correct : (∀ {regs : List (Bool × ℕ)} (r : ℕ) (s q : ArithmeticState)
    (hp : s.pc = 0) (hl : s.halted = false) (old : StoredChild regs s q)
    (used : (true,r) ∈ regs) (fits : s.nr 1 < 2^s.nr 2),
    let code := seedRealRegisterCode r
    let t := (arithmeticStep code)^[4*s.nr 2+11] s
    t.pc = code.length ∧ t.halted = false ∧
      StoredChild regs t {q with rr := Function.update q.rr r (s.rr 62)} ∧ ChildRunFrame s t ∧
      (∀ j ≥ 64, t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
      t.nm = s.nm ∧ t.rm = Function.update s.rm (slotAddressOfRegister s r) (s.rr 62) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → t.nr j = s.nr j)) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem birthLaunchImported_restore_stored_child : (∀ (leading trailing : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = leading.length) (hl : s.halted = false)
    (old : RegistersSupported regs (activeChildState s 0)) (saved : StoredChild regs s q),
    let P := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
    activeChildState t q.pc = q) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem birthLaunchImported_StoredChild_same_banks : (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState}
    (stored : StoredChild regs s q)
    (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    StoredChild regs t q) :=
  scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem birthLaunchImported_restoreChildRegistersCode_length : (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (restoreChildRegistersCode base regs).length = 14*regs.length) :=
  child_register_specifications.2.2.2.2.2.2.2.1

private theorem birthLaunchImported_restoreChildRegistersCode_correct : (∀ (leading trailing : List ArithmeticInstruction)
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

private theorem birthLaunchImported_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

private theorem birthLaunchImported_ledgerRowAddress_add_field : (∀ (b offset slot index field : ℕ),
    ledgerRowAddress b offset slot index 0 + field*(8*2^b) =
      ledgerRowAddress b offset slot index field) :=
  scheduler_ledger_specifications.2.2.2.2.2.1

private theorem birthLaunchImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem birthLaunchImported_schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem birthLaunchImported_preserveInput : (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ i < s.nr 56, t.nm i = s.nm i) (real : ∀ i < s.nr 56, t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) :=
  scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.1

private theorem birthLaunchImported_nodeAbove : (∀ {b offset address : ℕ} (h : LedgerNode b offset address),
    offset ≤ address) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.1

private theorem birthLaunchImported_contextBankViewStore : (∀ {A : Type bundle_u2} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits),
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other) :=
  scheduler_memory_kernel_specifications.{0, bundle_u2, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.1

private theorem birthLaunchImported_leContextAddress : (∀ (bits context address : ℕ),
    address ≤ contextAddress bits context address) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

private theorem administrative_work {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}) :
    t = {s with machine := t.machine,work := s.work+(b+a)} := by
  calc
    t = {u with machine := t.machine,work := u.work+b} := second
    _ = _ := by rw [first]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem schedulerBirthStartChild_online (P pre post : OnlineProgram) (entry n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (birthStartChildCode entry).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let regs := Function.update (Function.update (Function.update s.machine.nr 8 0) 40 (s.machine.nr 38)) 37 0
    (onlineStep P n m 0 T ε G false S ω)^[4] s =
      {s with machine := {s.machine with pc := entry,nr := regs},work := s.work+4} := by
  subst P
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  let code := pad ++ birthStartChildCode entry
  have fetch (i : ℕ) : code[pre.length+i]? = (birthStartChildCode entry)[i]? := by
    rw [List.getElem?_append_right (by simp [pad]),List.length_replicate,Nat.add_sub_cancel_left]
  have a : code[pre.length]? = some (.natConst 8 0) := by simpa using (fetch 0).trans (by rfl)
  have b : code[pre.length+1]? = some (.natAdd 40 38 8) := (fetch 1).trans rfl
  have c : code[pre.length+2]? = some (.natConst 37 0) := (fetch 2).trans rfl
  have d : code[pre.length+3]? = some (.jump entry) := (fetch 3).trans rfl
  let regs := Function.update (Function.update (Function.update s.machine.nr 8 0) 40 (s.machine.nr 38)) 37 0
  have started : (arithmeticStep code)^[4] s.machine = {s.machine with pc := entry,nr := regs} := by
    simp [Function.iterate_succ_apply',arithmeticStep,pc,live,a,b,c,d,regs,Nat.add_assoc]
  have coreLive : ((arithmeticStep code)^[4] s.machine).halted = false := by rw [started]; exact live
  exact (birthLaunchImported_schedulerAbsoluteCore_run pre post (birthStartChildCode entry) n m T ε G S ω s 4 running coreLive).trans
    (congrArg (fun q : ArithmeticState => {s with machine := q,work := s.work+4}) started)


private theorem birthLaunchChecked_schedulerBirthMount_online (P pre post : OnlineProgram) (entry n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ birthMountCode pre.length entry regs ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fresh : StoredChild regs s.machine ({} : ArithmeticState))
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (active : 0 < s.machine.nr 1) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} (input : ChildInputArrays s.machine cn cm η birth ([],[])) :
    let ticks := (regs.length+1)*(4*s.machine.nr 2+11)+4
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = entry ∧ t.machine.halted = false ∧
    activeChildState t.machine 0 = {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 (s.machine.rr 62)} ∧
    ChildInputArrays t.machine cn cm η birth ([],[]) ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 40 = t.machine.nr 38 ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.nr 37 = 0 ∧
    t.machine.nm = s.machine.nm ∧
    t.machine.rm = Function.update s.machine.rm (slotAddressOfRegister s.machine 2000) (s.machine.rr 62) ∧
    (∀ j, j ∈ ([19,28,38,41,56,57,58,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j, 17 ≤ j → j ≤ 24 → t.machine.nr j = s.machine.nr j) := by
  let run := onlineStep P n m 0 T ε G false S ω
  let seed := seedRealRegisterCode 2000
  let front := pre ++ (seed.map (relocateBranch pre.length)).map OnlineInstruction.core
  let restore := restoreChildRegistersCode front.length regs
  let lastFront := front++restore.map OnlineInstruction.core
  let tail := birthStartChildCode entry
  have frontLen : front.length = pre.length+seed.length := by simp [front]
  have placed : P = front ++ restore.map .core ++ (tail.map .core++post) := by
    rw [layout]
    simp only [birthMountCode,front,restore,frontLen,seed,tail,List.append_assoc]
  have seededLayout : P = embedCoreBlock pre seed (restore.map .core++tail.map .core++post) := by
    rw [placed]
    simp only [embedCoreBlock,front,List.map_map,Function.comp_def,List.append_assoc]
  let localStart := {s with machine := {s.machine with pc := 0}}
  let seedTicks := 4*s.machine.nr 2+11
  let seedResult := (arithmeticStep seed)^[seedTicks] localStart.machine
  let u := {s with machine := shiftPC pre.length seedResult,work := s.work+seedTicks}
  let seeded : ArithmeticState := {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 (s.machine.rr 62)}
  have localFresh : StoredChild regs localStart.machine ({} : ArithmeticState) :=
    birthLaunchImported_StoredChild_same_banks fresh rfl rfl rfl rfl rfl
  obtain ⟨seedPC,seedLive,stored,seedFrame,high,seedNat,seedReal,seedRegs⟩ := birthLaunchImported_seedRealRegister_correct 2000 localStart.machine
    ({} : ArithmeticState) rfl live localFresh used fits
  have initial : {localStart with machine := shiftPC pre.length localStart.machine} = s := by
    change {s with machine := {s.machine with pc := pre.length+0}} = s
    rw [Nat.add_zero,← pc]
  have seededRun : run^[seedTicks] s = u := by
    have placedRun := birthLaunchImported_embedCoreBlock_liveRun pre seed (restore.map .core++tail.map .core++post)
      n m 0 T ε G false S ω localStart seedTicks running seedLive
    rw [← seededLayout,initial] at placedRun
    exact placedRun
  have storedSeed : StoredChild regs seedResult seeded := stored
  have storedU : StoredChild regs u.machine seeded := birthLaunchImported_StoredChild_same_banks storedSeed rfl rfl rfl rfl rfl
  have controlU : ChildRunFrame s.machine u.machine :=
    ⟨seedFrame.control,seedFrame.cursor,seedFrame.previousLog,seedFrame.natCell,seedFrame.realCell,seedFrame.privateCell⟩
  have uSupport : RegistersSupported regs (activeChildState u.machine 0) := by
    refine ⟨?_,?_⟩
    · intro r absent
      exact ((high (childReg r) (by unfold childReg; omega)).1).trans (supported.natural r absent)
    · intro r absent
      exact ((high (childReg r) (by unfold childReg; omega)).2).trans (supported.real r absent)
  let pad := List.replicate front.length ArithmeticInstruction.halt
  have padLen : pad.length = front.length := List.length_replicate
  have uPC : u.machine.pc = pad.length := (congrArg (pre.length+·) seedPC).trans (frontLen.symm.trans padLen.symm)
  let restoredTicks := regs.length*(4*s.machine.nr 2+11)
  let v := run^[restoredTicks] u
  have view := birthLaunchImported_restore_stored_child pad [] regs u.machine seeded uPC seedLive uSupport storedU
  have restoreFacts := birthLaunchImported_restoreChildRegistersCode_correct pad [] regs u.machine uPC seedLive
  have bits := controlU.control 2 (by simp)
  simp only [padLen,List.append_nil,bits] at view restoreFacts
  obtain ⟨restoredPC,restoreLive,nat,real,keep,keepReal,_,_⟩ := restoreFacts
  have seededStrength : u.machine.rr 62 = s.machine.rr 62 := by
    have natural : ∀ op ∈ seed, naturalDestination op ≠ some 62 := by
      have checked : seed.all (fun op => decide (naturalDestination op ≠ some 62)) = true := rfl
      intro op member
      exact of_decide_eq_true (List.all_eq_true.mp checked op member)
    have real : ∀ op ∈ seed, realDestination op ≠ some 62 := by
      have checked : seed.all (fun op => decide (realDestination op ≠ some 62)) = true := rfl
      intro op member
      exact of_decide_eq_true (List.all_eq_true.mp checked op member)
    exact (birthLaunchImported_arithmeticRun_preserves_register (s := localStart.machine) seedTicks natural real).2
  have restoreRun := birthLaunchImported_schedulerAbsoluteCore_run front (tail.map .core++post) restore n m T ε G S ω u
    restoredTicks running restoreLive
  dsimp only at restoreRun
  rw [← placed] at restoreRun
  have restoredStrength : v.machine.rr 62 = s.machine.rr 62 := by
    rw [show v = _ from restoreRun]
    exact (keepReal 62 (by decide) (fun j _ => by unfold childReg; omega)).trans seededStrength
  have mounted : activeChildState v.machine 0 = seeded := by
    rw [show v = _ from restoreRun]
    exact view
  have vKeep (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 8 ≤ j) (low : j < 64) : v.machine.nr j = u.machine.nr j := by
    rw [show v = _ from restoreRun]
    exact keep j safe (fun r _ => by unfold childReg; omega)
  have vNat : v.machine.nm = u.machine.nm := by rw [show v = _ from restoreRun]; exact nat
  have vReal : v.machine.rm = u.machine.rm := by rw [show v = _ from restoreRun]; exact real
  have vPC : v.machine.pc = lastFront.length := by
    rw [show v = _ from restoreRun,restoredPC]
    simp [lastFront,restore,birthLaunchImported_restoreChildRegistersCode_length]
  have vLive : v.machine.halted = false := by rw [show v = _ from restoreRun]; exact restoreLive
  have tailPlacement : P = lastFront ++ tail.map .core ++ post := by
    rw [placed]
    simp only [lastFront,List.append_assoc]
  have vRunning : v.done = false := (congrArg InteractionState.done restoreRun).trans running
  have started := schedulerBirthStartChild_online P lastFront post entry n m T ε G S ω v tailPlacement vPC vLive vRunning
  let finalRegs := Function.update (Function.update (Function.update v.machine.nr 8 0) 40 (v.machine.nr 38)) 37 0
  let t := {v with machine := {v.machine with pc := entry,nr := finalRegs},work := v.work+4}
  have finish : run^[4] v = t := started
  have allSteps : run^[(regs.length+1)*(4*s.machine.nr 2+11)+4] s = t := by
    rw [show (regs.length+1)*(4*s.machine.nr 2+11)+4 = 4+(restoredTicks+seedTicks) by
        dsimp [restoredTicks,seedTicks]; rw [Nat.add_mul,one_mul]; omega,
      Function.iterate_add_apply run 4,Function.iterate_add_apply run restoredTicks,seededRun,finish]
  have tKeep (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 8 ≤ j) (low : j < 64)
      (h8 : j ≠ 8) (h37 : j ≠ 37) (h40 : j ≠ 40) : t.machine.nr j = u.machine.nr j := by
    change finalRegs j = _
    rw [show finalRegs j = v.machine.nr j by simp [finalRegs,h8,h37,h40]]
    exact vKeep j safe low
  have tSlot : t.machine.nr 1 = s.machine.nr 1 := (tKeep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (controlU.control 1 (by simp))
  have tBits : t.machine.nr 2 = s.machine.nr 2 := (tKeep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bits
  have tFloor : t.machine.nr 56 = s.machine.nr 56 :=
    (tKeep 56 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (controlU.control 56 (by simp))
  change let result := run^[(regs.length+1)*(4*s.machine.nr 2+11)+4] s; _
  dsimp only
  rw [allSteps]
  refine ⟨?_,rfl,vLive,?_,?_,?_,by simp [t,finalRegs],tSlot,tBits,?_,by simp [t,finalRegs],
    vNat.trans seedNat,vReal.trans seedReal,?_,restoredStrength,?_⟩
  · have restoredStatus : v = {u with machine := v.machine,work := u.work+restoredTicks} := by
      rw [show v = _ from restoreRun]
    have consumed := administrative_work (a := seedTicks) (b := restoredTicks)
      (show u = {s with machine := u.machine,work := s.work+seedTicks} from rfl) restoredStatus
    change {v with machine := t.machine,work := v.work+4} = _
    rw [consumed]
    congr 1
    dsimp [restoredTicks,seedTicks]
    rw [Nat.add_mul,one_mul,Nat.add_assoc]
  · change activeChildState {v.machine with pc := entry,nr := finalRegs} 0 = seeded
    have highRegs (r : ℕ) : finalRegs (childReg r) = v.machine.nr (childReg r) := by
      simp [finalRegs,Function.update_of_ne (by unfold childReg; omega : childReg r ≠ 8),
        Function.update_of_ne (by unfold childReg; omega : childReg r ≠ 37),
        Function.update_of_ne (by unfold childReg; omega : childReg r ≠ 40)]
    simpa only [activeChildState,virtualState,highRegs,finalRegs,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 37),Function.update_of_ne (by decide : (1 : ℕ) ≠ 40),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 8),Function.update_of_ne (by decide : (2 : ℕ) ≠ 37),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 40),Function.update_of_ne (by decide : (2 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (56 : ℕ) ≠ 37),Function.update_of_ne (by decide : (56 : ℕ) ≠ 40),
      Function.update_of_ne (by decide : (56 : ℕ) ≠ 8)] using mounted
  · apply birthLaunchImported_preserveInput input
    · intro j low
      exact (tKeep j (by omega) (by omega) (by omega) (by omega) (by omega)).trans (controlU.control j (by omega))
    · exact tFloor
    · intro i hi
      exact (congrFun vNat i).trans (controlU.natCell i hi)
    · intro i hi
      exact (congrFun vReal i).trans (controlU.realCell i hi)
  · refine ⟨tSlot.symm ▸ active,?_,⟨0,?_⟩⟩
    · rw [tKeep 41 (by decide) (by decide) (by decide) (by decide) (by decide),controlU.control 41 (by simp),tBits]
      exact logStride
    · change v.machine.nr 38 = _
      rw [vKeep 38 (by decide) (by decide),show u.machine.nr 38 = s.machine.nr 38 from seedRegs 38 (by decide),tBits,tFloor]
      exact logBase
  · exact (tKeep 59 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (controlU.control 59 (by decide))
  · intro j h
    have bounds : 8 < j ∧ j < 64 ∧ j ≠ 37 ∧ j ≠ 40 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (tKeep j (by omega) (by omega) (by omega) bounds.2.2.1 bounds.2.2.2).trans
      (seedRegs j (by omega))
  · intro j lo hi
    exact (tKeep j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (controlU.control j (by omega))

private theorem birthLaunchChecked_schedulerBirthInstall_online (P pre post : OnlineProgram) (n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (birthInstallCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0))
    {cn cm : ℕ} {η : ℝ} {birth : Graph} (input : ChildInputArrays s.machine cn cm η birth ([],[])) :
    let ticks := 12*s.machine.nr 2+45
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(birthInstallCode pre.length).length ∧ t.machine.halted = false ∧
    t.machine.nr 1 = s.machine.nr 59 ∧ t.machine.nr 59 = s.machine.nr 59+1 ∧
    StoredChild regs t.machine ({} : ArithmeticState) ∧ RegistersSupported regs (activeChildState t.machine 0) ∧
    ChildInputArrays t.machine cn cm η birth ([],[]) ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, j = 2 ∨ 8 < j → j ∉ ([9,26,27,45,46,59] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    let slot := s.machine.nr 59
    let head := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0
    let d := s.machine.nr 41
    t.machine.nm = Function.update (Function.update (Function.update s.machine.nm
      (pieceContextAddress s.machine (s.machine.nr 27)) slot) (head+d) head) (head+d+d) head ∧
    t.machine.rm = s.machine.rm := by
  let start := {s with machine := {s.machine with pc := 0}}
  let bits := s.machine.nr 2
  let floor := s.machine.nr 56
  let slot := s.machine.nr 59
  let dir := pieceContextAddress s.machine (s.machine.nr 27)
  let head := ledgerRowAddress bits floor slot 0 0
  let d := s.machine.nr 41
  let q := (arithmeticStep (birthInstallCode 0))^[12*bits+45] start.machine
  let shifted := shiftPC pre.length q
  obtain ⟨target,alive,selected,next,headAt,nat,real,reals,keep⟩ := birthLaunchImported_birthInstall_correct start.machine rfl live
  have entered : {start with machine := shiftPC pre.length start.machine} = s := by
    change {s with machine := {s.machine with pc := pre.length+0}} = s
    rw [Nat.add_zero,← pc]
  have assembly : embedCoreBlock pre (birthInstallCode 0) post = P := by
    rw [layout]
    simp only [embedCoreBlock,List.map_map,Function.comp_def,← birthLaunchImported_birthInstall_relocate pre.length]
  have run := birthLaunchImported_embedCoreBlock_liveRun pre (birthInstallCode 0) post n m 0 T ε G false S ω start
    (12*bits+45) running alive
  rw [assembly,entered] at run
  have selected' : shifted.nr 1 = slot := selected
  have bits' : shifted.nr 2 = bits := keep 2 (by simp) (by decide)
  have floor' : shifted.nr 56 = floor := keep 56 (by simp) (by decide)
  have position : shifted.pc = pre.length+(birthInstallCode pre.length).length := by
    have length : (birthInstallCode pre.length).length = (birthInstallCode 0).length := by
      rw [← birthLaunchImported_birthInstall_relocate pre.length,List.length_map]
    exact (congrArg (pre.length+·) target).trans (congrArg (pre.length+·) length.symm)
  have writes : shifted.nm = Function.update (Function.update (Function.update s.machine.nm dir slot)
      (head+d) head) (head+d+d) head := nat
  have dirHigh : floor ≤ dir := by
    unfold dir pieceContextAddress pieceDirectoryAddress
    exact birthLaunchImported_ledger_address_outside_io (by omega)
  have headHigh : floor ≤ head := by
    exact birthLaunchImported_nodeAbove (show LedgerNode bits floor head from ⟨slot,0,fits,rfl⟩)
  change let t := (onlineStep P n m 0 T ε G false S ω)^[12*bits+45] s; _
  dsimp only
  rw [run]
  refine ⟨rfl,position,alive,selected,next,?_,?_,?_,reals,keep,writes,real⟩
  · apply birthLaunchImported_StoredChild_fresh
    · rw [selected',bits',floor',writes]
      have room : 0 < 2^bits := by positivity
      have other : slot ≠ 0 := Nat.ne_of_gt positive
      have secondLink : head+d+d = ledgerRowAddress bits floor slot 0 2 := by
        simpa only [head,d,stride,Nat.two_mul,Nat.add_assoc] using birthLaunchImported_ledgerRowAddress_add_field bits floor slot 0 2
      have firstLink : head+d = ledgerRowAddress bits floor slot 0 1 := by
        simpa only [head,d,stride,Nat.one_mul] using birthLaunchImported_ledgerRowAddress_add_field bits floor slot 0 1
      rw [secondLink,firstLink]
      simp only [ledgerRowAddress,dir,pieceContextAddress,pieceDirectoryAddress,Nat.add_assoc]
      rw [birthLaunchImported_contextBankViewStore _ _ room fits,if_neg other,
        birthLaunchImported_contextBankViewStore _ _ room fits,if_neg other,
        birthLaunchImported_contextBankViewStore _ _ room fits,if_neg other]
      exact freshNat
    · rw [selected',bits',floor',show shifted.rm = s.machine.rm from real]
      exact freshReal
  · refine ⟨?_,?_⟩
    · intro r missing
      exact (keep (childReg r) (by unfold childReg; omega) (by unfold childReg; simp; omega)).trans
        (supported.natural r missing)
    · intro r missing
      exact (congrFun reals (childReg r)).trans (supported.real r missing)
  · refine birthLaunchImported_preserveInput input ?_ floor' ?_ (fun i _ => congrFun real i)
    · intro j range
      exact keep j (by omega) (by simp; omega)
    · intro i low
      rw [writes,Function.update_of_ne (by omega : i ≠ head+d+d),Function.update_of_ne (by omega : i ≠ head+d),
        Function.update_of_ne (by omega : i ≠ dir)]

set_option maxHeartbeats 900000 in

private theorem birthLaunchChecked_schedulerBirthLaunch_ready (pre post : OnlineProgram) (entry n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (parents : List ℕ) (piece : Graph)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2) :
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
      parents.length t.machine := by
  let base := pre.length
  let input := schedulerBirthCode base
  let front := pre++input
  let install := birthInstallCode front.length
  let mountFront := front++install.map OnlineInstruction.core
  let mount := birthMountCode mountFront.length entry regs
  let P := pre ++ schedulerBirthLaunchCode base entry regs ++ post
  let run := onlineStep P n m 0 T ε G false S ω
  have frontLen : front.length = base+input.length := by simp [front,base]
  have mountLen : mountFront.length = base+(input++install.map OnlineInstruction.core).length := by
    simp only [mountFront,front,List.length_append,Nat.add_assoc,base]
  have shape : P = pre ++ input ++ (install.map .core ++ (mount++post)) := by
    simp only [P,schedulerBirthLaunchCode,input,install,mount,frontLen,mountLen,List.append_assoc]
  have placeInstall : P = front ++ install.map .core ++ (mount++post) := by
    rw [shape]
    simp only [front,List.append_assoc]
  have placeMount : P = mountFront ++ mount ++ post := by
    rw [shape]
    simp only [mountFront,front,List.append_assoc]
  let inputTicks := 7*s.machine.nr 10+26*s.machine.nr 11+43
  let u := run^[inputTicks] s
  have loaded := birthLaunchImported_schedulerBirthCode_inputArrays pre (install.map .core ++ (mount++post)) n m T ε G S ω s
    parents piece pc live running payload
  dsimp only at loaded
  rw [← shape] at loaded
  obtain ⟨inputState,inputPC,inputLive,arrays,parentArray,key,floor,arena,oldMemory,low,seed,high,advanced,
    inputLow,parentRoom,parentBase,inputBlock⟩ := loaded
  have bits : u.machine.nr 2 = s.machine.nr 2 := low 2 (by decide)
  have uSlot : u.machine.nr 59 = s.machine.nr 59 := low 59 (by decide)
  have uNat : contextBankView u.machine.nm (u.machine.nr 56) (u.machine.nr 2) (u.machine.nr 59) = fun _ => 0 := by
    rw [floor,bits,uSlot,← freshNat]
    funext i
    unfold contextBankView
    exact (oldMemory _ (by
      unfold contextAddress
      have bound := Nat.le_mul_of_pos_right (s.machine.nr 56+i) (show 0 < 2^s.machine.nr 2 by positivity)
      omega)).1
  have uReal : contextBankView u.machine.rm (u.machine.nr 56) (u.machine.nr 2) (u.machine.nr 59) = fun _ => 0 := by
    rw [floor,bits,uSlot,← freshReal]
    funext i
    unfold contextBankView
    exact (oldMemory _ (by
      unfold contextAddress
      have bound := Nat.le_mul_of_pos_right (s.machine.nr 56+i) (show 0 < 2^s.machine.nr 2 by positivity)
      omega)).2
  have uSupported : RegistersSupported regs (activeChildState u.machine 0) := by
    refine ⟨?_,?_⟩
    · intro r absent
      exact (high (childReg r) (by unfold childReg; omega)).1.trans (supported.natural r absent)
    · intro r absent
      exact (high (childReg r) (by unfold childReg; omega)).2.trans (supported.real r absent)
  have uRunning : u.done = false := (congrArg InteractionState.done inputState).trans running
  let installTicks := 12*s.machine.nr 2+45
  let v := run^[installTicks] u
  have installed := birthLaunchChecked_schedulerBirthInstall_online P front (mount++post) n m T regs ε G S ω u placeInstall
    (inputPC.trans frontLen.symm) inputLive uRunning (by rwa [uSlot]) (by rwa [uSlot,bits])
    (by rwa [low 41 (by decide),bits]) uNat uReal uSupported arrays
  dsimp only at installed
  rw [bits] at installed
  obtain ⟨installState,installPC,installLive,vSlot,vNext,stored,vSupported,vArrays,vReal,vKeep,vNat,vRM⟩ := installed
  have vRunning : v.done = false := (congrArg InteractionState.done installState).trans uRunning
  have vBits : v.machine.nr 2 = s.machine.nr 2 := (vKeep 2 (by decide) (by decide)).trans bits
  have vFloor : v.machine.nr 56 = s.machine.nr 56 := (vKeep 56 (by decide) (by decide)).trans floor
  have slot : v.machine.nr 1 = s.machine.nr 59 := vSlot.trans uSlot
  have baseLog : v.machine.nr 38 = ledgerLogAddress (v.machine.nr 2) (v.machine.nr 56) 0 := by
    rw [vKeep 38 (by decide) (by decide),low 38 (by decide),vBits,vFloor]
    exact logBase
  have strideLog : v.machine.nr 41 = 8*2^v.machine.nr 2 := by
    rw [vKeep 41 (by decide) (by decide),low 41 (by decide),vBits]
    exact logStride
  have mountPC : v.machine.pc = mountFront.length := by
    simpa only [mountFront,List.length_append,List.length_map] using installPC
  have mounted := birthLaunchChecked_schedulerBirthMount_online P mountFront post entry n m T regs ε G S ω v placeMount
    mountPC installLive vRunning stored vSupported used (by rwa [slot]) (by rwa [slot,vBits]) baseLog strideLog vArrays
  dsimp only at mounted
  rw [vBits] at mounted
  let mountTicks := (regs.length+1)*(4*s.machine.nr 2+11)+4
  let t := run^[mountTicks] v
  obtain ⟨finalState,atChild,stillLive,childView,childInput,log,cursorLog,tSlot,tBits,tNext,tOldHeight,tNat,tReal,
    tKeep,tStrength,tInputRegs⟩ := mounted
  let head := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 0
  let dir := pieceContextAddress s.machine (s.machine.nr 27)
  let d := s.machine.nr 41
  let saved := slotAddressOfRegister (atContext s.machine (s.machine.nr 59)) 2000
  have writes : t.machine.nm = Function.update (Function.update (Function.update u.machine.nm dir (s.machine.nr 59))
      (head+d) head) (head+d+d) head := by
    rw [tNat,vNat]
    have uFloor : u.machine.nr 56 = s.machine.nr 56 := floor
    have uStride : u.machine.nr 41 = s.machine.nr 41 := low 41 (by decide)
    have uKey : u.machine.nr 27 = s.machine.nr 27 := key
    simp only [head,dir,d,bits,uFloor,uSlot,uStride,uKey,pieceContextAddress,pieceDirectoryAddress]
  have seedChanged : t.machine.rm = Function.update u.machine.rm saved (s.machine.rr 62) := by
    rw [tReal,vRM,show v.machine.rr 62 = s.machine.rr 62 from (congrFun vReal 62).trans seed]
    simp [saved,slotAddressOfRegister,atContext,vBits,vFloor,slot]
  have stable (j : ℕ) (safe : j ∈ ([19,28,38,41,56,57,58,60,61,63] : List ℕ)) : t.machine.nr j = u.machine.nr j := by
    have bounds : (j = 2 ∨ 8 < j) ∧ j ∉ ([9,26,27,45,46,59] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (tKeep j safe).trans (vKeep j bounds.1 bounds.2)
  have headHigh : s.machine.nr 56 ≤ head := birthLaunchImported_nodeAbove (show LedgerNode (s.machine.nr 2) (s.machine.nr 56) head from
    ⟨s.machine.nr 59,0,fits,rfl⟩)
  have dirHigh : s.machine.nr 56 ≤ dir := by
    unfold dir pieceContextAddress pieceDirectoryAddress
    exact birthLaunchImported_ledger_address_outside_io (by omega)
  have seedHigh : s.machine.nr 56 ≤ saved := by
    simp only [saved,slotAddressOfRegister,atContext,Function.update_self,
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 1),Function.update_of_ne (by decide : (56 : ℕ) ≠ 1)]
    exact (Nat.le_add_right _ _).trans (birthLaunchImported_leContextAddress _ _ _)
  have belowFloor (i : ℕ) (below : i < s.machine.nr 56) :
      t.machine.nm i = u.machine.nm i ∧ t.machine.rm i = u.machine.rm i := by
    rw [writes,seedChanged]
    simp [Function.update_of_ne (show i ≠ dir by omega),Function.update_of_ne (show i ≠ head+d by omega),
      Function.update_of_ne (show i ≠ head+d+d by omega),Function.update_of_ne (show i ≠ saved by omega)]
  change let result := run^[mountTicks+(installTicks+inputTicks)] s; _
  dsimp only
  rw [Function.iterate_add_apply run mountTicks,Function.iterate_add_apply run installTicks]
  refine ⟨administrative_work (a := installTicks+inputTicks) (b := mountTicks)
      (administrative_work (a := inputTicks) (b := installTicks) inputState installState) finalState,
    atChild,stillLive,?_,childInput,log,cursorLog,tSlot.trans slot,tBits,tNext.trans (vNext.trans (congrArg (·+1) uSlot)),
    tOldHeight,(stable 28 (by decide)).trans advanced,(stable 58 (by decide)).trans arena,?_,?_,?_,?_,?_,?_,
    tStrength.trans ((congrFun vReal 62).trans seed),?_⟩
  · rw [show activeChildState t.machine 0 = _ from childView,
      show v.machine.rr 62 = s.machine.rr 62 from (congrFun vReal 62).trans seed]
  · rw [stable 19 (by decide)]
    refine ⟨parentArray.length_eq,fun i hi => ?_⟩
    have edge : u.machine.nr 19+4+parents.length ≤ u.machine.nr 56 := parentRoom
    have uFloor : u.machine.nr 56 = s.machine.nr 56 := floor
    have lower := (Nat.add_lt_add_left hi (u.machine.nr 19+4)).trans_le (edge.trans_eq uFloor)
    exact (belowFloor _ lower).1.trans (parentArray.cells i hi)
  · rw [stable 19 (by decide),← floor]
    exact parentRoom
  · rwa [stable 19 (by decide)]
  · intro j safe
    have kept : ([38,41,56,57,60,61,63] : List ℕ).Sublist [19,28,38,41,56,57,58,60,61,63] := by decide
    refine (stable j (kept.subset safe)).trans ?_
    have written : j ∈ (56 :: [38,41,57,60,61,63] : List ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain fixed|other := List.mem_cons.mp written
    · subst j
      exact floor
    · have copied : ([38,41,57,60,61,63] : List ℕ).Sublist [1,2,38,40,41,57,59,60,61,63] := by decide
      exact low j (copied.subset other)
  · intro i hi
    have room : s.machine.nr 58 ≤ s.machine.nr 56 := (Nat.le_add_right _ _).trans payload.room
    have inside : i < s.machine.nr 58 := hi
    have before : u.machine.nm i = s.machine.nm i ∧ u.machine.rm i = s.machine.rm i := inputLow i inside
    have below := belowFloor i (inside.trans_le room)
    exact ⟨below.1.trans before.1,below.2.trans before.2⟩
  · intro i above
    rw [writes,seedChanged]
    have priorNat : u.machine.nm i = s.machine.nm i := (oldMemory i above).1
    have priorReal : u.machine.rm i = s.machine.rm i := (oldMemory i above).2
    simp only [head,dir,d,saved,Function.update_apply,priorNat,priorReal,true_and]
  · apply birthLaunchImported_SchedulerBirthInputBlock_preserve inputBlock
    intro j lo hi
    exact (tInputRegs j lo hi).trans (vKeep j (Or.inr (by omega)) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

theorem solution :
  (∀ (P pre post : OnlineProgram) (entry n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ birthMountCode pre.length entry regs ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fresh : StoredChild regs s.machine ({} : ArithmeticState))
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (active : 0 < s.machine.nr 1) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} (input : ChildInputArrays s.machine cn cm η birth ([],[])),
    let ticks := (regs.length+1)*(4*s.machine.nr 2+11)+4
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = entry ∧ t.machine.halted = false ∧
    activeChildState t.machine 0 = {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 (s.machine.rr 62)} ∧
    ChildInputArrays t.machine cn cm η birth ([],[]) ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 40 = t.machine.nr 38 ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.nr 37 = 0 ∧
    t.machine.nm = s.machine.nm ∧
    t.machine.rm = Function.update s.machine.rm (slotAddressOfRegister s.machine 2000) (s.machine.rr 62) ∧
    (∀ j, j ∈ ([19,28,38,41,56,57,58,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j, 17 ≤ j → j ≤ 24 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (birthInstallCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0))
    {cn cm : ℕ} {η : ℝ} {birth : Graph} (input : ChildInputArrays s.machine cn cm η birth ([],[])),
    let ticks := 12*s.machine.nr 2+45
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(birthInstallCode pre.length).length ∧ t.machine.halted = false ∧
    t.machine.nr 1 = s.machine.nr 59 ∧ t.machine.nr 59 = s.machine.nr 59+1 ∧
    StoredChild regs t.machine ({} : ArithmeticState) ∧ RegistersSupported regs (activeChildState t.machine 0) ∧
    ChildInputArrays t.machine cn cm η birth ([],[]) ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, j = 2 ∨ 8 < j → j ∉ ([9,26,27,45,46,59] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    let slot := s.machine.nr 59
    let head := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0
    let d := s.machine.nr 41
    t.machine.nm = Function.update (Function.update (Function.update s.machine.nm
      (pieceContextAddress s.machine (s.machine.nr 27)) slot) (head+d) head) (head+d+d) head ∧
    t.machine.rm = s.machine.rm) ∧
  (∀ (pre post : OnlineProgram) (entry n m T : ℕ) (regs : List (Bool × ℕ))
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
  ⟨@birthLaunchChecked_schedulerBirthMount_online, @birthLaunchChecked_schedulerBirthInstall_online, @birthLaunchChecked_schedulerBirthLaunch_ready⟩

#print axioms solution
