-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_dense_start_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T00:28:35.973007+00:00
-- url     : https://prove2.me/submissions/b87f2cd9-dbb9-4f53-afea-3f83ee2ba3de

import Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart
import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_a5.hex_ce.Thm_AdaptiveRefresh_Main_Reduction_scheduler_parameter_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private moveOnlineProgram exactDispatchPrefix schedulerParameterPrelude schedulerCapacityPrefix from Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

namespace AdaptiveRefresh.Main.Reduction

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

private theorem denseStart_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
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

private theorem denseStart_relocateOnline_activeRun : (∀ (leading block trailing : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (steps : ℕ)
    (hd : ((onlineStep block n m b T ε G dec S ω)^[steps] s).done = false)
    (hh : ((onlineStep block n m b T ε G dec S ω)^[steps] s).machine.halted = false),
    (onlineStep (leading ++ block.map (relocateOnline leading.length) ++ trailing)
      n m b T ε G dec S ω)^[steps] (relocateInteraction leading.length s) =
      relocateInteraction leading.length ((onlineStep block n m b T ε G dec S ω)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem denseStart_capacityBitsCode_correct : (∀ (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let b := capacityBits (s.nr 0)
    let t := (arithmeticStep capacityBitsCode)^[5 * b + 6] s
    t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = b ∧ t.rr 2 = (b : ℝ) ∧ t.rr 0 = s.rr 0) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.2.2.1

private theorem denseStart_schedulerParametersCode_correct : (∀ (C K m : ℕ) (ε : ℝ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false)
    (hBits : s.rr 2 = capacityBits (max 2 m)) (hε : s.rr 0 = ε),
    let t := (arithmeticStep (schedulerParametersCode C K))^[13] s
    t.pc = 13 ∧ t.halted = false ∧
      t.rr 6 = schedulerConductance K m ∧
      t.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.nm = s.nm ∧ t.rm = s.rm) :=
  scheduler_parameter_specifications.1

private theorem dispatch_steps (P : OnlineProgram) (r n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ)
    (h0 : P[0]? = some (.core (.natConst 0 0)))
    (h1 : P[1]? = some (.inputNat 32 0))
    (h2 : P[2]? = some (.core (.natConst 1 1)))
    (h3 : P[3]? = some (.inputNat 25 1))
    (h4 : P[4]? = some (.core (.natBranch 32 0 6 5)))
    (h5 : P[5]? = some (.core (.natBranch 25 32 6 95))) :
    let ticks := if n = 0 then 5 else 6
    let q := interaction P n m r T ε G false S ω ticks
    q.machine.pc = (if n = 0 ∨ m ≤ n then 6 else 95) ∧ q.work = ticks ∧
      q.done = false ∧ q.machine.halted = false ∧ q.G = G ∧ q.outputs = [] ∧
      q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m := by
  by_cases hn : n = 0
  · subst n
    simp [interaction, Function.iterate_succ_apply', onlineStep, arithmeticStep,
      List.getElem?_map, initialNatInput, h0,h1,h2,h3,h4]
  · have hn' : ¬n ≤ 0 := by omega
    by_cases hm : m ≤ n <;>
      simp [interaction, Function.iterate_succ_apply', onlineStep, arithmeticStep,
        List.getElem?_map, initialNatInput, h0,h1,h2,h3,h4,h5, hn, hn', hm]

/-- In the dense regime the dispatcher reaches the first dense instruction
after six steps, with empty memory and the dimensions in registers. -/
theorem unweightedScheduler_dense_entry (dense : OnlineProgram) {n m T : ℕ}
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m) :
    let q := interaction (unweightedSchedulerProgram dense) n m 0 T ε G false S ω 6
    q.machine.pc = 95 ∧ q.work = 6 ∧ q.done = false ∧ q.machine.halted = false ∧
      q.G = G ∧ q.outputs = [] ∧ q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m := by
  simpa only [Nat.ne_of_gt hn, hm.not_ge, or_self, if_false] using
    dispatch_steps (unweightedSchedulerProgram dense) 0 n m T ε G S ω
      rfl rfl rfl rfl rfl rfl

theorem unweightedScheduler_dense_entry_registers (dense : OnlineProgram) {n m T : ℕ}
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m) (j : ℕ) (high : 63 ≤ j) :
    let q := interaction (unweightedSchedulerProgram dense) n m 0 T ε G false S ω 6
    q.machine.nr j = 0 ∧ q.machine.rr j = 0 ∧ q.history = ([],[],[]) := by
  have h0 : (unweightedSchedulerProgram dense)[0]? = some (.core (.natConst 0 0)) := rfl
  have h1 : (unweightedSchedulerProgram dense)[1]? = some (.inputNat 32 0) := rfl
  have h2 : (unweightedSchedulerProgram dense)[2]? = some (.core (.natConst 1 1)) := rfl
  have h3 : (unweightedSchedulerProgram dense)[3]? = some (.inputNat 25 1) := rfl
  have h4 : (unweightedSchedulerProgram dense)[4]? = some (.core (.natBranch 32 0 6 5)) := rfl
  have h5 : (unweightedSchedulerProgram dense)[5]? = some (.core (.natBranch 25 32 6 95)) := rfl
  dsimp only
  simp [interaction,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
    h0,h1,h2,h3,h4,h5,initialNatInput,show ¬ n ≤ 0 by omega,show ¬ m ≤ n by omega,
    Function.update_of_ne (by omega : j ≠ 0),Function.update_of_ne (by omega : j ≠ 1),
    Function.update_of_ne (by omega : j ≠ 25),Function.update_of_ne (by omega : j ≠ 32)]

theorem unweightedScheduler_dense_fetch (dense : OnlineProgram) (pc : ℕ) :
    (unweightedSchedulerProgram dense)[95 + pc]? = (moveOnlineProgram 95 dense)[pc]? := by
  have hLen : exactDispatchPrefix.length = 95 := rfl
  unfold unweightedSchedulerProgram
  rw [List.getElem?_append_right (by rw [hLen]; omega), hLen]
  congr 1
  omega

private theorem schedulerParameterProgram_capacity (C K : ℕ) (continuation : OnlineProgram) :
    schedulerParameterProgram C K continuation =
      embedCoreBlock schedulerParameterPrelude capacityBitsCode
        ((schedulerParametersCode C K).map (fun ins => .core (relocateBranch 13 ins)) ++
          continuation.map (relocateOnline 26)) := by
  simp [schedulerParameterProgram, schedulerCapacityPrefix, embedCoreBlock, List.append_assoc,
    show schedulerParameterPrelude.length = 3 by rfl,
    show (schedulerParameterPrelude ++ List.map (fun ins => OnlineInstruction.core
      (relocateBranch 3 ins)) capacityBitsCode).length = 13 by rfl]

private theorem noStore_run (P : List ArithmeticInstruction) (s : ArithmeticState) (ticks : ℕ)
    (safe : ∀ op ∈ P, (∀ a v, op ≠ .natStore a v) ∧ (∀ a v, op ≠ .realStore a v)) :
    let t := (arithmeticStep P)^[ticks] s
    t.nm = s.nm ∧ t.rm = s.rm := by
  induction ticks with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let q := (arithmeticStep P)^[k] s
    have once : (arithmeticStep P q).nm = q.nm ∧ (arithmeticStep P q).rm = q.rm := by
      by_cases stopped : q.halted = true
      · simp [arithmeticStep,stopped]
      · cases h : P[q.pc]? with
        | none => simp [arithmeticStep,stopped,h]
        | some op =>
          have allowed := safe op (List.mem_of_getElem? h)
          cases op <;> simp_all [arithmeticStep] <;> split <;> simp
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    exact ⟨once.1.trans ih.1,once.2.trans ih.2⟩

theorem schedulerParameterProgram_correct (C K : ℕ) (continuation : OnlineProgram)
    {n m T : ℕ} {ε : ℝ} (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc = 0) (hh : s.machine.halted = false)
    (hd : s.done = false) (hM : s.machine.nr 25 = m) (hm : 2 ≤ m) :
    let steps := 5 * capacityBits m + 22
    let t := (onlineStep (schedulerParameterProgram C K continuation)
      n m 0 T ε G false S ω)^[steps] s
    t.machine.pc = 26 ∧ t.work = s.work + steps ∧ t.done = false ∧ t.machine.halted = false ∧
      t.machine.rr 6 = schedulerConductance K m ∧
      t.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.G = s.G ∧ t.outputs = s.outputs ∧ t.history = s.history ∧ t.machine.nr 2 = capacityBits m ∧
      t.machine.rr 2 = (capacityBits m : ℝ) ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, 63 ≤ j → t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j) := by
  let P := schedulerParameterProgram C K continuation
  let f := onlineStep P n m 0 T ε G false S ω
  let setup := f^[3] s
  have h0 : P[0]? = some (.core (.natConst 0 0)) := rfl
  have h1 : P[1]? = some (.inputReal 0 0) := rfl
  have h2 : P[2]? = some (.core (.natAdd 0 25 0)) := rfl
  have hSetup : setup.machine.pc = 3 ∧ setup.machine.halted = false ∧ setup.done = false ∧
      setup.work = s.work + 3 ∧ setup.machine.nr 0 = m ∧ setup.machine.rr 0 = ε ∧
      setup.G = s.G ∧ setup.outputs = s.outputs ∧ setup.history = s.history := by
    simp [setup, f, Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map,
      h0, h1, h2, hpc, hh, hd, hM, initialRealInput]
  obtain ⟨hpSetup, hhSetup, hdSetup, hwSetup, hmSetup, heSetup, hgSetup, hoSetup, htSetup⟩ := hSetup
  let localCap := {setup with machine := {setup.machine with pc := 0}}
  have hShift : ({localCap with machine := shiftPC 3 localCap.machine} : InteractionState) = setup := by
    simp [shiftPC, localCap, ← hpSetup]
  let b := capacityBits m
  let capWork := 5 * b + 6
  let capEnd := (arithmeticStep capacityBitsCode)^[capWork] localCap.machine
  have hCap : capEnd.pc = 10 ∧ capEnd.halted = false ∧ capEnd.nr 2 = b ∧
      capEnd.rr 2 = (b : ℝ) ∧ capEnd.rr 0 = ε := by
    simpa only [capEnd, capWork, b, localCap, hmSetup, heSetup] using
      denseStart_capacityBitsCode_correct localCap.machine rfl (show localCap.machine.halted = false from hhSetup)
  obtain ⟨hpCap, hhCap, hNatBits, hBits, heCap⟩ := hCap
  have hCapRun : f^[capWork] setup =
      {localCap with machine := shiftPC 3 capEnd, work := setup.work + capWork} := by
    have hh' := denseStart_embedCoreBlock_liveRun schedulerParameterPrelude capacityBitsCode
      ((schedulerParametersCode C K).map (fun ins => .core (relocateBranch 13 ins)) ++
        continuation.map (relocateOnline 26))
      n m 0 T ε G false S ω localCap capWork hdSetup hhCap
    rw [← schedulerParameterProgram_capacity C K continuation] at hh'
    change f^[capWork] {localCap with machine := shiftPC 3 localCap.machine} = _ at hh'
    rw [hShift] at hh'
    exact hh'
  let localParam : InteractionState :=
    {localCap with machine := {capEnd with pc := 0}, work := setup.work + capWork}
  have hShiftParam : (f^[capWork] setup) = {localParam with machine := shiftPC 13 localParam.machine} := by
    rw [hCapRun]
    simp [localParam, shiftPC, hpCap]
  let paramEnd := (arithmeticStep (schedulerParametersCode C K))^[13] localParam.machine
  have hParam : paramEnd.pc = 13 ∧ paramEnd.halted = false ∧
      paramEnd.rr 6 = schedulerConductance K m ∧
      paramEnd.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      paramEnd.nm = capEnd.nm ∧ paramEnd.rm = capEnd.rm :=
    denseStart_schedulerParametersCode_correct C K m ε localParam.machine rfl hhCap
      (by simpa only [max_eq_right hm] using hBits) heCap
  obtain ⟨hpParams, hhParams, hφ, hη, endNatCap,endRealCap⟩ := hParam
  have setupBanks : setup.machine.nm = s.machine.nm ∧ setup.machine.rm = s.machine.rm := by
    simp [setup,f,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,h0,h1,h2,hpc,hh,hd]
  have capBanks : capEnd.nm = setup.machine.nm ∧ capEnd.rm = setup.machine.rm :=
    noStore_run capacityBitsCode localCap.machine capWork (by
      intro op h; simp [capacityBitsCode] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
  have endNat := endNatCap.trans (capBanks.1.trans setupBanks.1)
  have endReal := endRealCap.trans (capBanks.2.trans setupBanks.2)
  have hnBits : paramEnd.nr 2 = b := by
    simp [paramEnd,localParam,schedulerParametersCode,Function.iterate_succ_apply',arithmeticStep,hhCap,hNatBits]
  have hrBits : paramEnd.rr 2 = (b : ℝ) := by
    simp [paramEnd,localParam,schedulerParametersCode,Function.iterate_succ_apply',arithmeticStep,hhCap,hBits]
  have highRegisters (j : ℕ) (high : 63 ≤ j) : paramEnd.nr j = s.machine.nr j ∧ paramEnd.rr j = s.machine.rr j := by
    have highSetup : setup.machine.nr j = s.machine.nr j ∧ setup.machine.rr j = s.machine.rr j := by
      simp (disch := omega) [setup,f,Function.iterate_succ_apply',onlineStep,arithmeticStep,
        List.getElem?_map,h0,h1,h2,hpc,hh,hd,Function.update_of_ne]
    have highCap : ∀ op ∈ capacityBitsCode, naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
      simp [capacityBitsCode,List.forall_mem_cons,naturalDestination,realDestination] <;> omega
    have highParams : ∀ op ∈ schedulerParametersCode C K,
        naturalDestination op ≠ some j ∧ realDestination op ≠ some j := by
      simp [schedulerParametersCode,List.forall_mem_cons,naturalDestination,realDestination] <;> omega
    have first := arithmeticRun_preserves_register (s := localCap.machine) capWork
      (fun op h => (highCap op h).1) (fun op h => (highCap op h).2)
    have final := arithmeticRun_preserves_register (s := localParam.machine) 13
      (fun op h => (highParams op h).1) (fun op h => (highParams op h).2)
    exact ⟨final.1.trans (first.1.trans highSetup.1),final.2.trans (first.2.trans highSetup.2)⟩
  have hParamRun : f^[13] (f^[capWork] setup) =
      {localParam with machine := shiftPC 13 paramEnd, work := localParam.work + 13} := by
    rw [hShiftParam]
    exact denseStart_embedCoreBlock_liveRun schedulerCapacityPrefix (schedulerParametersCode C K)
      (continuation.map (relocateOnline 26)) n m 0 T ε G false S ω localParam 13 hdSetup hhParams
  have hTime : 5 * b + 22 = 13 + (capWork + 3) := by dsimp [capWork]; omega
  change (f^[5 * b + 22] s).machine.pc = 26 ∧
    (f^[5 * b + 22] s).work = s.work + (5 * b + 22) ∧ _
  rw [hTime, Function.iterate_add_apply, Function.iterate_add_apply, hParamRun]
  simp [shiftPC, hpParams, localParam, localCap, hhParams, hφ, hη, hwSetup, hdSetup,
    hgSetup, hoSetup, htSetup, hnBits, hrBits, endNat, endReal, b, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  exact highRegisters

private theorem moveOnlineProgram_eq_map (base : ℕ) (program : OnlineProgram) :
    moveOnlineProgram base program = program.map (relocateOnline base) := by
  unfold moveOnlineProgram
  apply List.map_congr_left
  intro op _
  cases op with
  | core op => cases op <;> rfl
  | inputNat | inputReal | updateNat | updateReal | uniform | yield => rfl

private theorem relocate_at_own_pc {s : InteractionState} {base : ℕ}
    (h : s.machine.pc = base) :
    relocateInteraction base {s with machine := {s.machine with pc := 0}} = s := by
  subst base
  cases s with
  | mk machine G msg hist outputs work done =>
    cases machine
    simp [relocateInteraction, shiftPC]

set_option maxHeartbeats 1600000 in
/-- The linked dense scheduler reaches the decomposition driver's first
instruction with both tolerances computed and no input updates delivered. -/
theorem unweightedScheduler_parameters_ready (C K : ℕ) (continuation : OnlineProgram)
    {n m T : ℕ} (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (hn : 0 < n) (hm : n < m) :
    let t := interaction (unweightedSchedulerProgram (schedulerParameterProgram C K continuation))
      n m 0 T ε G false S ω (5 * capacityBits m + 28)
    t.machine.pc = 121 ∧ t.work = 5 * capacityBits m + 28 ∧
      t.done = false ∧ t.machine.halted = false ∧
      t.machine.rr 6 = schedulerConductance K m ∧
      t.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.G = G ∧ t.outputs = [] ∧ t.machine.nr 2 = capacityBits m ∧
      t.machine.rr 2 = (capacityBits m : ℝ) ∧
      t.machine.nm = (fun _ => 0) ∧ t.machine.rm = (fun _ => 0) ∧
      t.history = ([],[],[]) ∧ (∀ j, 63 ≤ j → t.machine.nr j = 0 ∧ t.machine.rr j = 0) := by
  let dense := schedulerParameterProgram C K continuation
  let P := unweightedSchedulerProgram dense
  let f := onlineStep P n m 0 T ε G false S ω
  let entry := interaction P n m 0 T ε G false S ω 6
  have hEntry := unweightedScheduler_dense_entry dense ε G S ω hn hm (T := T)
  obtain ⟨hpEntry, hwEntry, hdEntry, hhEntry, hgEntry, hoEntry, nmEntry, rmEntry, _, hmEntry⟩ := hEntry
  let localEntry : InteractionState := {entry with machine := {entry.machine with pc := 0}}
  let stepCount := 5 * capacityBits m + 22
  let localEnd := (onlineStep dense n m 0 T ε G false S ω)^[stepCount] localEntry
  have hLocal := schedulerParameterProgram_correct C K continuation (n := n) (T := T)
    (ε := ε) G S ω localEntry rfl hhEntry hdEntry hmEntry (by omega)
  change localEnd.machine.pc = 26 ∧ localEnd.work = localEntry.work + stepCount ∧
    localEnd.done = false ∧ localEnd.machine.halted = false ∧
    localEnd.machine.rr 6 = schedulerConductance K m ∧
    localEnd.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
    localEnd.G = localEntry.G ∧ localEnd.outputs = localEntry.outputs ∧
      localEnd.history = localEntry.history ∧ localEnd.machine.nr 2 = capacityBits m ∧
      localEnd.machine.rr 2 = (capacityBits m : ℝ) ∧ _ ∧ _ ∧ _ at hLocal
  obtain ⟨hpLocal, hwLocal, hdLocal, hhLocal, hφ, hη, hgLocal, hoLocal, history, hBits, rBits, memN, memR,high⟩ := hLocal
  have hRun := denseStart_relocateOnline_activeRun exactDispatchPrefix dense []
    n m 0 T ε G false S ω localEntry stepCount hdLocal hhLocal
  have hPrefix : exactDispatchPrefix.length = 95 := rfl
  have hStart : relocateInteraction 95 localEntry = entry :=
    relocate_at_own_pc (s := entry) hpEntry
  rw [hPrefix, hStart, List.append_nil] at hRun
  have hRun' : f^[stepCount] entry = relocateInteraction 95 localEnd := by
    simpa only [f, P, unweightedSchedulerProgram, moveOnlineProgram_eq_map] using hRun
  have hTime : 5 * capacityBits m + 28 = stepCount + 6 := by dsimp [stepCount]
  have hRunAll : interaction P n m 0 T ε G false S ω (5 * capacityBits m + 28) =
      relocateInteraction 95 localEnd := by
    change f^[5 * capacityBits m + 28] {G := G} = _
    rw [hTime, Function.iterate_add_apply]
    exact hRun'
  dsimp only
  change let t := interaction P n m 0 T ε G false S ω (5 * capacityBits m + 28);
    t.machine.pc = 121 ∧ t.work = 5 * capacityBits m + 28 ∧
      t.done = false ∧ t.machine.halted = false ∧
      t.machine.rr 6 = schedulerConductance K m ∧
      t.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.G = G ∧ t.outputs = [] ∧ t.machine.nr 2 = capacityBits m ∧
      t.machine.rr 2 = (capacityBits m : ℝ) ∧
      t.machine.nm = (fun _ => 0) ∧ t.machine.rm = (fun _ => 0) ∧
      t.history = ([],[],[]) ∧ (∀ j, 63 ≤ j → t.machine.nr j = 0 ∧ t.machine.rr j = 0)
  dsimp only
  rw [hRunAll]
  refine ⟨?_, ?_, hdLocal, hhLocal, hφ, hη, hgLocal.trans hgEntry, hoLocal.trans hoEntry,hBits,rBits,
    memN.trans nmEntry,memR.trans rmEntry,?_,?_⟩
  · change 95 + localEnd.machine.pc = 121
    rw [hpLocal]
  · change localEnd.work = 5 * capacityBits m + 28
    change entry.work = 6 at hwEntry
    change localEnd.work = entry.work + stepCount at hwLocal
    exact hwLocal.trans (by rw [hwEntry,hTime,Nat.add_comm])
  · exact history.trans (unweightedScheduler_dense_entry_registers dense ε G S ω hn hm 63 le_rfl (T := T)).2.2
  · intro j hj
    have clear := unweightedScheduler_dense_entry_registers dense ε G S ω hn hm j hj (T := T)
    exact ⟨(high j hj).1.trans clear.1,(high j hj).2.trans clear.2.1⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (dense : OnlineProgram) {n m T : ℕ}
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m),
    let q := interaction (unweightedSchedulerProgram dense) n m 0 T ε G false S ω 6
    q.machine.pc = 95 ∧ q.work = 6 ∧ q.done = false ∧ q.machine.halted = false ∧
      q.G = G ∧ q.outputs = [] ∧ q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m) ∧
  (∀ (dense : OnlineProgram) {n m T : ℕ}
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m) (j : ℕ) (high : 63 ≤ j),
    let q := interaction (unweightedSchedulerProgram dense) n m 0 T ε G false S ω 6
    q.machine.nr j = 0 ∧ q.machine.rr j = 0 ∧ q.history = ([],[],[])) ∧
  (∀ (dense : OnlineProgram) (pc : ℕ),
    (unweightedSchedulerProgram dense)[95 + pc]? = (moveOnlineProgram 95 dense)[pc]?) ∧
  (∀ (C K : ℕ) (continuation : OnlineProgram)
    {n m T : ℕ} {ε : ℝ} (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc = 0) (hh : s.machine.halted = false)
    (hd : s.done = false) (hM : s.machine.nr 25 = m) (hm : 2 ≤ m),
    let steps := 5 * capacityBits m + 22
    let t := (onlineStep (schedulerParameterProgram C K continuation)
      n m 0 T ε G false S ω)^[steps] s
    t.machine.pc = 26 ∧ t.work = s.work + steps ∧ t.done = false ∧ t.machine.halted = false ∧
      t.machine.rr 6 = schedulerConductance K m ∧
      t.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.G = s.G ∧ t.outputs = s.outputs ∧ t.history = s.history ∧ t.machine.nr 2 = capacityBits m ∧
      t.machine.rr 2 = (capacityBits m : ℝ) ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, 63 ≤ j → t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j)) ∧
  (∀ (C K : ℕ) (continuation : OnlineProgram)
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
  ⟨@unweightedScheduler_dense_entry,
    @unweightedScheduler_dense_entry_registers,
    @unweightedScheduler_dense_fetch,
    @schedulerParameterProgram_correct,
    @unweightedScheduler_parameters_ready⟩

#print axioms solution
