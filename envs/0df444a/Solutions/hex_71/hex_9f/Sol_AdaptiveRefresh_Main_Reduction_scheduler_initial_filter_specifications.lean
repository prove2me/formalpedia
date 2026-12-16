-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_filter_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:19:52.734597+00:00
-- url     : https://prove2.me/submissions/cfd38c9c-0c2f-4f48-a93c-e83b52e3b168

import Definitions.hex_65.hex_c3.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing


namespace AdaptiveRefresh.Main.Reduction

open private writeInitialRow from Definitions.hex_65.hex_c3.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter
open private initialFilterSetup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialFilterLookup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialFilterWrite from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

private theorem initialFilterImported_arithmeticRun_preserves_register : (∀ {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r),
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r) :=
  scheduler_birth_install_specifications.1

private theorem initialFilterImported_birthRunBlocks : (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) :=
  scheduler_birth_install_specifications.2.1

private theorem initialFilterImported_contextMemoryCode_correct : (∀ (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm)) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.1

private theorem initialLookup_preserves_real (s : ArithmeticState) (ticks : ℕ) :
    ((arithmeticStep (contextMemoryCode false false))^[ticks] s).rr = s.rr := by
  have single (q : ArithmeticState) :
      (arithmeticStep (contextMemoryCode false false) q).rr = q.rr := by
    by_cases halted : q.halted = true
    · simp [arithmeticStep,halted]
    · cases fetch : (contextMemoryCode false false)[q.pc]? with
      | none => simp [arithmeticStep,halted,fetch]
      | some ins =>
        have member := List.mem_of_getElem? fetch
        have checked : (contextMemoryCode false false).all (fun op => decide (realDestination op = none)) = true :=
          by decide
        have natural := of_decide_eq_true (List.all_eq_true.mp checked ins member)
        cases ins <;> simp_all [arithmeticStep,realDestination] <;> try (split <;> rfl)
  induction ticks with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',single,ih]

private theorem initialFilterLookup_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) :
    let t := (arithmeticStep initialFilterLookup)^[4*s.nr 2+11] s
    t.pc = initialFilterLookup.length ∧ t.halted = false ∧
      t.nr 7 = schedulerInitialFlag s ∧ t.nr 48 = s.nr 1 ∧ t.nr 8 = 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 0 → j ≠ 1 → 9 ≤ j → j ≠ 48 → t.nr j = s.nr j) := by
  let prep := (arithmeticStep initialFilterSetup)^[4] s
  let u : ArithmeticState := {prep with pc := 0}
  let lookup := contextMemoryCode false false
  let ticks := 4*s.nr 2+7
  let t := (arithmeticStep lookup)^[ticks] u
  have setup : prep.pc = initialFilterSetup.length ∧ prep.halted = false ∧
      prep.nr 0 = s.nr 56+s.nr 13 ∧ prep.nr 1 = s.nr 46 ∧ prep.nr 2 = s.nr 2 ∧
      prep.nr 48 = s.nr 1 ∧ prep.nr 8 = 0 ∧
      prep.nm = s.nm ∧ prep.rm = s.rm ∧ prep.rr = s.rr := by
    simp [prep,initialFilterSetup,arithmeticStep,Function.iterate_succ_apply',pc,live]
  obtain ⟨prepPc,prepLive,addr,ctx,bits,saved,zero,nat,real,rr⟩ := setup
  have kept (j : ℕ) (h0 : j ≠ 0) (h1 : j ≠ 1) (h8 : j ≠ 8) (h48 : j ≠ 48) :
      prep.nr j = s.nr j := by
    simp [prep,initialFilterSetup,arithmeticStep,Function.iterate_succ_apply',pc,live,h0,h1,h8,h48]
  have framed (j : ℕ) (high : 8 ≤ j) : t.nr j = u.nr j ∧ t.rr j = u.rr j := by
    apply initialFilterImported_arithmeticRun_preserves_register ticks
    · simp [lookup,contextMemoryCode,contextAddressCode,contextAccess,naturalDestination] <;> omega
    · simp [lookup,contextMemoryCode,contextAddressCode,contextAccess,realDestination]
  obtain ⟨pos,alive,flag,_,mem,rm⟩ := initialFilterImported_contextMemoryCode_correct false false u rfl prepLive
  rw [show u.nr 2 = s.nr 2 from bits] at pos alive flag mem rm
  have realRegs : t.rr = s.rr := by
    exact (initialLookup_preserves_real u ticks).trans rr
  have run : (arithmeticStep initialFilterLookup)^[4*s.nr 2+11] s =
      shiftPC initialFilterSetup.length t := by
    simpa only [initialFilterLookup,lookup,prep,u,t,List.append_nil,
      show ticks+4 = 4*s.nr 2+11 by dsimp [ticks] <;> omega] using
      initialFilterImported_birthRunBlocks initialFilterSetup lookup [] s 4 ticks prepLive prepPc alive
  dsimp only
  rw [run]
  refine ⟨?_,alive,?_,(framed 48 (by decide)).1.trans saved,(framed 8 (by decide)).1.trans zero,
    ?_,?_,realRegs,?_⟩
  · change initialFilterSetup.length+t.pc = initialFilterLookup.length
    simpa only [show t.pc = 10 from pos] using
      (show initialFilterSetup.length+10 = initialFilterLookup.length from rfl)
  · change t.nr 7 = schedulerInitialFlag s
    have found : t.nr 7 = u.nm (contextAddress (s.nr 2) (u.nr 1) (u.nr 0)) := flag
    rw [found,show u.nr 1 = s.nr 46 from ctx,show u.nr 0 = s.nr 56+s.nr 13 from addr,
      show u.nm = s.nm from nat]
    rfl
  · exact mem.trans nat
  · exact rm.trans real
  · intro j h0 h1 hj h48
    exact (framed j (by omega)).1.trans (kept j h0 h1 (by omega) h48)

private theorem initialFilterWrite_correct (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 8 = 0) (one : s.nr 9 = 1) :
    let keep := s.nr 7 = 0
    let t := (arithmeticStep initialFilterWrite)^[if keep then 9 else 2] s
    t.pc = initialFilterWrite.length ∧ t.halted = false ∧ t.nr 1 = s.nr 48 ∧
      t.nr 30 = (if keep then s.nr 30+3*s.nr 12 else s.nr 30) ∧
      t.nr 47 = (if keep then s.nr 47+1 else s.nr 47) ∧
      t.nm = (if keep then writeInitialRow s else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr := by
  by_cases keep : s.nr 7 = 0
  · simp [keep,initialFilterWrite,writeInitialRow,arithmeticStep,pc,live,zero,one,
      Function.iterate_succ_apply',show (3 : ℕ) = 2+1 by decide,Nat.add_mul,two_mul,Nat.add_assoc] <;> omega
  · simp [keep,initialFilterWrite,arithmeticStep,pc,live,zero,one,Function.iterate_succ_apply']

private theorem initialFilterChecked_schedulerInitialFilterRow_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (one : s.nr 9 = 1) :
    let keep := schedulerInitialFlag s = 0
    let ticks := 4*s.nr 2+11+(if keep then 9 else 2)
    let t := (arithmeticStep schedulerInitialFilterRow)^[ticks] s
    t.pc = schedulerInitialFilterRow.length ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧
      t.nr 30 = (if keep then s.nr 30+3*s.nr 12 else s.nr 30) ∧
      t.nr 47 = (if keep then s.nr 47+1 else s.nr 47) ∧
      t.nm = (if keep then writeInitialRow s else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ (∀ j, j = 2 ∨ 9 ≤ j → j ≠ 30 → j ≠ 47 → j ≠ 48 → t.nr j = s.nr j) := by
  let a := 4*s.nr 2+11
  let b := if schedulerInitialFlag s = 0 then 9 else 2
  let lookup := (arithmeticStep initialFilterLookup)^[a] s
  let u : ArithmeticState := {lookup with pc := 0}
  let t := (arithmeticStep initialFilterWrite)^[b] u
  obtain ⟨pos,alive,flag,saved,zero,mem,rm,rr,keep⟩ := initialFilterLookup_correct s pc live
  have reg (j : ℕ) (high : 9 ≤ j) (safe : j ≠ 48) : u.nr j = s.nr j :=
    keep j (by omega) (by omega) high safe
  have agrees : u.nr 7 = schedulerInitialFlag s := flag
  obtain ⟨next,live',root,cursor,count,bank,rbank,realRegs⟩ :=
    initialFilterWrite_correct u rfl alive zero ((reg 9 (by decide) (by decide)).trans one)
  rw [agrees] at next live' root cursor count bank rbank realRegs
  have run : (arithmeticStep schedulerInitialFilterRow)^[a+b] s = shiftPC initialFilterLookup.length t := by
    rw [Nat.add_comm a b]
    simpa only [schedulerInitialFilterRow,List.append_nil] using
      initialFilterImported_birthRunBlocks initialFilterLookup initialFilterWrite [] s a b alive pos live'
  dsimp only
  rw [run]
  change initialFilterLookup.length+t.pc = schedulerInitialFilterRow.length ∧ _
  have rows : writeInitialRow u = writeInitialRow s := by
    simp only [writeInitialRow,show u.nm = s.nm from mem,reg 30 (by decide) (by decide),
      reg 12 (by decide) (by decide),reg 13 (by decide) (by decide),reg 14 (by decide) (by decide),
      reg 15 (by decide) (by decide)]
  have finishReg (j : ℕ) (h1 : j ≠ 1) (h30 : j ≠ 30) (h47 : j ≠ 47) : t.nr j = u.nr j := by
    apply (initialFilterImported_arithmeticRun_preserves_register (p := initialFilterWrite) (s := u) (r := j) b ?_ ?_).1
    · simp [initialFilterWrite,naturalDestination,Ne.symm h1,Ne.symm h30,Ne.symm h47]
    · simp [initialFilterWrite,realDestination]
  have preserve2 : t.nr 2 = s.nr 2 := by
    have both := initialFilterImported_arithmeticRun_preserves_register (p := schedulerInitialFilterRow) (s := s) (r := 2) (a+b)
      (by simp [schedulerInitialFilterRow,initialFilterLookup,initialFilterSetup,initialFilterWrite,
        contextMemoryCode,contextAddressCode,contextAccess,relocateBranch,naturalDestination])
      (by simp [schedulerInitialFilterRow,initialFilterLookup,initialFilterSetup,initialFilterWrite,
        contextMemoryCode,contextAddressCode,contextAccess,relocateBranch,realDestination])
    rw [run] at both
    exact both.1
  refine ⟨?_,live',root.trans saved,?_,?_,?_,rbank.trans rm,realRegs.trans rr,
    (finishReg 8 (by decide) (by decide) (by decide)).trans zero,?_⟩
  · rw [show t.pc = initialFilterWrite.length from next]
    simp [schedulerInitialFilterRow]
  · change t.nr 30 = _
    simpa only [reg 30 (by decide) (by decide),reg 12 (by decide) (by decide)] using cursor
  · change t.nr 47 = _
    simpa only [reg 47 (by decide) (by decide)] using count
  · change t.nm = _
    simpa only [rows,show u.nm = s.nm from mem] using bank
  · intro j safe h30 h47 h48
    rcases safe with rfl|high
    · exact preserve2
    · exact (finishReg j (by omega) h30 h47).trans (reg j high h48)

private theorem schedulerInitialCopy_loop (s : ArithmeticState) (count : ℕ)
    (pc : s.pc = 2) (live : s.halted = false) (left : s.nr 30 = count)
    (zero : s.nr 8 = 0) (one : s.nr 9 = 1) (positive : 0 < s.nr 12)
    (separate : ∀ i < count, ∀ j < count, s.nr 28+s.nr 12*i ≠ s.nr 25+s.nr 12*j) :
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*count+1] s
    t.pc = 9 ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*count ∧ t.nr 25 = s.nr 25+s.nr 12*count ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ≠ 13 → a ≠ 25 → a ≠ 28 → a ≠ 30 → t.nr a = s.nr a) ∧
      (∀ i < count, t.nm (s.nr 25+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < count, a ≠ s.nr 25+s.nr 12*i) → t.nm a = s.nm a) := by
  induction count generalizing s with
  | zero =>
    simp [schedulerInitialCopyFields,arithmeticStep,pc,live,left,zero]
  | succ k ih =>
    let d := s.nr 12
    let run := arithmeticStep schedulerInitialCopyFields
    let u : ArithmeticState :=
      {s with
        pc := 2
        nr := Function.update (Function.update (Function.update (Function.update s.nr
          13 (s.nm (s.nr 28))) 28 (s.nr 28+d)) 25 (s.nr 25+d)) 30 k
        nm := Function.update s.nm (s.nr 25) (s.nm (s.nr 28))}
    have step : run^[7] s = u := by
      simp [run,schedulerInitialCopyFields,arithmeticStep,Function.iterate_succ_apply',
        pc,live,left,zero,one,u,d]
    have stride : u.nr 12 = d := rfl
    have src (i : ℕ) : u.nr 28+u.nr 12*i = s.nr 28+d*(i+1) := by
      simp [u,d,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have dst (i : ℕ) : u.nr 25+u.nr 12*i = s.nr 25+d*(i+1) := by
      simp [u,d,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have disjoint (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) :
        u.nr 28+u.nr 12*i ≠ u.nr 25+u.nr 12*j := by
      rw [src,dst]
      exact separate (i+1) (by omega) (j+1) (by omega)
    obtain ⟨pos,alive,srcEnd,dstEnd,real,realRegs,regs,stored,unwritten⟩ :=
      ih u rfl live (by simp [u]) zero one (stride ▸ positive) disjoint
    dsimp only
    rw [show 7*(k+1)+1 = (7*k+1)+7 by omega,Function.iterate_add_apply,
      show (arithmeticStep schedulerInitialCopyFields)^[7] s = u from step]
    refine ⟨pos,alive,(srcEnd.trans (src k)),(dstEnd.trans (dst k)),real,realRegs,?_,?_,?_⟩
    · intro a h13 h25 h28 h30
      exact (regs a h13 h25 h28 h30).trans (by simp [u,h13,h25,h28,h30])
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero]
        rw [unwritten (s.nr 25) (fun j _ => by
          rw [dst]
          have grows : 0 < d*(j+1) := Nat.mul_pos positive (by omega)
          omega)]
        simp [u]
      | succ i =>
        rw [← dst i,stored i (by omega),src i]
        have away : s.nr 28+d*(i+1) ≠ s.nr 25 := by
          simpa [d] using separate (i+1) hi 0 (by omega)
        exact Function.update_of_ne away _ _
    · intro addr apart
      rw [unwritten addr (fun j hj => by rw [dst]; exact apart (j+1) (by omega))]
      apply Function.update_of_ne
      simpa [d] using apart 0 (by omega)

private theorem initialFilterChecked_schedulerInitialCopyFields_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (positive : 0 < s.nr 12)
    (separate : ∀ i < s.nr 30, ∀ j < s.nr 30, s.nr 28+s.nr 12*i ≠ s.nr 25+s.nr 12*j) :
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*s.nr 30 ∧ t.nr 25 = s.nr 25+s.nr 12*s.nr 30 ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ≠ 8 → a ≠ 9 → a ≠ 13 → a ≠ 25 → a ≠ 28 → a ≠ 30 → t.nr a = s.nr a) ∧
      (∀ i < s.nr 30, t.nm (s.nr 25+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < s.nr 30, a ≠ s.nr 25+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 := by
  let u : ArithmeticState := {s with pc := 2, nr := Function.update (Function.update s.nr 8 0) 9 1}
  have start : (arithmeticStep schedulerInitialCopyFields)^[2] s = u := by
    simp [u,schedulerInitialCopyFields,arithmeticStep,Function.iterate_succ_apply',pc,live]
  obtain ⟨pos,alive,src,dst,real,realRegs,regs,stored,frame⟩ :=
    schedulerInitialCopy_loop u (s.nr 30) rfl live rfl (by simp [u]) (by simp [u])
      (by simpa [u] using positive) (by simpa [u] using separate)
  dsimp only
  rw [show 7*s.nr 30+3 = (7*s.nr 30+1)+2 by omega,Function.iterate_add_apply,start]
  refine ⟨pos,alive,by simpa [u] using src,by simpa [u] using dst,real,realRegs,?_,
    by simpa [u] using stored,by simpa [u] using frame,
    (regs 8 (by decide) (by decide) (by decide) (by decide)).trans (by simp [u]),
    (regs 9 (by decide) (by decide) (by decide) (by decide)).trans (by simp [u])⟩
  intro a h8 h9 h13 h25 h28 h30
  exact (regs a h13 h25 h28 h30).trans (by simp [u,h8,h9])

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private writeInitialRow from Definitions.hex_65.hex_c3.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter

theorem solution :
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (one : s.nr 9 = 1),
    let keep := schedulerInitialFlag s = 0
    let ticks := 4*s.nr 2+11+(if keep then 9 else 2)
    let t := (arithmeticStep schedulerInitialFilterRow)^[ticks] s
    t.pc = schedulerInitialFilterRow.length ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧
      t.nr 30 = (if keep then s.nr 30+3*s.nr 12 else s.nr 30) ∧
      t.nr 47 = (if keep then s.nr 47+1 else s.nr 47) ∧
      t.nm = (if keep then writeInitialRow s else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ (∀ j, j = 2 ∨ 9 ≤ j → j ≠ 30 → j ≠ 47 → j ≠ 48 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (positive : 0 < s.nr 12)
    (separate : ∀ i < s.nr 30, ∀ j < s.nr 30, s.nr 28+s.nr 12*i ≠ s.nr 25+s.nr 12*j),
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*s.nr 30 ∧ t.nr 25 = s.nr 25+s.nr 12*s.nr 30 ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ≠ 8 → a ≠ 9 → a ≠ 13 → a ≠ 25 → a ≠ 28 → a ≠ 30 → t.nr a = s.nr a) ∧
      (∀ i < s.nr 30, t.nm (s.nr 25+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < s.nr 30, a ≠ s.nr 25+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1) :=
  ⟨@initialFilterChecked_schedulerInitialFilterRow_correct, @initialFilterChecked_schedulerInitialCopyFields_correct⟩

#print axioms solution
