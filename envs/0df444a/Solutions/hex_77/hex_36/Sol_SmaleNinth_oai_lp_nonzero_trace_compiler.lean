-- Prove2me | solution 1 for SmaleNinth.oai_lp_nonzero_trace_compiler
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T08:52:03.015943+00:00
-- url     : https://prove2.me/submissions/ad40ad64-476f-4c7e-8fae-315ab41506e4

import Definitions.hex_c4.hex_b7.Def_OAILP_Specification
import Definitions.hex_f7.hex_cd.Def_SmaleNinth_BSSMachine
import Definitions.hex_40.hex_a1.Def_SmaleNinth_RealRAM
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

namespace SmaleNinth

open OAI.Optimization.LinearProgramming

/-- The source data bank uses the input cells after the two dimension cells.
The stored real is the negative of its source value. -/
def lpTraceDataCell (j : ℕ) : ℤ := (j : ℤ) + 2

/-- The source address bank uses negative cells, storing naturals as exact reals. -/
def lpTraceIndexCell (j : ℕ) : ℤ := -(j : ℤ) - 1

/-- Only the two source banks matter between instruction blocks. Scratch
registers and the two non-bank cells are unrestricted. -/
def LPTraceMemory (s : RAM.State ℝ) (u : RAMConfig) : Prop :=
  (∀ j, u.mem (lpTraceDataCell j) = -s.data j) ∧
  (∀ j, u.mem (lpTraceIndexCell j) = (s.index j : ℝ))

/-- Initialize the first two source address registers from the dimensions.
The data bank is already in place and the other address cells start at zero. -/
def lpTracePrelude : RAMProgram :=
  [.pset 0 0, .load 0 0, .pset 0 (-1), .store 0 0,
   .pset 0 1, .load 0 0, .pset 0 (-2), .store 0 0]

end SmaleNinth

namespace SmaleNinth

/-- Test a natural-valued countdown before moving one cell and returning to the test.
The counter and the constant one occupy real registers zero and one. -/
theorem walkBank (Q : RAMProgram) (loop : ℕ) (forward : Bool)
    (test : Q[loop]? = some (.jle 0 (loop + 4)))
    (countDown : Q[loop + 1]? = some (.sub 0 0 1))
    (move : Q[loop + 2]? = some (if forward then .pinc 0 else .pdec 0))
    (back : Q[loop + 3]? = some (.pjle 0 0 loop))
    (a : ℕ) (s : RAMConfig) (hpc : s.pc = loop)
    (hcount : s.regs 0 = (a : ℝ)) (hone : s.regs 1 = 1) :
    (RAMStep Q)^[4 * a + 1] s =
      { s with
        pc := loop + 4
        regs := Function.update s.regs 0 0
        ptrs := Function.update s.ptrs 0 (s.ptrs 0 + if forward then (a : ℤ) else -(a : ℤ)) } := by
  induction a generalizing s with
  | zero =>
    replace hcount : s.regs 0 = 0 := by simpa using hcount
    have hupdate : Function.update s.regs 0 0 = s.regs := by
      rw [← hcount, Function.update_eq_self]
    rw [show 4 * 0 + 1 = 1 by rfl, Function.iterate_one]
    cases forward <;> simp [RAMStep, hpc, test, hcount, hupdate, Function.update_eq_self]
  | succ a ih =>
    let next : RAMConfig := { s with
      regs := Function.update s.regs 0 (a : ℝ)
      ptrs := Function.update s.ptrs 0 (s.ptrs 0 + if forward then 1 else -1) }
    let next' : RAMConfig := { next with pc := loop }
    have hexit : ¬ s.regs 0 ≤ 0 := by
      rw [hcount]
      exact not_le_of_gt (Nat.cast_pos.mpr (Nat.succ_pos a))
    have hsub : s.regs 0 - s.regs 1 = (a : ℝ) := by rw [hcount, hone, Nat.cast_succ]; ring
    have hstep : (RAMStep Q)^[4] s = next' := by
      simp only [show 4 = Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))) by rfl,
        Function.iterate_succ_apply, Function.iterate_zero_apply]
      cases forward <;>
        simp [RAMStep, hpc, test, hexit, countDown, move, back, next', next, hsub, sub_eq_add_neg]
    have hnextcount : next'.regs 0 = (a : ℝ) := by simp [next', next]
    have hnextone : next'.regs 1 = 1 := by simp [next', next, hone]
    rw [show 4 * (a + 1) + 1 = (4 * a + 1) + 4 by omega,
      Function.iterate_add_apply, hstep, ih next' rfl hnextcount hnextone]
    cases forward <;> simp [next', next, Function.update_idem] <;> ring_nf

/-- Complete an indirect address lookup starting from arbitrary scratch registers. -/
theorem walkAddress (Q : RAMProgram) (entry addr a : ℕ) (forward : Bool) (u : RAMConfig)
    (hpc : u.pc = entry) (haddr : u.mem (lpTraceIndexCell addr) = (a : ℝ))
    (setAddr : Q[entry]? = some (.pset 1 (lpTraceIndexCell addr)))
    (readAddr : Q[entry + 1]? = some (.load 0 1))
    (setOne : Q[entry + 2]? = some (.const 1 1))
    (setBase : Q[entry + 3]? = some (.pset 0 (if forward then 2 else -1)))
    (test : Q[entry + 4]? = some (.jle 0 (entry + 8)))
    (countDown : Q[entry + 5]? = some (.sub 0 0 1))
    (move : Q[entry + 6]? = some (if forward then .pinc 0 else .pdec 0))
    (back : Q[entry + 7]? = some (.pjle 0 0 (entry + 4))) :
    let v := (RAMStep Q)^[4 * a + 5] u
    v.pc = entry + 8 ∧ v.mem = u.mem ∧
      v.ptrs 0 = if forward then lpTraceDataCell a else lpTraceIndexCell a := by
  let initialized : RAMConfig :=
    ⟨entry + 4, Function.update (Function.update u.regs 0 (a : ℝ)) 1 1,
      Function.update (Function.update u.ptrs 1 (lpTraceIndexCell addr)) 0
        (if forward then 2 else -1), u.mem⟩
  have hinit : (RAMStep Q)^[4] u = initialized := by
    simp only [show 4 = Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))) by rfl,
      Function.iterate_succ_apply, Function.iterate_zero_apply]
    simp [RAMStep, hpc, setAddr, readAddr, haddr, setOne, setBase, initialized]
  change let v := (RAMStep Q)^[4 * a + 5] u; _
  rw [show 4 * a + 5 = (4 * a + 1) + 4 by omega, Function.iterate_add_apply, hinit,
    walkBank Q (entry + 4) forward test countDown move back a initialized rfl
      (by simp [initialized]) (by simp [initialized])]
  cases forward <;> simp [initialized, lpTraceDataCell, lpTraceIndexCell] <;> omega

end SmaleNinth

namespace SmaleNinth

open OAI.Optimization.LinearProgramming

/-- Each source instruction has a fixed-width slot. -/
def traceEntry (pc : ℕ) : ℕ := lpTracePrelude.length + 16 * pc

private def jump (pc : ℕ) : RAMInstr := .pjle 0 0 pc

private def readCell (cell : ℤ) (reg : ℕ) : RAMProgram := [.pset 1 cell, .load reg 1]

private def writeCell (cell : ℤ) (reg : ℕ) : RAMProgram := [.pset 1 cell, .store 1 reg]

private def walk (entry : ℕ) (addr : ℕ) (forward : Bool) : RAMProgram :=
  readCell (lpTraceIndexCell addr) 0 ++
  [.const 1 1, .pset 0 (if forward then 2 else -1),
   .jle 0 (entry + 8), .sub 0 0 1, (if forward then .pinc 0 else .pdec 0), jump (entry + 4)]

/-- The active instructions in one source slot. Padding is unreachable along successful
source steps. Scalar reads and writes use the stored, opposite-sign representation. -/
noncomputable def traceBlock (pc : ℕ) (ins : RAM.Instr) : RAMProgram :=
  let entry := traceEntry pc
  let next := jump (traceEntry (pc + 1))
  let readData := fun a r => readCell (lpTraceDataCell a) r
  let writeData := fun a r => writeCell (lpTraceDataCell a) r
  let readIndex := fun a r => readCell (lpTraceIndexCell a) r
  let writeIndex := fun a r => writeCell (lpTraceIndexCell a) r
  let binary := fun op a b d => readData a 2 ++ readData b 3 ++ [op 2 2 3] ++ writeData d 2 ++ [next]
  let signedBinary := fun op a b d =>
    readData a 2 ++ readData b 3 ++ [op 2 2 3, .const 3 0, .sub 2 3 2] ++ writeData d 2 ++ [next]
  match ins with
  | .const d q => [.const 2 (-(q : ℝ))] ++ writeData d 2 ++ [next]
  | .copy d a => readData a 2 ++ writeData d 2 ++ [next]
  | .add d a b => binary RAMInstr.add a b d
  | .sub d a b => binary RAMInstr.sub a b d
  | .mul d a b => signedBinary RAMInstr.mul a b d
  | .div d a b => signedBinary RAMInstr.div a b d
  | .load d a => walk entry a true ++ [.load 2 0] ++ writeData d 2 ++ [next]
  | .store a d => walk entry a true ++ readData d 2 ++ [.store 0 2, next]
  | .addrConst d a => [.const 2 (a : ℝ)] ++ writeIndex d 2 ++ [next]
  | .addrCopy d a => readIndex a 2 ++ writeIndex d 2 ++ [next]
  | .incr d a => readIndex a 2 ++ [.const 1 1, .add 2 2 1] ++ writeIndex d 2 ++ [next]
  | .decr d a => readIndex a 2 ++ [.const 1 1, .jle 2 (entry + 5), .sub 2 2 1] ++ writeIndex d 2 ++ [next]
  | .addrLoad d a => walk entry a false ++ [.load 2 0] ++ writeIndex d 2 ++ [next]
  | .addrStore a d => walk entry a false ++ readIndex d 2 ++ [.store 0 2, next]
  | .branchLT a b yes no =>
    readData a 2 ++ readData b 3 ++ [.sub 2 2 3, .jle 2 (traceEntry no), jump (traceEntry yes)]
  | .branchAddrLT a b yes no =>
    readIndex a 2 ++ readIndex b 3 ++ [.sub 2 3 2, .jle 2 (traceEntry no), jump (traceEntry yes)]
  | .jump target => [jump (traceEntry target)]
  | .halt tag => [if tag = 0 then .accept else .reject]

/-- Assemble the slots in source-program order. -/
noncomputable def traceSuffix (p : RAM.Program) : RAMProgram :=
  List.ofFn fun j : Fin (p.length * 16) =>
    (traceBlock (j.val / 16) (p[j.val / 16]'(Nat.div_lt_of_lt_mul (by
      simpa only [Nat.mul_comm] using j.isLt))))[j.val % 16]?.getD .reject

theorem traceFetch (p : RAM.Program) (pc j : ℕ) (hp : pc < p.length) (hj : j < 16) :
    (lpTracePrelude ++ traceSuffix p)[traceEntry pc + j]? =
      some ((traceBlock pc p[pc])[j]?.getD .reject) := by
  have hlt : 16 * pc + j < p.length * 16 := calc
    _ < (pc + 1) * 16 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm pc]; omega
    _ ≤ _ := Nat.mul_le_mul_right 16 hp
  have hdiv : (16 * pc + j) / 16 = pc := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (16 * pc + j) % 16 = j := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [List.getElem?_append_right (by dsimp [traceEntry]; omega), traceEntry,
    show (lpTracePrelude.length + 16 * pc + j) - lpTracePrelude.length = 16 * pc + j by omega]
  simp [traceSuffix, hlt, hdiv, hmod]

private theorem dataCell_ne_indexCell (i j : ℕ) : lpTraceDataCell i ≠ lpTraceIndexCell j := by
  dsimp [lpTraceDataCell, lpTraceIndexCell]
  omega

private theorem traceMemory_putData (s : RAM.State ℝ) (u : RAMConfig) (h : LPTraceMemory s u)
    (d : ℕ) (x : ℝ) (v : RAMConfig)
    (hm : v.mem = Function.update u.mem (lpTraceDataCell d) (-x)) :
    LPTraceMemory (s.putData d x) v := by
  constructor
  · intro j
    by_cases hj : j = d
    · subst j
      simp [hm, RAM.State.putData]
    · have hj' : lpTraceDataCell j ≠ lpTraceDataCell d := by
        dsimp [lpTraceDataCell]
        omega
      simp [hm, RAM.State.putData, Function.update_of_ne hj, Function.update_of_ne hj', h.1 j]
  · intro j
    simpa only [hm, RAM.State.putData, Function.update_of_ne (Ne.symm (dataCell_ne_indexCell d j))]
      using h.2 j

private theorem traceMemory_putIndex (s : RAM.State ℝ) (u : RAMConfig) (h : LPTraceMemory s u)
    (d x : ℕ) (v : RAMConfig)
    (hm : v.mem = Function.update u.mem (lpTraceIndexCell d) (x : ℝ)) :
    LPTraceMemory (s.putIndex d x) v := by
  constructor
  · intro j
    simpa only [hm, RAM.State.putIndex, Function.update_of_ne (dataCell_ne_indexCell j d)] using h.1 j
  · intro j
    by_cases hj : j = d
    · subst j
      simp [hm, RAM.State.putIndex]
    · have hj' : lpTraceIndexCell j ≠ lpTraceIndexCell d := by
        dsimp [lpTraceIndexCell]
        omega
      simp [hm, RAM.State.putIndex, Function.update_of_ne hj, Function.update_of_ne hj', h.2 j]

private theorem traceFetch_instr (p : RAM.Program) (pc : ℕ) (i : RAM.Instr)
    (hi : p[pc]? = some i) (j : ℕ) (hj : j < 16) :
    (lpTracePrelude ++ traceSuffix p)[traceEntry pc + j]? =
      some ((traceBlock pc i)[j]?.getD .reject) := by
  obtain ⟨hp, he⟩ := List.getElem?_eq_some_iff.mp hi
  rw [traceFetch p pc j hp hj, he]

private theorem traceFetch_start (p : RAM.Program) (pc : ℕ) (i : RAM.Instr)
    (hi : p[pc]? = some i) : (lpTracePrelude ++ traceSuffix p)[traceEntry pc]? =
      some ((traceBlock pc i)[0]?.getD .reject) := by
  simpa only [Nat.add_zero] using traceFetch_instr p pc i hi 0 (by decide)

theorem traceConstCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (d : ℕ) (q : ℚ) (hi : p[s.pc]? = some (.const d q))
    (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u) :
    let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[4] u
    v.pc = traceEntry (s.putData d (q : ℝ)).pc ∧ LPTraceMemory (s.putData d (q : ℝ)) v := by
  have h0 := traceFetch_instr p s.pc _ hi 0 (by decide)
  have h1 := traceFetch_instr p s.pc _ hi 1 (by decide)
  have h2 := traceFetch_instr p s.pc _ hi 2 (by decide)
  have h3 := traceFetch_instr p s.pc _ hi 3 (by decide)
  simp [traceBlock, writeCell, jump] at h0 h1 h2 h3
  let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[4] u
  change v.pc = traceEntry (s.putData d (q : ℝ)).pc ∧ LPTraceMemory (s.putData d (q : ℝ)) v
  have hv : v.pc = traceEntry (s.pc + 1) ∧
      v.mem = Function.update u.mem (lpTraceDataCell d) (-(q : ℝ)) := by
    simp only [v, Function.iterate_succ_apply, Function.iterate_zero_apply]
    simp [RAMStep, hpc, h0, h1, h2, h3]
  exact ⟨hv.1, traceMemory_putData s u hmem d (q : ℝ) v hv.2⟩

/-- The time-independent case for copies between entries of either register bank. -/
theorem traceCopyCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (d a : ℕ) (address : Bool)
    (hi : p[s.pc]? = some (if address then .addrCopy d a else .copy d a))
    (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u) :
    let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[5] u
    let s' := if address then s.putIndex d (s.index a) else s.putData d (s.data a)
    v.pc = traceEntry s'.pc ∧ LPTraceMemory s' v := by
  have fetch (j : ℕ) (hj : j < 16) := traceFetch_instr p s.pc _ hi j hj
  have fetch0 := traceFetch_start p s.pc _ hi
  let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[5] u
  let cell := if address then lpTraceIndexCell else lpTraceDataCell
  have hv : v.pc = traceEntry (s.pc + 1) ∧ v.mem = Function.update u.mem (cell d) (u.mem (cell a)) := by
    simp only [v, Function.iterate_succ_apply, Function.iterate_zero_apply]
    cases address <;> simp [RAMStep, hpc, fetch0, fetch, traceBlock, readCell, writeCell, jump, cell, Nat.add_assoc]
  cases address
  · exact ⟨hv.1, traceMemory_putData s u hmem d (s.data a) v (by simpa [cell, hmem.1 a] using hv.2)⟩
  · exact ⟨hv.1, traceMemory_putIndex s u hmem d (s.index a) v (by simpa [cell, hmem.2 a] using hv.2)⟩

inductive TraceArithmetic where
  | add | sub | mul | div

def TraceArithmetic.instr : TraceArithmetic → ℕ → ℕ → ℕ → RAM.Instr
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div

noncomputable def TraceArithmetic.eval : TraceArithmetic → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def TraceArithmetic.steps : TraceArithmetic → ℕ
  | .add | .sub => 8
  | .mul | .div => 10

theorem traceArithmeticCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (op : TraceArithmetic) (d a b : ℕ)
    (hi : p[s.pc]? = some (op.instr d a b))
    (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u) :
    let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[op.steps] u
    let s' := s.putData d (op.eval (s.data a) (s.data b))
    v.pc = traceEntry s'.pc ∧ LPTraceMemory s' v := by
  have fetch (j : ℕ) (hj : j < 16) := traceFetch_instr p s.pc _ hi j hj
  have fetch0 := traceFetch_start p s.pc _ hi
  let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[op.steps] u
  let x := op.eval (s.data a) (s.data b)
  have hv : v.pc = traceEntry (s.pc + 1) ∧ v.mem = Function.update u.mem (lpTraceDataCell d) (-x) := by
    cases op <;> simp only [v, TraceArithmetic.steps, Function.iterate_succ_apply,
      Function.iterate_zero_apply] <;>
      simp [RAMStep, hpc, fetch0, fetch, TraceArithmetic.instr, traceBlock, readCell, writeCell, jump,
        x, TraceArithmetic.eval, hmem.1 a, hmem.1 b, neg_sub, Nat.add_assoc] <;> ring
  exact ⟨hv.1, traceMemory_putData s u hmem d x v hv.2⟩

private def indirectInstr (address store : Bool) (d a : ℕ) : RAM.Instr :=
  match address, store with
  | false, false => .load d a
  | false, true => .store a d
  | true, false => .addrLoad d a
  | true, true => .addrStore a d

theorem traceIndirectCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (address store : Bool) (d a : ℕ)
    (hi : p[s.pc]? = some (indirectInstr address store d a))
    (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u) :
    let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[4 * s.index a + 9] u
    let dst := if store then s.index a else d
    let src := if store then d else s.index a
    let s' := if address then s.putIndex dst (s.index src) else s.putData dst (s.data src)
    v.pc = traceEntry s'.pc ∧ LPTraceMemory s' v := by
  let Q := lpTracePrelude ++ traceSuffix p
  let entry := traceEntry s.pc
  have fetch (j : ℕ) (hj : j < 16) := traceFetch_instr p s.pc _ hi j hj
  have hwalk := walkAddress Q entry a (s.index a) (!address) u hpc (hmem.2 a)
  have zero : Q[entry]? = some ((traceBlock s.pc (indirectInstr address store d a))[0]?.getD .reject) :=
    traceFetch_start p s.pc _ hi
  have hit j (hj : j < 16) : Q[entry + j]? =
      some ((traceBlock s.pc (indirectInstr address store d a))[j]?.getD .reject) := fetch j hj
  have hlookup : let w := (RAMStep Q)^[4 * s.index a + 5] u
      w.pc = entry + 8 ∧ w.mem = u.mem ∧
        w.ptrs 0 = if !address then lpTraceDataCell (s.index a) else lpTraceIndexCell (s.index a) := by
    apply hwalk
    all_goals cases address <;> cases store <;>
      simp [zero, hit, traceBlock, indirectInstr, walk, readCell, jump, entry]
  let w := (RAMStep Q)^[4 * s.index a + 5] u
  obtain ⟨hwp, hwm, hwptr⟩ := hlookup
  change w.pc = entry + 8 at hwp
  change w.mem = u.mem at hwm
  change w.ptrs 0 = (if !address then lpTraceDataCell (s.index a) else lpTraceIndexCell (s.index a)) at hwptr
  let v := (RAMStep Q)^[4 * s.index a + 9] u
  let dst := if store then s.index a else d
  let src := if store then d else s.index a
  let cell := if address then lpTraceIndexCell else lpTraceDataCell
  have hvRun : v = (RAMStep Q)^[4] w := by
    dsimp only [v, w]
    rw [show 4 * s.index a + 9 = 4 + (4 * s.index a + 5) by omega, Function.iterate_add_apply]
  have hv : v.pc = traceEntry (s.pc + 1) ∧ v.mem = Function.update u.mem (cell dst) (u.mem (cell src)) := by
    rw [hvRun]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    cases address <;> cases store <;>
      simp [RAMStep, hwp, hwm, hwptr, hit, traceBlock, indirectInstr, cell, dst, src, walk,
        readCell, writeCell, jump, entry, Nat.add_assoc]
  cases address
  · exact ⟨hv.1, traceMemory_putData s u hmem dst (s.data src) v (by simpa [cell, hmem.1 src] using hv.2)⟩
  · exact ⟨hv.1, traceMemory_putIndex s u hmem dst (s.index src) v (by simpa [cell, hmem.2 src] using hv.2)⟩

theorem traceAddrConstCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (d x : ℕ) (hi : p[s.pc]? = some (.addrConst d x))
    (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u) :
    let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[4] u
    v.pc = traceEntry (s.putIndex d x).pc ∧ LPTraceMemory (s.putIndex d x) v := by
  have fetch (j : ℕ) (hj : j < 16) := traceFetch_instr p s.pc _ hi j hj
  have fetch0 := traceFetch_start p s.pc _ hi
  let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[4] u
  have hv : v.pc = traceEntry (s.pc + 1) ∧
      v.mem = Function.update u.mem (lpTraceIndexCell d) (x : ℝ) := by
    simp only [v, Function.iterate_succ_apply, Function.iterate_zero_apply]
    simp [RAMStep, hpc, fetch0, fetch, traceBlock, writeCell, jump, Nat.add_assoc]
  exact ⟨hv.1, traceMemory_putIndex s u hmem d x v hv.2⟩

def addrStepCount (decrease : Bool) (x : ℕ) := if decrease && x != 0 then 8 else 7

theorem traceAddrMoveCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (d a : ℕ) (decrease : Bool)
    (hi : p[s.pc]? = some (if decrease then .decr d a else .incr d a))
    (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u) :
    let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[addrStepCount decrease (s.index a)] u
    let x := if decrease then s.index a - 1 else s.index a + 1
    v.pc = traceEntry (s.putIndex d x).pc ∧ LPTraceMemory (s.putIndex d x) v := by
  have fetch (j : ℕ) (hj : j < 16) := traceFetch_instr p s.pc _ hi j hj
  have fetch0 := traceFetch_start p s.pc _ hi
  let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[addrStepCount decrease (s.index a)] u
  let x := if decrease then s.index a - 1 else s.index a + 1
  have hv : v.pc = traceEntry (s.pc + 1) ∧
      v.mem = Function.update u.mem (lpTraceIndexCell d) (x : ℝ) := by
    by_cases hz : s.index a = 0
    · cases decrease <;>
        simp [v, addrStepCount, hz, Function.iterate_succ_apply,
          RAMStep, hpc, fetch0, fetch, traceBlock, readCell, writeCell, jump, hmem.2 a, x, Nat.add_assoc]
    · have hpos : (0 : ℝ) < s.index a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
      have hsub := Nat.cast_sub (R := ℝ) (Nat.pos_of_ne_zero hz : 1 ≤ s.index a)
      cases decrease <;>
        simp [v, addrStepCount, hz, Function.iterate_succ_apply,
          RAMStep, hpc, fetch0, fetch, traceBlock, readCell, writeCell, jump, hmem.2 a, hsub, x, Nat.add_assoc,
          not_le_of_gt hpos]
  exact ⟨hv.1, traceMemory_putIndex s u hmem d x v hv.2⟩

noncomputable def traceCompare (address : Bool) (s : RAM.State ℝ) (a b : ℕ) : Bool :=
  if address then decide (s.index a < s.index b) else decide (s.data a < s.data b)

theorem traceBranchCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (a b yes no : ℕ) (address : Bool)
    (hi : p[s.pc]? = some (if address then .branchAddrLT a b yes no else .branchLT a b yes no))
    (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u) :
    let tested := traceCompare address s a b
    let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[if tested then 7 else 6] u
    let s' := { s with pc := if tested then yes else no }
    v.pc = traceEntry s'.pc ∧ LPTraceMemory s' v := by
  have fetch (j : ℕ) (hj : j < 16) := traceFetch_instr p s.pc _ hi j hj
  have fetch0 := traceFetch_start p s.pc _ hi
  let tested := traceCompare address s a b
  let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[if tested then 7 else 6] u
  have hv : v.pc = traceEntry (if tested then yes else no) ∧ v.mem = u.mem := by
    cases address
    · by_cases hb : s.data a < s.data b
      · have htest : ¬ s.data b ≤ s.data a := not_le_of_gt hb
        simp [v, tested, traceCompare, hb, Function.iterate_succ_apply,
          RAMStep, hpc, fetch0, fetch, traceBlock, readCell, jump, hmem.1 a, hmem.1 b,
          Nat.add_assoc, htest]
      · have htest : s.data b ≤ s.data a := le_of_not_gt hb
        simp [v, tested, traceCompare, hb, Function.iterate_succ_apply,
          RAMStep, hpc, fetch0, fetch, traceBlock, readCell, jump, hmem.1 a, hmem.1 b,
          Nat.add_assoc, htest]
    · by_cases hb : s.index a < s.index b
      · have htest : ¬ (s.index b : ℝ) ≤ (s.index a : ℝ) := not_le_of_gt (by exact_mod_cast hb)
        simp [v, tested, traceCompare, hb, Function.iterate_succ_apply,
          RAMStep, hpc, fetch0, fetch, traceBlock, readCell, jump, hmem.2 a, hmem.2 b,
          Nat.add_assoc, htest]
      · have htest : (s.index b : ℝ) ≤ (s.index a : ℝ) := by exact_mod_cast le_of_not_gt hb
        simp [v, tested, traceCompare, hb, Function.iterate_succ_apply,
          RAMStep, hpc, fetch0, fetch, traceBlock, readCell, jump, hmem.2 a, hmem.2 b,
          Nat.add_assoc, htest]
  refine ⟨hv.1, ?_⟩
  change LPTraceMemory { s with pc := if tested then yes else no } v
  constructor
  · intro j
    change v.mem (lpTraceDataCell j) = -s.data j
    rw [hv.2]
    exact hmem.1 j
  · intro j
    change v.mem (lpTraceIndexCell j) = (s.index j : ℝ)
    rw [hv.2]
    exact hmem.2 j

theorem traceJumpCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (target : ℕ) (hi : p[s.pc]? = some (.jump target))
    (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u) :
    let v := RAMStep (lpTracePrelude ++ traceSuffix p) u
    let s' := { s with pc := target }
    v.pc = traceEntry s'.pc ∧ LPTraceMemory s' v := by
  have fetch0 := traceFetch_start p s.pc _ hi
  simp [RAMStep, hpc, fetch0, traceBlock, jump, LPTraceMemory] at *
  exact hmem

theorem traceHaltCorrect (p : RAM.Program) (s : RAM.State ℝ) (u : RAMConfig)
    (tag : ℕ) (hi : p[s.pc]? = some (.halt tag)) (hpc : u.pc = traceEntry s.pc) :
    RAMHaltedWith (lpTracePrelude ++ traceSuffix p) u (decide (tag = 0)) := by
  have fetch0 := traceFetch_start p s.pc _ hi
  by_cases h : tag = 0 <;> simp [RAMHaltedWith, hpc, fetch0, traceBlock, h]

private theorem compiledStep (p : RAM.Program) (s s' : RAM.State ℝ) (u : RAMConfig) (B : ℕ)
    (h : RAM.step p s = some s') (hpc : u.pc = traceEntry s.pc) (hmem : LPTraceMemory s u)
    (hb : ∀ j, s.index j ≤ B) :
    ∃ n ≤ 16 * (B + 1),
      let Q := lpTracePrelude ++ traceSuffix p
      let v := (RAMStep Q)^[n] u
      (s'.output = none → v.pc = traceEntry s'.pc ∧ LPTraceMemory s' v) ∧
      (∀ tag, s'.output = some tag → RAMHaltedWith Q v (decide (tag = 0))) := by
  have continuing (n : ℕ) (hn : n ≤ 16 * (B + 1)) (hout : s'.output = none)
      (hc : let v := (RAMStep (lpTracePrelude ++ traceSuffix p))^[n] u
        v.pc = traceEntry s'.pc ∧ LPTraceMemory s' v) :
      ∃ t ≤ 16 * (B + 1),
        let Q := lpTracePrelude ++ traceSuffix p
        let v := (RAMStep Q)^[t] u
        (s'.output = none → v.pc = traceEntry s'.pc ∧ LPTraceMemory s' v) ∧
        (∀ tag, s'.output = some tag → RAMHaltedWith Q v (decide (tag = 0))) :=
    ⟨n, hn, fun _ => hc, fun _ ht => by rw [hout] at ht; contradiction⟩
  have hsmall (n : ℕ) (hn : n ≤ 16) : n ≤ 16 * (B + 1) := by omega
  have hind (a : ℕ) : 4 * s.index a + 9 ≤ 16 * (B + 1) := by have := hb a; omega
  unfold RAM.step at h
  cases ho : s.output <;> rw [ho] at h
  · cases hi : p[s.pc]? <;> rw [hi] at h
    · contradiction
    rename_i ins
    cases ins with
    | const d q =>
      injection h with e
      subst s'
      exact continuing 4 (hsmall 4 (by decide)) ho (traceConstCorrect p s u d q hi hpc hmem)
    | copy d a =>
      injection h with e
      subst s'
      exact continuing 5 (hsmall 5 (by decide)) ho (traceCopyCorrect p s u d a false hi hpc hmem)
    | add d a b =>
      injection h with e
      subst s'
      exact continuing 8 (hsmall 8 (by decide)) ho (traceArithmeticCorrect p s u .add d a b hi hpc hmem)
    | sub d a b =>
      injection h with e
      subst s'
      exact continuing 8 (hsmall 8 (by decide)) ho (traceArithmeticCorrect p s u .sub d a b hi hpc hmem)
    | mul d a b =>
      injection h with e
      subst s'
      exact continuing 10 (hsmall 10 (by decide)) ho (traceArithmeticCorrect p s u .mul d a b hi hpc hmem)
    | div d a b =>
      simp only [RAM.execInstr] at h
      split at h
      · contradiction
      · injection h with e
        subst s'
        exact continuing 10 (hsmall 10 (by decide)) ho (traceArithmeticCorrect p s u .div d a b hi hpc hmem)
    | load d a =>
      injection h with e
      subst s'
      exact continuing _ (hind a) ho (traceIndirectCorrect p s u false false d a hi hpc hmem)
    | store a d =>
      injection h with e
      subst s'
      exact continuing _ (hind a) ho (traceIndirectCorrect p s u false true d a hi hpc hmem)
    | addrConst d x =>
      injection h with e
      subst s'
      exact continuing 4 (hsmall 4 (by decide)) ho (traceAddrConstCorrect p s u d x hi hpc hmem)
    | addrCopy d a =>
      injection h with e
      subst s'
      exact continuing 5 (hsmall 5 (by decide)) ho (traceCopyCorrect p s u d a true hi hpc hmem)
    | incr d a =>
      injection h with e
      subst s'
      exact continuing 7 (hsmall 7 (by decide)) ho (traceAddrMoveCorrect p s u d a false hi hpc hmem)
    | decr d a =>
      injection h with e
      subst s'
      refine continuing (addrStepCount true (s.index a)) (hsmall _ ?_) ho
        (traceAddrMoveCorrect p s u d a true hi hpc hmem)
      unfold addrStepCount
      split <;> decide
    | addrLoad d a =>
      injection h with e
      subst s'
      exact continuing _ (hind a) ho (traceIndirectCorrect p s u true false d a hi hpc hmem)
    | addrStore a d =>
      injection h with e
      subst s'
      exact continuing _ (hind a) ho (traceIndirectCorrect p s u true true d a hi hpc hmem)
    | branchLT a b yes no =>
      injection h with e
      subst s'
      refine continuing (if traceCompare false s a b then 7 else 6) (hsmall _ (by split <;> decide)) ho ?_
      simpa [traceCompare] using traceBranchCorrect p s u a b yes no false hi hpc hmem
    | branchAddrLT a b yes no =>
      injection h with e
      subst s'
      refine continuing (if traceCompare true s a b then 7 else 6) (hsmall _ (by split <;> decide)) ho ?_
      simpa [traceCompare] using traceBranchCorrect p s u a b yes no true hi hpc hmem
    | jump target =>
      injection h with e
      subst s'
      exact continuing 1 (hsmall 1 (by decide)) ho (traceJumpCorrect p s u target hi hpc hmem)
    | halt tag =>
      injection h with e
      subst s'
      refine ⟨0, Nat.zero_le _, fun ht => by contradiction, ?_⟩
      intro tag' ht
      have he : tag = tag' := Option.some.inj ht
      subst tag'
      exact traceHaltCorrect p s u tag hi hpc
  · split at h <;> contradiction

theorem lp_trace_instruction_blocks (p : RAM.Program) :
    ∃ (suffix : RAMProgram) (entry : ℕ → ℕ) (C : ℕ),
      let Q := lpTracePrelude ++ suffix
      entry 0 = lpTracePrelude.length ∧
      ∀ (s s' : RAM.State ℝ) (u : RAMConfig) (B : ℕ),
        RAM.step p s = some s' → u.pc = entry s.pc → LPTraceMemory s u →
        (∀ j, s.index j ≤ B) →
        ∃ h ≤ C * (B + 1),
          let v := (RAMStep Q)^[h] u
          (s'.output = none → v.pc = entry s'.pc ∧ LPTraceMemory s' v) ∧
          (∀ tag, s'.output = some tag → RAMHaltedWith Q v (decide (tag = 0))) := by
  exact ⟨traceSuffix p, traceEntry, 16, rfl, compiledStep p⟩

end SmaleNinth

open Matrix OAI.Optimization.LinearProgramming SmaleNinth

private def addressLiteral : RAM.Instr → ℕ
  | .addrConst _ j => j
  | _ => 0

private theorem literalBound (p : RAM.Program) :
    ∃ M : ℕ, ∀ i ∈ p, addressLiteral i ≤ M := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons i p ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (addressLiteral i) M, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_max_left _ _
    · exact (hM j hj).trans (le_max_right _ _)

private theorem updateBound {s : RAM.State ℝ} {B d x : ℕ}
    (hs : ∀ j, s.index j ≤ B) (hx : x ≤ B + 1) :
    ∀ j, (s.putIndex d x).index j ≤ B + 1 := by
  intro j
  by_cases h : j = d
  · subst j
    simpa [RAM.State.putIndex] using hx
  · simpa [RAM.State.putIndex, Function.update_of_ne h] using (hs j).trans (Nat.le_succ B)

private theorem stepBound {p : RAM.Program} {s s' : RAM.State ℝ} {B : ℕ}
    (hlit : ∀ i ∈ p, addressLiteral i ≤ B)
    (hs : ∀ j, s.index j ≤ B) (h : RAM.step p s = some s') :
    ∀ j, s'.index j ≤ B + 1 := by
  unfold RAM.step at h
  cases ho : s.output <;> rw [ho] at h
  · cases hi : p[s.pc]? <;> rw [hi] at h
    · contradiction
    rename_i i
    have hconst := hlit i (List.mem_of_getElem? hi)
    have hold (j : ℕ) := (hs j).trans (Nat.le_succ B)
    cases i <;> simp only [RAM.execInstr] at h
    all_goals first
      | split at h <;> first | contradiction | (injection h with h; subst s'; exact hold)
      | injection h with h; subst s'
    all_goals first
      | exact hold
      | apply updateBound hs
        first
        | exact (show _ ≤ B from hconst).trans (Nat.le_succ B)
        | exact Nat.succ_le_succ (hs _)
        | exact (Nat.sub_le _ _).trans (hold _)
        | exact hold _
  · split at h <;> contradiction

private theorem rowList {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (List.ofFn fun i => List.ofFn ((-A) i)).flatten =
      List.ofFn (fun j : Fin (m * n) => -matrixEntryRM A j) := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hij : (i : ℕ) * n + j < m * n := calc
    _ < ((i : ℕ) + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
  have hdiv : ((i : ℕ) * n + j) / n = i := by
    rw [Nat.mul_comm (i : ℕ) n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  simp [matrixEntryRM, hn, hij, hdiv, Nat.mod_eq_of_lt j.isLt]

private theorem inputData {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (j : ℕ) :
    encodeLP A b (lpTraceDataCell j) = -((lpInput (-A) (-b))[j]?.getD 0) := by
  have h0 : lpTraceDataCell j ≠ 0 := by dsimp [lpTraceDataCell]; omega
  have h1 : lpTraceDataCell j ≠ 1 := by dsimp [lpTraceDataCell]; omega
  have h2 : 2 ≤ lpTraceDataCell j := by dsimp [lpTraceDataCell]; omega
  have hp : lpTraceDataCell j < 2 + (m : ℤ) * n ↔ j < m * n := by
    dsimp [lpTraceDataCell]
    exact_mod_cast (show j + 2 < 2 + m * n ↔ j < m * n by omega)
  have hq : 2 + (m : ℤ) * n ≤ lpTraceDataCell j ↔ m * n ≤ j := by
    dsimp [lpTraceDataCell]
    exact_mod_cast (show 2 + m * n ≤ j + 2 ↔ m * n ≤ j by omega)
  have hr : lpTraceDataCell j < 2 + (m : ℤ) * n + m ↔ j - m * n < m := by
    dsimp [lpTraceDataCell]
    by_cases hj : m * n ≤ j
    · have aux : (j : ℤ) + 2 < 2 + (m : ℤ) * n + m ↔ j < m * n + m := by
        exact_mod_cast (show j + 2 < 2 + m * n + m ↔ j < m * n + m by omega)
      rw [aux]
      omega
    · have hm : 0 < m := by
        by_contra! hz
        simp [Nat.eq_zero_of_le_zero hz] at hj
      have aux : (j : ℤ) + 2 < 2 + (m : ℤ) * n + m := by
        exact_mod_cast (show j + 2 < 2 + m * n + m by omega)
      simp [aux, Nat.sub_eq_zero_of_le (by omega : j ≤ m * n), hm]
  have hj0 : (lpTraceDataCell j - 2).toNat = j := by dsimp [lpTraceDataCell]; omega
  have hjm : (lpTraceDataCell j - (2 + (m : ℤ) * n)).toNat = j - m * n := by
    dsimp [lpTraceDataCell]
    rw [← Int.natCast_mul]
    omega
  rw [encodeLP, if_neg h0, if_neg h1, lpInput, rowList]
  by_cases hj : j < m * n
  · rw [if_pos ⟨h2, hp.mpr hj⟩, List.getElem?_append_left (by simpa using hj)]
    simp [hj, hj0]
  · have hj' := Nat.le_of_not_gt hj
    rw [if_neg (fun h => hj (hp.mp h.2)),
      List.getElem?_append_right (by simpa using hj'), List.length_ofFn]
    by_cases hb : j - m * n < m
    · rw [dif_pos ⟨hq.mpr hj', hr.mpr hb⟩]
      simp [hb, hjm]
    · rw [dif_neg (fun h => hb (hr.mp h.2))]
      simp [hb]

private theorem preludeResult (suffix : RAMProgram) (x : ℤ → ℝ) :
    RAMRun (lpTracePrelude ++ suffix) x lpTracePrelude.length =
      ⟨8, Function.update (fun _ => 0) 0 (x 1),
        Function.update (fun _ => 0) 0 (-2),
        Function.update (Function.update x (-1) (x 0)) (-2) (x 1)⟩ := by
  change (⟨8, Function.update (Function.update (fun _ => 0) 0 (x 0)) 0 (x 1),
      Function.update (Function.update (Function.update (Function.update
        (fun _ => 0) 0 0) 0 (-1)) 0 1) 0 (-2),
      Function.update (Function.update x (-1) (x 0)) (-2) (x 1)⟩ : RAMConfig) = _
  simp only [Function.update_idem]

private theorem preludeMemory (suffix : RAMProgram) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    LPTraceMemory (RAM.start [m, n] (lpInput (-A) (-b)))
      (RAMRun (lpTracePrelude ++ suffix) (encodeLP A b) lpTracePrelude.length) := by
  rw [preludeResult]
  constructor
  · intro j
    have h₁ : lpTraceDataCell j ≠ -1 := by dsimp [lpTraceDataCell]; omega
    have h₂ : lpTraceDataCell j ≠ -2 := by dsimp [lpTraceDataCell]; omega
    simpa only [RAM.start, Function.update_of_ne h₁, Function.update_of_ne h₂] using inputData A b j
  · intro j
    rcases j with _ | j
    · simp [lpTraceIndexCell, RAM.start, encodeLP]
    rcases j with _ | j
    · simp [lpTraceIndexCell, RAM.start, encodeLP]
    have h₁ : lpTraceIndexCell (j + 2) ≠ -1 := by dsimp [lpTraceIndexCell]; omega
    have h₂ : lpTraceIndexCell (j + 2) ≠ -2 := by dsimp [lpTraceIndexCell]; omega
    have hneg : lpTraceIndexCell (j + 2) < 0 := by dsimp [lpTraceIndexCell]; omega
    have hmul : 0 ≤ (m : ℤ) * n := mul_nonneg (by positivity) (by positivity)
    simp only [Function.update_of_ne h₁, Function.update_of_ne h₂]
    rw [encodeLP]
    simp [RAM.start, show lpTraceIndexCell (j + 2) ≠ 0 by omega,
      show lpTraceIndexCell (j + 2) ≠ 1 by omega,
      show ¬ 2 ≤ lpTraceIndexCell (j + 2) by omega,
      show ¬ 2 + (m : ℤ) * n ≤ lpTraceIndexCell (j + 2) by omega]

theorem solution (p : RAM.Program) :
    ∃ (Q : SmaleNinth.RAMProgram) (D : ℕ),
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
        0 < m → 0 < n →
        ∀ (k : ℕ) (trace : Fin (k + 1) → RAM.State ℝ) (tag : ℕ),
          RAM.Trace p (RAM.start [m, n] (lpInput (-A) (-b))) k trace →
          (trace (Fin.last k)).output = some tag →
          SmaleNinth.RAMDecidesInTime Q (SmaleNinth.encodeLP A b)
            (D * (m * n + m + 2 + k + 1) ^ 2) (decide (tag = 0)) := by
  obtain ⟨suffix, entry, C, hentry, hblock⟩ := lp_trace_instruction_blocks p
  obtain ⟨M, hM⟩ := literalBound p
  let Q := lpTracePrelude ++ suffix
  refine ⟨Q, 8 + C * (M + 1), ?_⟩
  intro m n A b hm _hn k trace tag htrace htag
  let N := m * n + m + 2
  let B := max (max m n) M
  let J := C * (B + k + 1)
  let x := encodeLP A b
  have hstep (i : ℕ) (hi : i < k) :
      RAM.step p (trace ⟨i, by omega⟩) = some (trace ⟨i + 1, by omega⟩) :=
    htrace.2 ⟨i, hi⟩
  have bound (i : ℕ) (hi : i ≤ k) (j : ℕ) : (trace ⟨i, by omega⟩).index j ≤ B + i := by
    induction i generalizing j with
    | zero =>
      rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, htrace.1]
      rcases j with _ | j
      · exact (le_max_left m n).trans (le_max_left _ M)
      rcases j with _ | j
      · exact (le_max_right m n).trans (le_max_left _ M)
      · exact Nat.zero_le _
    | succ i ih =>
      have hBk : M ≤ B + i := (le_max_right _ M).trans (Nat.le_add_right B i)
      exact stepBound (fun ins hins => (hM ins hins).trans hBk)
        (ih (by omega)) (hstep i (by omega)) j
  have reach (i : ℕ) (hi : i ≤ k) : ∃ t ≤ 8 + i * J,
      let s := trace ⟨i, by omega⟩
      let u := RAMRun Q x t
      (s.output = none → u.pc = entry s.pc ∧ LPTraceMemory s u) ∧
      (∀ tag', s.output = some tag' → RAMHaltedWith Q u (decide (tag' = 0))) := by
    induction i with
    | zero =>
      refine ⟨8, by simp, ?_⟩
      rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, htrace.1]
      refine ⟨fun _ => ⟨?_, preludeMemory suffix A b⟩, ?_⟩
      · rw [show (RAM.start [m, n] (lpInput (-A) (-b))).pc = 0 from rfl, hentry]
        exact congrArg RAMConfig.pc (preludeResult suffix x)
      · intro tag' hfalse
        contradiction
    | succ i ih =>
      obtain ⟨t, ht, hcontinue, _⟩ := ih (by omega)
      have hs := hstep i (by omega)
      have hout : (trace ⟨i, by omega⟩).output = none := by
        unfold RAM.step at hs
        split at hs <;> first | assumption | contradiction
      obtain ⟨hpc, hmem⟩ := hcontinue hout
      obtain ⟨h, hh, hgood⟩ := hblock _ _ _ (B + k) hs hpc hmem
        (fun j => (bound i (by omega) j).trans (by omega))
      refine ⟨h + t, ?_, ?_⟩
      · rw [Nat.succ_mul]
        change h ≤ J at hh
        omega
      · simpa only [RAMRun, Function.iterate_add_apply] using hgood
  obtain ⟨t, ht, _, halt⟩ := reach k le_rfl
  refine ⟨t, ht.trans ?_, halt tag htag⟩
  have hnN : n ≤ N := (by simpa using Nat.mul_le_mul_right n hm : n ≤ m * n).trans (by dsimp [N]; omega)
  have hmN : m ≤ N := by dsimp [N]; omega
  have hB : B ≤ N + M := max_le_iff.mpr ⟨max_le_iff.mpr ⟨by omega, by omega⟩, by omega⟩
  let E := N + k + 1
  have hE : 1 ≤ E := by dsimp [E]; omega
  have hkE : k ≤ E := by dsimp [E]; omega
  have hsum : B + k + 1 ≤ (M + 1) * E := calc
    _ ≤ E + M := by dsimp [E]; omega
    _ ≤ E + M * E := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left M hE) E
    _ = _ := by ring
  have hkJ : k * J ≤ C * (M + 1) * E ^ 2 := calc
    _ ≤ E * (C * ((M + 1) * E)) := Nat.mul_le_mul hkE (Nat.mul_le_mul_left C hsum)
    _ = _ := by ring
  have h8 : 8 ≤ 8 * E ^ 2 := by
    simpa using Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hE 2)
  change 8 + k * J ≤ (8 + C * (M + 1)) * E ^ 2
  rw [Nat.add_mul]
  exact Nat.add_le_add h8 hkJ
