-- Prove2me | solution 1 for AHU.Matrix.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T00:42:56.331347+00:00
-- url     : https://prove2.me/submissions/cdedb8b9-ca9f-4e1f-8758-685f4a45740d

import Mathlib
import Definitions.hex_e8.hex_80.Def_AHU_Matrix_StraightLineProgram
import Theorems.hex_d5.hex_13.Thm_AHU_Matrix_lemma_6_4

set_option autoImplicit false

open AHU.Matrix

namespace Theorem61Proof

/-- Single instruction step for executing a straight-line program. -/
def stepExec {ι R : Type*} [Ring R] (x : ι → R) (vs : List R) (ins : Instr ι) : List R :=
  vs ++ [StraightLineProgram.ArithOp.eval ins.op
    (StraightLineProgram.operandValue x vs ins.lhs)
    (StraightLineProgram.operandValue x vs ins.rhs)]

/-- Execute a list of instructions starting from an existing list of intermediate results. -/
def execFrom {ι R : Type*} [Ring R] (x : ι → R) (vs : List R) (code : List (Instr ι)) : List R :=
  code.foldl (stepExec x) vs

/-- Execute a list of instructions from an empty result list. -/
def exec {ι R : Type*} [Ring R] (x : ι → R) (code : List (Instr ι)) : List R :=
  execFrom x [] code

lemma results_eq_exec {ι ο R : Type*} [Ring R] (π : StraightLineProgram ι ο) (x : ι → R) :
    π.results x = exec x π.instrs := rfl

lemma execFrom_append {ι R : Type*} [Ring R] (x : ι → R) (vs : List R)
    (c1 c2 : List (Instr ι)) :
    execFrom x vs (c1 ++ c2) = execFrom x (execFrom x vs c1) c2 :=
  List.foldl_append

lemma execFrom_length {ι R : Type*} [Ring R] (x : ι → R) (vs : List R)
    (code : List (Instr ι)) :
    (execFrom x vs code).length = vs.length + code.length := by
  induction code generalizing vs with
  | nil => simp [execFrom]
  | cons ins rest ih =>
    change (execFrom x (stepExec x vs ins) rest).length = vs.length + (rest.length + 1)
    rw [ih]
    simp [stepExec]
    omega

lemma exec_length {ι R : Type*} [Ring R] (x : ι → R) (code : List (Instr ι)) :
    (exec x code).length = code.length := by
  simpa [exec] using execFrom_length x [] code

lemma getD_append_left {α : Type*} (l1 l2 : List α) (s : ℕ) (d : α) (hs : s < l1.length) :
    (l1 ++ l2).getD s d = l1.getD s d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hs]

lemma getD_append_right {α : Type*} (l1 l2 : List α) (s : ℕ) (d : α) :
    (l1 ++ l2).getD (l1.length + s) d = l2.getD s d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right l1.length s)]

lemma execFrom_exists_append {ι R : Type*} [Ring R] (x : ι → R) (vs : List R)
    (code : List (Instr ι)) :
    ∃ ws, execFrom x vs code = vs ++ ws := by
  induction code generalizing vs with
  | nil => exact ⟨[], by simp [execFrom]⟩
  | cons ins rest ih =>
    rcases ih (stepExec x vs ins) with ⟨ws, hws⟩
    refine ⟨[StraightLineProgram.ArithOp.eval ins.op
      (StraightLineProgram.operandValue x vs ins.lhs)
      (StraightLineProgram.operandValue x vs ins.rhs)] ++ ws, ?_⟩
    change execFrom x (stepExec x vs ins) rest = _
    rw [hws]
    simp [stepExec, List.append_assoc]

lemma operandOK_mono {ι : Type*} {t1 t2 : ℕ} (h : t1 ≤ t2) {op : Operand ι}
    (hok : StraightLineProgram.OperandOK t1 op) :
    StraightLineProgram.OperandOK t2 op := by
  cases op with
  | inl _ => trivial
  | inr s => exact lt_of_lt_of_le hok h

lemma operandValue_append_left {ι R : Type*} [Ring R] (x : ι → R) (vs ws : List R)
    (op : Operand ι) (hok : StraightLineProgram.OperandOK vs.length op) :
    StraightLineProgram.operandValue x (vs ++ ws) op =
      StraightLineProgram.operandValue x vs op := by
  cases op with
  | inl _ => rfl
  | inr s =>
    exact getD_append_left vs ws s 0 hok

/-- Prefix well-formedness of an instruction list. -/
def CodeWF {ι : Type*} (code : List (Instr ι)) : Prop :=
  ∀ t : Fin code.length,
    StraightLineProgram.OperandOK t (code.get t).lhs ∧
    StraightLineProgram.OperandOK t (code.get t).rhs

/-- Shift an operand from a subprogram into a larger instruction list starting at `base`. -/
def shiftOp {ι ι' : Type*} (base : ℕ) (wire : ι' → Operand ι) : Operand ι' → Operand ι
  | Sum.inl i' => wire i'
  | Sum.inr s => Sum.inr (base + s)

/-- Shift an instruction from a subprogram into a larger instruction list starting at `base`. -/
def shiftInstr {ι ι' : Type*} (base : ℕ) (wire : ι' → Operand ι) (ins : Instr ι') : Instr ι :=
  ⟨ins.op, shiftOp base wire ins.lhs, shiftOp base wire ins.rhs⟩

lemma operandOK_shiftOp {ι ι' : Type*} {base u : ℕ} {wire : ι' → Operand ι}
    (hwire : ∀ i', StraightLineProgram.OperandOK base (wire i'))
    {op : Operand ι'} (hok : StraightLineProgram.OperandOK u op) :
    StraightLineProgram.OperandOK (base + u) (shiftOp base wire op) := by
  cases op with
  | inl i' => exact operandOK_mono (Nat.le_add_right base u) (hwire i')
  | inr s => exact Nat.add_lt_add_left hok base

lemma codeWF_append_shift {ι ι' : Type*} (code : List (Instr ι)) (code' : List (Instr ι'))
    (wire : ι' → Operand ι)
    (h1 : CodeWF code) (h2 : CodeWF code')
    (hwire : ∀ i', StraightLineProgram.OperandOK code.length (wire i')) :
    CodeWF (code ++ code'.map (shiftInstr code.length wire)) := by
  intro t
  have hlen : (code ++ code'.map (shiftInstr code.length wire)).length =
      code.length + code'.length := by simp
  by_cases hlt : t.val < code.length
  · have hget : (code ++ code'.map (shiftInstr code.length wire)).get t =
        code.get ⟨t.val, hlt⟩ := by
      simp [List.getElem_append_left hlt]
    rw [hget]
    exact h1 ⟨t.val, hlt⟩
  · have hge : code.length ≤ t.val := Nat.le_of_not_lt hlt
    have hu : t.val - code.length < code'.length := by omega
    have hget : (code ++ code'.map (shiftInstr code.length wire)).get t =
        shiftInstr code.length wire (code'.get ⟨t.val - code.length, hu⟩) := by
      simp [List.getElem_append_right hge]
    rw [hget]
    have h2u := h2 ⟨t.val - code.length, hu⟩
    have hadd : code.length + (t.val - code.length) = t.val := by omega
    constructor
    · exact operandOK_mono (by omega : code.length + (t.val - code.length) ≤ t.val)
        (operandOK_shiftOp hwire h2u.1)
    · exact operandOK_mono (by omega : code.length + (t.val - code.length) ≤ t.val)
        (operandOK_shiftOp hwire h2u.2)

lemma operandValue_shiftOp {ι ι' R : Type*} [Ring R] (x : ι → R) (vs ws : List R)
    (wire : ι' → Operand ι)
    (hwire : ∀ i', StraightLineProgram.OperandOK vs.length (wire i'))
    (op : Operand ι') :
    StraightLineProgram.operandValue x (vs ++ ws) (shiftOp vs.length wire op) =
      StraightLineProgram.operandValue (fun i' => StraightLineProgram.operandValue x vs (wire i'))
        ws op := by
  cases op with
  | inl i' =>
    exact operandValue_append_left x vs ws (wire i') (hwire i')
  | inr s =>
    exact getD_append_right vs ws s 0

lemma execFrom_shift {ι ι' R : Type*} [Ring R] (x : ι → R) (vs ws : List R)
    (wire : ι' → Operand ι)
    (hwire : ∀ i', StraightLineProgram.OperandOK vs.length (wire i'))
    (code' : List (Instr ι')) :
    execFrom x (vs ++ ws) (code'.map (shiftInstr vs.length wire)) =
      vs ++ execFrom (fun i' => StraightLineProgram.operandValue x vs (wire i')) ws code' := by
  induction code' generalizing ws with
  | nil => simp [execFrom]
  | cons ins rest ih =>
    simp only [List.map_cons, execFrom, List.foldl_cons]
    have hl := operandValue_shiftOp x vs ws wire hwire ins.lhs
    have hr := operandValue_shiftOp x vs ws wire hwire ins.rhs
    have hstep : stepExec x (vs ++ ws) (shiftInstr vs.length wire ins) =
        vs ++ stepExec (fun i' => StraightLineProgram.operandValue x vs (wire i')) ws ins := by
      simp only [stepExec, shiftInstr, hl, hr, List.append_assoc]
    rw [hstep]
    exact ih _

lemma exec_append_shift {ι ι' R : Type*} [Ring R] (x : ι → R)
    (code : List (Instr ι)) (code' : List (Instr ι'))
    (wire : ι' → Operand ι)
    (hwire : ∀ i', StraightLineProgram.OperandOK code.length (wire i')) :
    exec x (code ++ code'.map (shiftInstr code.length wire)) =
      exec x code ++
        exec (fun i' => StraightLineProgram.operandValue x (exec x code) (wire i')) code' := by
  unfold exec
  rw [execFrom_append]
  have hlen : (execFrom x [] code).length = code.length := exec_length x code
  have hwire' : ∀ i', StraightLineProgram.OperandOK (execFrom x [] code).length (wire i') := by
    rw [hlen]; exact hwire
  have h := execFrom_shift x (execFrom x [] code) [] wire hwire' code'
  rw [hlen] at h
  simpa using h

/-- Entrywise addition or subtraction of `m × m` matrices. -/
def entrywiseProg (op : ArithOp) (m : ℕ) :
    StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m) where
  instrs := (List.finRange (m * m)).map fun k =>
    let ij := finProdFinEquiv.symm k
    ⟨op, Sum.inl (Sum.inl ij), Sum.inl (Sum.inr ij)⟩
  out := fun ij => Sum.inr (finProdFinEquiv ij).val

lemma entrywiseProg_opCount (op : ArithOp) (m : ℕ) :
    (entrywiseProg op m).opCount = m * m := by
  simp [StraightLineProgram.opCount, entrywiseProg]

lemma entrywiseProg_wellFormed (op : ArithOp) (m : ℕ) :
    (entrywiseProg op m).WellFormed := by
  constructor
  · intro t
    have hmem : (entrywiseProg op m).instrs.get t ∈ (entrywiseProg op m).instrs :=
      List.get_mem _ _
    simp only [entrywiseProg, List.mem_map] at hmem
    rcases hmem with ⟨k, _, hk⟩
    dsimp only [entrywiseProg]
    rw [← hk]
    exact ⟨trivial, trivial⟩
  · intro ij
    change (finProdFinEquiv ij).val < (entrywiseProg op m).instrs.length
    have hlen : (entrywiseProg op m).instrs.length = m * m := by simp [entrywiseProg]
    rw [hlen]
    exact (finProdFinEquiv ij).isLt

lemma execFrom_pure_inputs {ι R : Type*} [Ring R] (x : ι → R) (vs : List R)
    (code : List (Instr ι))
    (hpure : ∀ ins ∈ code, (∃ i, ins.lhs = Sum.inl i) ∧ (∃ j, ins.rhs = Sum.inl j)) :
    execFrom x vs code =
      vs ++ code.map (fun ins => StraightLineProgram.ArithOp.eval ins.op
        (StraightLineProgram.operandValue x [] ins.lhs)
        (StraightLineProgram.operandValue x [] ins.rhs)) := by
  induction code generalizing vs with
  | nil => simp [execFrom]
  | cons ins rest ih =>
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hpure ins (List.mem_cons_self ..)
    have hstep : stepExec x vs ins =
        vs ++ [StraightLineProgram.ArithOp.eval ins.op
          (StraightLineProgram.operandValue x [] ins.lhs)
          (StraightLineProgram.operandValue x [] ins.rhs)] := by
      simp [stepExec, hi, hj, StraightLineProgram.operandValue]
    change execFrom x (stepExec x vs ins) rest = _
    rw [hstep, ih (vs ++ _) (fun a ha => hpure a (List.mem_cons_of_mem _ ha))]
    simp [List.append_assoc]

lemma entrywiseProg_eval {R : Type*} [Ring R] (op : ArithOp) (m : ℕ)
    (A B : _root_.Matrix (Fin m) (Fin m) R) (ij : Fin m × Fin m) :
    (entrywiseProg op m).eval (productInputs A B) ij =
      StraightLineProgram.ArithOp.eval op (A ij.1 ij.2) (B ij.1 ij.2) := by
  unfold StraightLineProgram.eval
  rw [results_eq_exec]
  have hpure : ∀ ins ∈ (entrywiseProg op m).instrs,
      (∃ i, ins.lhs = Sum.inl i) ∧ (∃ j, ins.rhs = Sum.inl j) := by
    intro ins hins
    simp only [entrywiseProg, List.mem_map] at hins
    rcases hins with ⟨k, _, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hex := execFrom_pure_inputs (productInputs A B) [] (entrywiseProg op m).instrs hpure
  simp only [List.nil_append] at hex
  change StraightLineProgram.operandValue (productInputs A B)
    (execFrom (productInputs A B) [] (entrywiseProg op m).instrs) ((entrywiseProg op m).out ij) = _
  rw [hex]
  simp only [entrywiseProg, StraightLineProgram.operandValue, List.map_map,
    List.getD_eq_getElem?_getD]
  have hlt : (finProdFinEquiv ij).val < (List.finRange (m * m)).length := by
    rw [List.length_finRange]; exact (finProdFinEquiv ij).isLt
  rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
  simp only [List.getElem_finRange, Option.map_some, Option.getD_some,
    Function.comp_apply, productInputs]
  have hcast : Fin.cast (List.length_finRange) ⟨(finProdFinEquiv ij).val, hlt⟩ = finProdFinEquiv ij :=
    Fin.ext rfl
  rw [hcast, Equiv.symm_apply_apply]

/-- 1 × 1 matrix multiplication program using 1 multiplication. -/
def mul1Prog : StraightLineProgram ((Fin 1 × Fin 1) ⊕ (Fin 1 × Fin 1)) (Fin 1 × Fin 1) where
  instrs := [⟨.mul, Sum.inl (Sum.inl (0, 0)), Sum.inl (Sum.inr (0, 0))⟩]
  out := fun _ => Sum.inr 0

lemma mul1Prog_opCount : mul1Prog.opCount = 1 := rfl

lemma mul1Prog_computes : ComputesProduct 1 mul1Prog := by
  constructor
  · constructor
    · intro t
      fin_cases t
      simp [mul1Prog, StraightLineProgram.OperandOK]
    · intro o
      simp [mul1Prog, StraightLineProgram.OperandOK]
  · intro R _ A B
    funext ⟨i, j⟩
    fin_cases i; fin_cases j
    simp [mul1Prog, StraightLineProgram.eval, StraightLineProgram.results,
      StraightLineProgram.operandValue, StraightLineProgram.ArithOp.eval,
      productInputs, Matrix.mul_apply]

/-- View a `(2 * m) × (2 * m)` matrix as a `2 × 2` block matrix of `m × m` matrices. -/
def toBlock {R : Type*} {m : ℕ} (M : _root_.Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    _root_.Matrix (Fin 2) (Fin 2) (_root_.Matrix (Fin m) (Fin m) R) :=
  fun a b i j => M (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j))

lemma toBlock_mul {R : Type*} [Ring R] {m : ℕ}
    (A B : _root_.Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    toBlock (A * B) = toBlock A * toBlock B := by
  ext a b i j
  simp only [toBlock, Matrix.mul_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

/-- Wire table for the inputs of a `(2 * m) × (2 * m)` matrix product, grouped into `2 × 2` blocks. -/
def blockInputWire (m : ℕ) :
    ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) →
      (Fin m × Fin m → Operand ((Fin (2 * m) × Fin (2 * m)) ⊕ (Fin (2 * m) × Fin (2 * m))))
  | Sum.inl (a, b) => fun ij =>
      Sum.inl (Sum.inl (finProdFinEquiv (a, ij.1), finProdFinEquiv (b, ij.2)))
  | Sum.inr (a, b) => fun ij =>
      Sum.inl (Sum.inr (finProdFinEquiv (a, ij.1), finProdFinEquiv (b, ij.2)))

/-- Look up the wire table of a block operand (input block or previously computed block). -/
def lookupMat (m : ℕ)
    (mats : List (Fin m × Fin m →
      Operand ((Fin (2 * m) × Fin (2 * m)) ⊕ (Fin (2 * m) × Fin (2 * m))))) :
    Operand ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) →
      (Fin m × Fin m → Operand ((Fin (2 * m) × Fin (2 * m)) ⊕ (Fin (2 * m) × Fin (2 * m))))
  | Sum.inl inp => blockInputWire m inp
  | Sum.inr s =>
      if h : s < mats.length then mats[s]
      else fun ij => Sum.inl (Sum.inl (finProdFinEquiv (0, ij.1), finProdFinEquiv (0, ij.2)))

/-- Subprogram used to expand a single `2 × 2` block instruction over `m × m` matrices. -/
def blockSubprog (m : ℕ)
    (πm : StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m)) :
    ArithOp → StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m)
  | .add => entrywiseProg .add m
  | .sub => entrywiseProg .sub m
  | .mul => πm

/-- State while compiling a `2 × 2` block program into a scalar `(2 * m) × (2 * m)` program. -/
structure CompileState (m : ℕ) where
  code : List (Instr ((Fin (2 * m) × Fin (2 * m)) ⊕ (Fin (2 * m) × Fin (2 * m))))
  mats : List (Fin m × Fin m →
    Operand ((Fin (2 * m) × Fin (2 * m)) ⊕ (Fin (2 * m) × Fin (2 * m))))

/-- Compile one `2 × 2` block instruction into scalar instructions. -/
def compileStep (m : ℕ)
    (πm : StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m))
    (st : CompileState m)
    (ins : Instr ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))) : CompileState m :=
  let wire := Sum.elim (lookupMat m st.mats ins.lhs) (lookupMat m st.mats ins.rhs)
  let sub := blockSubprog m πm ins.op
  { code := st.code ++ sub.instrs.map (shiftInstr st.code.length wire)
    mats := st.mats ++ [fun ij => shiftOp st.code.length wire (sub.out ij)] }

/-- Compile a `2 × 2` matrix product program over an `m × m` matrix product program. -/
def expandProg (m : ℕ)
    (π2 : StraightLineProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Fin 2 × Fin 2))
    (πm : StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m)) :
    StraightLineProgram ((Fin (2 * m) × Fin (2 * m)) ⊕ (Fin (2 * m) × Fin (2 * m)))
      (Fin (2 * m) × Fin (2 * m)) :=
  let finalSt := π2.instrs.foldl (compileStep m πm) ⟨[], []⟩
  { instrs := finalSt.code
    out := fun rc =>
      let ai := finProdFinEquiv.symm rc.1
      let bj := finProdFinEquiv.symm rc.2
      lookupMat m finalSt.mats (π2.out (ai.1, bj.1)) (ai.2, bj.2) }

/-- Invariant maintained by `compileStep` after processing a prefix `done` of `π2.instrs`. -/
def CompileInv (m : ℕ)
    (πm : StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m))
    (done : List (Instr ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))))
    (st : CompileState m) : Prop :=
  CodeWF st.code ∧
  st.mats.length = done.length ∧
  (∀ (s : ℕ) (hs : s < st.mats.length) (ij : Fin m × Fin m),
    StraightLineProgram.OperandOK st.code.length (st.mats[s] ij)) ∧
  st.code.length =
    (done.filter (fun ins => decide (ins.op = ArithOp.mul))).length * πm.opCount +
    (done.filter (fun ins => decide (ins.op ≠ ArithOp.mul))).length * (m * m) ∧
  ∀ (R : Type) [Ring R] (A B : _root_.Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (s : ℕ) (hs : s < st.mats.length) (i j : Fin m),
    StraightLineProgram.operandValue (productInputs A B)
        (exec (productInputs A B) st.code) (st.mats[s] (i, j)) =
      ((exec (productInputs (toBlock A) (toBlock B)) done).getD s 0) i j

lemma lookupMat_operandOK {m : ℕ} {πm} {done} {st : CompileState m}
    (hinv : CompileInv m πm done st)
    {op : Operand ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))}
    (hok : StraightLineProgram.OperandOK done.length op) (ij : Fin m × Fin m) :
    StraightLineProgram.OperandOK st.code.length (lookupMat m st.mats op ij) := by
  cases op with
  | inl inp =>
    cases inp with
    | inl ab => rcases ab with ⟨a, b⟩; simp [lookupMat, blockInputWire, StraightLineProgram.OperandOK]
    | inr ab => rcases ab with ⟨a, b⟩; simp [lookupMat, blockInputWire, StraightLineProgram.OperandOK]
  | inr s =>
    have hs : s < st.mats.length := by rw [hinv.2.1]; exact hok
    simp only [lookupMat, dif_pos hs]
    exact hinv.2.2.1 s hs ij

lemma lookupMat_eval {m : ℕ} {πm} {done} {st : CompileState m}
    (hinv : CompileInv m πm done st)
    {op : Operand ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))}
    (hok : StraightLineProgram.OperandOK done.length op)
    (R : Type) [Ring R] (A B : _root_.Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (i j : Fin m) :
    StraightLineProgram.operandValue (productInputs A B)
        (exec (productInputs A B) st.code) (lookupMat m st.mats op (i, j)) =
      (StraightLineProgram.operandValue (productInputs (toBlock A) (toBlock B))
        (exec (productInputs (toBlock A) (toBlock B)) done) op) i j := by
  cases op with
  | inl inp =>
    cases inp with
    | inl ab =>
      rcases ab with ⟨a, b⟩
      simp [lookupMat, blockInputWire, StraightLineProgram.operandValue, productInputs, toBlock]
    | inr ab =>
      rcases ab with ⟨a, b⟩
      simp [lookupMat, blockInputWire, StraightLineProgram.operandValue, productInputs, toBlock]
  | inr s =>
    have hs : s < st.mats.length := by rw [hinv.2.1]; exact hok
    simp only [lookupMat, dif_pos hs, StraightLineProgram.operandValue]
    exact hinv.2.2.2.2 R A B s hs i j

lemma compileStep_preserves {m : ℕ}
    {πm : StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m)}
    (hπm : ComputesProduct m πm)
    {done : List (Instr ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)))}
    {st : CompileState m}
    (hinv : CompileInv m πm done st)
    (ins : Instr ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)))
    (hlhs : StraightLineProgram.OperandOK done.length ins.lhs)
    (hrhs : StraightLineProgram.OperandOK done.length ins.rhs) :
    CompileInv m πm (done ++ [ins]) (compileStep m πm st ins) := by
  set wire := Sum.elim (lookupMat m st.mats ins.lhs) (lookupMat m st.mats ins.rhs)
  set sub := blockSubprog m πm ins.op
  have hwire : ∀ k, StraightLineProgram.OperandOK st.code.length (wire k) := by
    intro k
    cases k with
    | inl ij => exact lookupMat_operandOK hinv hlhs ij
    | inr ij => exact lookupMat_operandOK hinv hrhs ij
  have hsubWF : sub.WellFormed := by
    dsimp only [sub, blockSubprog]
    cases ins.op with
    | add => exact entrywiseProg_wellFormed .add m
    | sub => exact entrywiseProg_wellFormed .sub m
    | mul => exact hπm.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- CodeWF
    exact codeWF_append_shift st.code sub.instrs wire hinv.1 hsubWF.1 hwire
  · -- mats.length
    simp [compileStep, hinv.2.1]
  · -- OperandOK for all mats
    intro s hs ij
    have hlen_code : (compileStep m πm st ins).code.length = st.code.length + sub.instrs.length := by
      simp [compileStep, sub]
    rw [hlen_code]
    dsimp only [compileStep] at hs ⊢
    by_cases hlt : s < st.mats.length
    · rw [List.getElem_append_left hlt]
      exact operandOK_mono (Nat.le_add_right _ _) (hinv.2.2.1 s hlt ij)
    · have hs_len : s < st.mats.length + 1 := by simpa using hs
      have hs_eq : s = st.mats.length := by omega
      subst hs_eq
      have hlast : (st.mats ++ [fun ij => shiftOp st.code.length wire (sub.out ij)])[st.mats.length]'(by simp) =
          fun ij => shiftOp st.code.length wire (sub.out ij) := by simp
      rw [hlast]
      exact operandOK_shiftOp hwire (hsubWF.2 ij)
  · -- opCount / code length
    have hlen_code : (compileStep m πm st ins).code.length = st.code.length + sub.instrs.length := by
      simp [compileStep, sub]
    rw [hlen_code, hinv.2.2.2.1]
    simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    cases hop : ins.op with
    | add =>
      have hsub_len : sub.instrs.length = m * m := by
        simpa [sub, hop, blockSubprog, StraightLineProgram.opCount] using entrywiseProg_opCount .add m
      simp [hsub_len]; ring
    | sub =>
      have hsub_len : sub.instrs.length = m * m := by
        simpa [sub, hop, blockSubprog, StraightLineProgram.opCount] using entrywiseProg_opCount .sub m
      simp [hsub_len]; ring
    | mul =>
      have hsub_len : sub.instrs.length = πm.opCount := by
        simp [sub, hop, blockSubprog, StraightLineProgram.opCount]
      simp [hsub_len]; ring
  · -- evaluation invariant
    intro R _ A B s hs i j
    set x := productInputs A B
    set xB := productInputs (toBlock A) (toBlock B)
    set vs := exec x st.code
    set M1 : _root_.Matrix (Fin m) (Fin m) R :=
      StraightLineProgram.operandValue xB (exec xB done) ins.lhs
    set M2 : _root_.Matrix (Fin m) (Fin m) R :=
      StraightLineProgram.operandValue xB (exec xB done) ins.rhs
    have hx' : (fun k => StraightLineProgram.operandValue x vs (wire k)) = productInputs M1 M2 := by
      funext k
      cases k with
      | inl ij =>
        exact lookupMat_eval hinv hlhs R A B ij.1 ij.2
      | inr ij =>
        exact lookupMat_eval hinv hrhs R A B ij.1 ij.2
    have hex_new : exec x (compileStep m πm st ins).code =
        vs ++ exec (productInputs M1 M2) sub.instrs := by
      have h := exec_append_shift x st.code sub.instrs wire hwire
      simpa [compileStep, sub, wire, vs, hx'] using h
    have hexB_new : exec xB (done ++ [ins]) =
        exec xB done ++ [StraightLineProgram.ArithOp.eval ins.op M1 M2] := by
      simp [exec, execFrom, stepExec, M1, M2]
    rw [hex_new, hexB_new]
    dsimp only [compileStep] at hs ⊢
    by_cases hlt : s < st.mats.length
    · rw [List.getElem_append_left hlt]
      have hok_old : StraightLineProgram.OperandOK vs.length (st.mats[s] (i, j)) := by
        rw [exec_length]; exact hinv.2.2.1 s hlt (i, j)
      rw [operandValue_append_left x vs _ _ hok_old]
      have hlt_done : s < (exec xB done).length := by
        rw [exec_length, ← hinv.2.1]; exact hlt
      rw [getD_append_left _ _ s 0 hlt_done]
      exact hinv.2.2.2.2 R A B s hlt i j
    · have hs_len : s < st.mats.length + 1 := by simpa using hs
      have hs_eq : s = st.mats.length := by omega
      subst hs_eq
      have hlast : (st.mats ++ [fun ij => shiftOp st.code.length wire (sub.out ij)])[st.mats.length]'(by simp) =
          fun ij => shiftOp st.code.length wire (sub.out ij) := by simp
      rw [hlast]
      have hlen_vs : vs.length = st.code.length := exec_length x st.code
      have hwire_vs : ∀ k, StraightLineProgram.OperandOK vs.length (wire k) := by
        rw [hlen_vs]; exact hwire
      have hval := operandValue_shiftOp x vs (exec (productInputs M1 M2) sub.instrs)
        wire hwire_vs (sub.out (i, j))
      rw [hlen_vs, hx'] at hval
      rw [hval]
      have heval : StraightLineProgram.operandValue (productInputs M1 M2)
          (exec (productInputs M1 M2) sub.instrs) (sub.out (i, j)) =
          sub.eval (productInputs M1 M2) (i, j) := rfl
      rw [heval]
      have hsub_eval : sub.eval (productInputs M1 M2) (i, j) =
          (StraightLineProgram.ArithOp.eval ins.op M1 M2) i j := by
        cases hop : ins.op with
        | add =>
          simpa [sub, hop, blockSubprog, StraightLineProgram.ArithOp.eval] using
            entrywiseProg_eval .add m M1 M2 (i, j)
        | sub =>
          simpa [sub, hop, blockSubprog, StraightLineProgram.ArithOp.eval] using
            entrywiseProg_eval .sub m M1 M2 (i, j)
        | mul =>
          have hmul := congrFun (hπm.2 R M1 M2) (i, j)
          simpa [sub, hop, blockSubprog, StraightLineProgram.ArithOp.eval] using hmul
      rw [hsub_eval]
      have hlen_done : (exec xB done).length = st.mats.length := by
        rw [exec_length, hinv.2.1]
      rw [← hlen_done]
      have hgd := getD_append_right (exec xB done)
        [StraightLineProgram.ArithOp.eval ins.op M1 M2] 0 0
      simp only [add_zero, List.getD_cons_zero] at hgd
      rw [hgd]

lemma compile_foldl_inv {m : ℕ}
    {πm : StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m)}
    (hπm : ComputesProduct m πm)
    (done rest : List (Instr ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))))
    (st : CompileState m)
    (hinv : CompileInv m πm done st)
    (hwf : CodeWF (done ++ rest)) :
    CompileInv m πm (done ++ rest) (rest.foldl (compileStep m πm) st) := by
  induction rest generalizing done st with
  | nil => simpa using hinv
  | cons ins tail ih =>
    simp only [List.foldl_cons]
    have hidx : done.length < (done ++ ins :: tail).length := by simp
    have hins_wf := hwf ⟨done.length, hidx⟩
    have hget : (done ++ ins :: tail).get ⟨done.length, hidx⟩ = ins := by
      simp [List.getElem_append_right (le_refl _)]
    rw [hget] at hins_wf
    have hstep := compileStep_preserves hπm hinv ins hins_wf.1 hins_wf.2
    have hassoc : done ++ ins :: tail = (done ++ [ins]) ++ tail := by simp
    rw [hassoc] at hwf ⊢
    exact ih (done ++ [ins]) (compileStep m πm st ins) hstep hwf

lemma expandProg_spec (m : ℕ)
    (π2 : StraightLineProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Fin 2 × Fin 2))
    (hπ2 : ComputesProduct 2 π2)
    (πm : StraightLineProgram ((Fin m × Fin m) ⊕ (Fin m × Fin m)) (Fin m × Fin m))
    (hπm : ComputesProduct m πm) :
    ComputesProduct (2 * m) (expandProg m π2 πm) ∧
    (expandProg m π2 πm).opCount = π2.mulCount * πm.opCount + π2.addSubCount * (m * m) := by
  have hinit : CompileInv m πm [] ⟨[], []⟩ := by
    refine ⟨?_, rfl, ?_, by simp, ?_⟩
    · intro t; exact Fin.elim0 t
    · intro s hs; simp at hs
    · intro _ _ _ _ s hs; simp at hs
  have hfinal : CompileInv m πm π2.instrs (π2.instrs.foldl (compileStep m πm) ⟨[], []⟩) := by
    simpa using compile_foldl_inv hπm [] π2.instrs ⟨[], []⟩ hinit hπ2.1.1
  set finalSt := π2.instrs.foldl (compileStep m πm) ⟨[], []⟩
  refine ⟨⟨⟨hfinal.1, ?_⟩, ?_⟩, hfinal.2.2.2.1⟩
  · intro rc
    exact lookupMat_operandOK hfinal (hπ2.1.2 _) _
  · intro R _ A B
    funext ⟨r, c⟩
    set ai := finProdFinEquiv.symm r
    set bj := finProdFinEquiv.symm c
    have hev := lookupMat_eval hfinal (hπ2.1.2 (ai.1, bj.1)) R A B ai.2 bj.2
    have h2 := congrFun (hπ2.2 (_root_.Matrix (Fin m) (Fin m) R) (toBlock A) (toBlock B)) (ai.1, bj.1)
    have h2' : (StraightLineProgram.operandValue (productInputs (toBlock A) (toBlock B))
        (exec (productInputs (toBlock A) (toBlock B)) π2.instrs) (π2.out (ai.1, bj.1))) =
        (toBlock A * toBlock B) ai.1 bj.1 := h2
    have hres : (expandProg m π2 πm).eval (productInputs A B) (r, c) =
        ((toBlock A * toBlock B) ai.1 bj.1) ai.2 bj.2 := by
      change StraightLineProgram.operandValue (productInputs A B)
        (exec (productInputs A B) finalSt.code)
        (lookupMat m finalSt.mats (π2.out (ai.1, bj.1)) (ai.2, bj.2)) = _
      rw [hev, h2']
    rw [hres, ← toBlock_mul]
    show (A * B) (finProdFinEquiv (ai.1, ai.2)) (finProdFinEquiv (bj.1, bj.2)) = (A * B) r c
    rw [show (ai.1, ai.2) = finProdFinEquiv.symm r from Prod.eta ai,
        show (bj.1, bj.2) = finProdFinEquiv.symm c from Prod.eta bj,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Recursive Strassen program for `2^k × 2^k` matrices. -/
lemma exists_pow2_prog
    (π2 : StraightLineProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Fin 2 × Fin 2))
    (hπ2 : ComputesProduct 2 π2) (hmul : π2.mulCount = 7) (hadd : π2.addSubCount = 18) :
    ∀ k : ℕ, ∃ π : StraightLineProgram
        ((Fin (2 ^ k) × Fin (2 ^ k)) ⊕ (Fin (2 ^ k) × Fin (2 ^ k)))
        (Fin (2 ^ k) × Fin (2 ^ k)),
      ComputesProduct (2 ^ k) π ∧ π.opCount + 6 * 4 ^ k = 7 * 7 ^ k := by
  intro k
  induction k with
  | zero =>
    refine ⟨mul1Prog, mul1Prog_computes, ?_⟩
    simp [mul1Prog_opCount]
  | succ k ih =>
    rcases ih with ⟨πm, hπm, hcnt⟩
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow]
    refine ⟨expandProg (2 ^ k) π2 πm, (expandProg_spec (2 ^ k) π2 hπ2 πm hπm).1, ?_⟩
    have hlen := (expandProg_spec (2 ^ k) π2 hπ2 πm hπm).2
    rw [hmul, hadd] at hlen
    have hsq : 2 ^ k * 2 ^ k = 4 ^ k := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    have h7 : 7 ^ (k + 1) = 7 * 7 ^ k := by ring
    rw [hlen, hsq, h4, h7]
    omega

/-- Zero-pad an `n × n` matrix to size `N × N` (for `n ≤ N`). -/
def padMatrix {R : Type*} [Zero R] {n N : ℕ}
    (A : _root_.Matrix (Fin n) (Fin n) R) : _root_.Matrix (Fin N) (Fin N) R :=
  fun i j => if h : i.val < n ∧ j.val < n then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else 0

lemma padMatrix_mul {R : Type*} [Ring R] {n N : ℕ} (hn : n ≤ N)
    (A B : _root_.Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (padMatrix (N := N) A * padMatrix (N := N) B)
        ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ =
      (A * B) i j := by
  simp only [Matrix.mul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N => r.val < n)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.val < n),
      padMatrix (N := N) A ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ r *
      padMatrix (N := N) B r ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hrn : ¬ r.val < n := (Finset.mem_filter.mp hr).2
    simp [padMatrix, hrn]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (r : Fin n) _ => (⟨r.val, lt_of_lt_of_le r.isLt hn⟩ : Fin N))
    ?_ ?_ ?_ ?_
  · intro r _; simp [r.isLt]
  · intro r1 _ r2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro r hr
    have hrn : r.val < n := (Finset.mem_filter.mp hr).2
    exact ⟨⟨r.val, hrn⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro r _; simp [padMatrix, i.isLt, j.isLt, r.isLt]

/-- Padding wire mapping `(Fin N × Fin N) ⊕ (Fin N × Fin N)` inputs to
    `(Fin n × Fin n) ⊕ (Fin n × Fin n)` with index `0` reserved for `A[0,0] - A[0,0] = 0`. -/
def padWire {n N : ℕ} :
    ((Fin N × Fin N) ⊕ (Fin N × Fin N)) →
      Operand ((Fin n × Fin n) ⊕ (Fin n × Fin n))
  | Sum.inl (i, j) =>
      if h : i.val < n ∧ j.val < n then Sum.inl (Sum.inl (⟨i.val, h.1⟩, ⟨j.val, h.2⟩))
      else Sum.inr 0
  | Sum.inr (i, j) =>
      if h : i.val < n ∧ j.val < n then Sum.inl (Sum.inr (⟨i.val, h.1⟩, ⟨j.val, h.2⟩))
      else Sum.inr 0

/-- Pad an `N × N` matrix product program down to an `n × n` matrix product program
    (for `1 ≤ n ≤ N`). -/
def padProg {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (πN : StraightLineProgram ((Fin N × Fin N) ⊕ (Fin N × Fin N)) (Fin N × Fin N)) :
    StraightLineProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (Fin n × Fin n) :=
  let zeroInstr : Instr ((Fin n × Fin n) ⊕ (Fin n × Fin n)) :=
    ⟨.sub, Sum.inl (Sum.inl (⟨0, hn1⟩, ⟨0, hn1⟩)), Sum.inl (Sum.inl (⟨0, hn1⟩, ⟨0, hn1⟩))⟩
  { instrs := [zeroInstr] ++ πN.instrs.map (shiftInstr 1 (padWire (n := n) (N := N)))
    out := fun ij => shiftOp 1 (padWire (n := n) (N := N))
      (πN.out (⟨ij.1.val, lt_of_lt_of_le ij.1.isLt hnN⟩,
               ⟨ij.2.val, lt_of_lt_of_le ij.2.isLt hnN⟩)) }

lemma padProg_spec {n N : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (πN : StraightLineProgram ((Fin N × Fin N) ⊕ (Fin N × Fin N)) (Fin N × Fin N))
    (hπN : ComputesProduct N πN) :
    ComputesProduct n (padProg hn1 hnN πN) ∧
    (padProg hn1 hnN πN).opCount = 1 + πN.opCount := by
  set zeroInstr : Instr ((Fin n × Fin n) ⊕ (Fin n × Fin n)) :=
    ⟨.sub, Sum.inl (Sum.inl (⟨0, hn1⟩, ⟨0, hn1⟩)), Sum.inl (Sum.inl (⟨0, hn1⟩, ⟨0, hn1⟩))⟩
  have hwire : ∀ k, StraightLineProgram.OperandOK ([zeroInstr].length) (padWire (n := n) (N := N) k) := by
    intro k
    cases k with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      by_cases h : i.val < n ∧ j.val < n
      · simp [padWire, h, StraightLineProgram.OperandOK]
      · simp [padWire, h, StraightLineProgram.OperandOK]
    | inr ij =>
      rcases ij with ⟨i, j⟩
      by_cases h : i.val < n ∧ j.val < n
      · simp [padWire, h, StraightLineProgram.OperandOK]
      · simp [padWire, h, StraightLineProgram.OperandOK]
  have hwf0 : CodeWF [zeroInstr] := by
    intro t
    fin_cases t
    simp [zeroInstr, StraightLineProgram.OperandOK]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact codeWF_append_shift [zeroInstr] πN.instrs padWire hwf0 hπN.1.1 hwire
  · intro ij
    have hlen : (padProg hn1 hnN πN).instrs.length = [zeroInstr].length + πN.instrs.length := by
      simp [padProg, zeroInstr]; omega
    rw [hlen]
    exact operandOK_shiftOp hwire (hπN.1.2 _)
  · intro R _ A B
    funext ⟨i, j⟩
    set x := productInputs A B
    have hex0 : exec x [zeroInstr] = [0] := by
      simp [exec, execFrom, stepExec, zeroInstr, StraightLineProgram.operandValue,
        StraightLineProgram.ArithOp.eval]
    have hx' : (fun k => StraightLineProgram.operandValue x (exec x [zeroInstr])
        (padWire (n := n) (N := N) k)) =
        productInputs (padMatrix (N := N) A) (padMatrix (N := N) B) := by
      funext k
      cases k with
      | inl pq =>
        rcases pq with ⟨p, q⟩
        by_cases h : p.val < n ∧ q.val < n
        · simp [padWire, h, StraightLineProgram.operandValue, productInputs, padMatrix, x]
        · simp [padWire, h, hex0, StraightLineProgram.operandValue, productInputs, padMatrix]
      | inr pq =>
        rcases pq with ⟨p, q⟩
        by_cases h : p.val < n ∧ q.val < n
        · simp [padWire, h, StraightLineProgram.operandValue, productInputs, padMatrix, x]
        · simp [padWire, h, hex0, StraightLineProgram.operandValue, productInputs, padMatrix]
    have hex_pad : exec x (padProg hn1 hnN πN).instrs =
        [0] ++ exec (productInputs (padMatrix (N := N) A) (padMatrix (N := N) B)) πN.instrs := by
      have h := exec_append_shift x [zeroInstr] πN.instrs (padWire (n := n) (N := N)) hwire
      rw [hx', hex0] at h
      simpa [padProg, zeroInstr] using h
    have hwire_vs : ∀ k, StraightLineProgram.OperandOK ([0] : List R).length
        (padWire (n := n) (N := N) k) := hwire
    unfold StraightLineProgram.eval
    rw [results_eq_exec, hex_pad]
    have hval := operandValue_shiftOp x [0]
      (exec (productInputs (padMatrix (N := N) A) (padMatrix (N := N) B)) πN.instrs)
      (padWire (n := n) (N := N)) hwire_vs
      (πN.out (⟨i.val, lt_of_lt_of_le i.isLt hnN⟩, ⟨j.val, lt_of_lt_of_le j.isLt hnN⟩))
    have hx'' : (fun k => StraightLineProgram.operandValue x [0] (padWire (n := n) (N := N) k)) =
        productInputs (padMatrix (N := N) A) (padMatrix (N := N) B) := by
      simpa [hex0] using hx'
    rw [hx''] at hval
    have hval' : StraightLineProgram.operandValue x
        ([0] ++ exec (productInputs (padMatrix (N := N) A) (padMatrix (N := N) B)) πN.instrs)
        ((padProg hn1 hnN πN).out (i, j)) =
        πN.eval (productInputs (padMatrix (N := N) A) (padMatrix (N := N) B))
          (⟨i.val, lt_of_lt_of_le i.isLt hnN⟩, ⟨j.val, lt_of_lt_of_le j.isLt hnN⟩) := by
      simpa [padProg, StraightLineProgram.eval, results_eq_exec] using hval
    rw [hval']
    have hN := congrFun (hπN.2 R (padMatrix (N := N) A) (padMatrix (N := N) B))
      (⟨i.val, lt_of_lt_of_le i.isLt hnN⟩, ⟨j.val, lt_of_lt_of_le j.isLt hnN⟩)
    rw [hN]
    exact padMatrix_mul hnN A B i j
  · simp [padProg, StraightLineProgram.opCount]; omega

lemma exists_pow2_between (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℕ, n ≤ 2 ^ k ∧ 2 ^ k < 2 * n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact ⟨0, by norm_num, by norm_num⟩
    · rcases ih (by omega) with ⟨k, hle, hlt⟩
      by_cases h : m + 1 ≤ 2 ^ k
      · exact ⟨k, h, by omega⟩
      · refine ⟨k + 1, ?_, ?_⟩
        · have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        · have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega

lemma seven_pow_le_rpow (n k : ℕ) (hn : 1 ≤ n) (hlt : 2 ^ k < 2 * n) :
    (7 : ℝ) ^ k ≤ 7 * (n : ℝ) ^ Real.logb 2 7 := by
  have hlog_nonneg : 0 ≤ Real.logb 2 7 :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  have h2rpow : (2 : ℝ) ^ Real.logb 2 7 = 7 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have h7k : (7 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ Real.logb 2 7 := by
    calc (7 : ℝ) ^ k
        = ((2 : ℝ) ^ Real.logb 2 7) ^ k := by rw [h2rpow]
      _ = ((2 : ℝ) ^ Real.logb 2 7) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
      _ = (2 : ℝ) ^ (Real.logb 2 7 * (k : ℝ)) := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 7) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ (k : ℝ)) ^ Real.logb 2 7 := Real.rpow_mul (by norm_num) _ _
      _ = ((2 : ℝ) ^ k) ^ Real.logb 2 7 := by rw [Real.rpow_natCast]
  rw [h7k]
  have hle : ((2 : ℝ) ^ k) ≤ 2 * (n : ℝ) := by
    have hnat : (2 ^ k : ℕ) ≤ 2 * n := Nat.le_of_lt hlt
    exact_mod_cast hnat
  have hmono : ((2 : ℝ) ^ k) ^ Real.logb 2 7 ≤ (2 * (n : ℝ)) ^ Real.logb 2 7 :=
    Real.rpow_le_rpow (by positivity) hle hlog_nonneg
  have hmul : (2 * (n : ℝ)) ^ Real.logb 2 7 =
      (2 : ℝ) ^ Real.logb 2 7 * (n : ℝ) ^ Real.logb 2 7 :=
    Real.mul_rpow (by norm_num) (by positivity)
  rw [hmul, h2rpow] at hmono
  exact hmono

end Theorem61Proof

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ π : StraightLineProgram ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (Fin n × Fin n),
        ComputesProduct n π ∧ (π.opCount : ℝ) ≤ C * (n : ℝ) ^ Real.logb 2 7 := by
  rcases AHU.Matrix.lemma_6_4 with ⟨π2, hπ2, hmul, hadd⟩
  refine ⟨49, by norm_num, ?_⟩
  intro n hn
  rcases Theorem61Proof.exists_pow2_between n hn with ⟨k, hle, hlt⟩
  rcases Theorem61Proof.exists_pow2_prog π2 hπ2 hmul hadd k with ⟨πN, hπN, hcnt⟩
  refine ⟨Theorem61Proof.padProg hn hle πN,
    (Theorem61Proof.padProg_spec hn hle πN hπN).1, ?_⟩
  have hop : (Theorem61Proof.padProg hn hle πN).opCount = 1 + πN.opCount :=
    (Theorem61Proof.padProg_spec hn hle πN hπN).2
  have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  have hbound_nat : (Theorem61Proof.padProg hn hle πN).opCount ≤ 7 * 7 ^ k := by omega
  have hbound_real : ((Theorem61Proof.padProg hn hle πN).opCount : ℝ) ≤ 7 * (7 : ℝ) ^ k := by
    exact_mod_cast hbound_nat
  have hrpow := Theorem61Proof.seven_pow_le_rpow n k hn hlt
  linarith

