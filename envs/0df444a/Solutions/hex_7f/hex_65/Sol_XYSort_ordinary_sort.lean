-- Prove2me | solution 1 for XYSort.ordinary_sort
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T22:14:18.627388+00:00
-- url     : https://prove2.me/submissions/024fdb63-ebd0-4976-93ce-d20ee306307a

import Definitions.hex_20.hex_9f.Def_XYMatching
import Definitions.hex_97.hex_87.Def_XYRuntime
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Prod.Lex

open XYSort



namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

theorem radix_pos (m : ℕ) : 0 < radix P m := by
  unfold radix
  positivity

theorem survival_unit (t : ℕ) (s : State) :
    0 ≤ survival P X Y t s ∧ survival P X Y t s ≤ 1 := by
  induction t generalizing s with
  | zero => simp only [survival]; split <;> simp
  | succ t ih =>
    rw [survival]
    have hb : 0 < (radix P n : ℝ) := Nat.cast_pos.mpr (radix_pos P n)
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (ih _).1) hb.le, ?_⟩
    apply (div_le_iff₀ hb).mpr
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun (w : Fin (radix P n)) _ => (ih (step P X Y s w)).2))

theorem survival_mono (s : State) : Antitone (fun t => survival P X Y t s) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing s with
  | zero =>
    by_cases h : halted P s = true
    · have he : instruction P s = .halt := by
        unfold halted at h
        cases hx : instruction P s <;> simp [hx] at h ⊢
      have st : ∀ w, step P X Y s w = s := by intro w; simp [step, he]
      simp [survival, st, h]
    · simpa [survival, h] using (survival_unit P X Y 1 s).2
  | succ t ih =>
    conv_lhs => rw [survival]
    conv_rhs => rw [survival]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ih _)
      (Nat.cast_nonneg _)

theorem truncated_bound (a b t : ℕ) (stop : tailProb P X Y b = 0) :
    ∑ i ∈ Finset.range t, tailProb P X Y i ≤
      a + (b : ℝ) * tailProb P X Y a := by
  let f := tailProb P X Y
  have hm : Antitone f := survival_mono P X Y (start n)
  have hp : ∀ i, 0 ≤ f i := fun i => (survival_unit P X Y i _).1
  have ht : ∑ i ∈ Finset.range t, f i ≤ ∑ i ∈ Finset.range (a+b), f i := by
    rcases le_total t (a+b) with h|h
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => hp i)
    · apply le_of_eq
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro i _ hi
      have hbi : b ≤ i := by simp at hi; omega
      exact le_antisymm ((hm hbi).trans_eq stop) (hp i)
  apply ht.trans
  rw [Finset.sum_range_add]
  apply add_le_add
  · simpa [f, tailProb] using Finset.sum_le_sum (s := Finset.range a)
      (fun i _ => (survival_unit P X Y i (start n)).2)
  · simpa [f] using Finset.sum_le_sum (s := Finset.range b)
      (fun i _ => hm (Nat.le_add_right a i))

end XYSort

namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

theorem input_fits : n < radix P n := by
  apply Nat.lt_pow_of_log_lt (by decide : 1 < 2)
  have h : Nat.log 2 n ≤ Nat.log 2 (n+1) := Nat.log_mono_right (b := 2) (Nat.le_succ n)
  rw [Nat.succ_mul]
  omega

end XYSort


namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

noncomputable def runFrom (s : State) (tape : ℕ → Fin (radix P n)) : ℕ → State
  | 0 => s
  | t+1 => step P X Y (runFrom s tape t) (tape t)

theorem runFrom_add (s : State) (tape : ℕ → Fin (radix P n)) (a b : ℕ) :
    runFrom P X Y s tape (a+b) =
    runFrom P X Y (runFrom P X Y s tape a) (fun i => tape (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,runFrom,ih,runFrom]

theorem runFrom_one (s : State) (tape : ℕ → Fin (radix P n)) :
    runFrom P X Y s tape 1 = step P X Y s (tape 0) := rfl

theorem runFrom_start (tape : ℕ → Fin (radix P n)) (t : ℕ) :
    runFrom P X Y (start n) tape t = run P X Y tape t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,ih,run]

theorem runFrom_congr (s : State) (u v : ℕ → Fin (radix P n)) {t : ℕ}
    (h : ∀ k < t, u k = v k) :
    runFrom P X Y s u t = runFrom P X Y s v t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runFrom,runFrom,ih (fun k hk => h k (by omega)),h t (by omega)]

theorem runFrom_halted {s : State} (h : halted P s = true)
    (tape : ℕ → Fin (radix P n)) (t : ℕ) : runFrom P X Y s tape t = s := by
  have stop : instruction P s = .halt := by
    unfold halted at h
    cases hx : instruction P s <;> simp [hx] at h ⊢
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,ih]; simp [step,stop]

theorem run_halted (tape : ℕ → Fin (radix P n)) {t u : ℕ} (h : halted P (run P X Y tape t) = true)
    (le : t ≤ u) : run P X Y tape u = run P X Y tape t := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [← runFrom_start,runFrom_add,runFrom_start]
  exact runFrom_halted P X Y h _ _

end XYSort


namespace XYSort
open Finset

abbrev Words (P : Program) (n t : ℕ) := Fin t → Fin (radix P n)
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

def padWords {t : ℕ} (w : Words P n t) (i : ℕ) : Fin (radix P n) :=
  if h : i < t then w ⟨i,h⟩ else ⟨0,radix_pos P n⟩

noncomputable def terminal (s : State) {t : ℕ} (w : Words P n t) :=
  runFrom P X Y s (padWords P w) t

theorem terminal_cons (s : State) {t : ℕ} (a : Fin (radix P n)) (w : Words P n t) :
    terminal P X Y s ((Fin.consEquiv (fun _ : Fin (t+1) => Fin (radix P n))) (a,w)) =
      terminal P X Y (step P X Y s a) w := by
  let u : Words P n (t+1) := Fin.cons a w
  have ha : padWords P u 0 = a := by
    rw [padWords,dif_pos (by omega)]
    exact Fin.cons_zero _ _
  change runFrom P X Y s (padWords P u) (t+1) = _
  conv_lhs => arg 6; rw [Nat.add_comm]
  rw [runFrom_add,runFrom_one,ha]
  apply runFrom_congr
  intro i hi
  rw [Nat.add_comm 1 i,padWords,padWords,dif_pos (by omega),dif_pos hi]
  exact Fin.cons_succ _ _ ⟨i,hi⟩

noncomputable def unhalted (s : State) (t : ℕ) : Finset (Words P n t) :=
  univ.filter fun w => halted P (terminal P X Y s w) = false

private theorem count_unhalted (s : State) (t : ℕ) :
    ((unhalted P X Y s (t+1)).card : ℝ) =
      ∑ a, ((unhalted P X Y (step P X Y s a) t).card : ℝ) := by
  unfold unhalted
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin (radix P n))),
    Fintype.sum_prod_type]
  simp only [terminal_cons]

theorem survival_count (s : State) (t : ℕ) :
    survival P X Y t s * (radix P n:ℝ)^t = (unhalted P X Y s t).card := by
  induction t generalizing s with
  | zero =>
    cases h : halted P s <;> simp [survival,h,unhalted,terminal,runFrom]
  | succ t ih =>
    have pos : (0:ℝ) < radix P n := Nat.cast_pos.mpr (radix_pos P n)
    rw [survival,count_unhalted,pow_succ,← mul_assoc,mul_right_comm,
      div_mul_cancel₀ _ pos.ne',sum_mul]
    exact sum_congr rfl fun _ _ => ih _

/-- The recursive survival function of the submitted definition coincides
with uniform counting of all word strings, including words at unused steps. -/
theorem tail_fraction (t : ℕ) : tailProb P X Y t =
    ((unhalted P X Y (start n) t).card:ℝ) / Fintype.card (Words P n t) := by
  have pos : (0:ℝ) < radix P n := Nat.cast_pos.mpr (radix_pos P n)
  rw [tailProb,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  exact (eq_div_iff (pow_pos pos _).ne').mpr (survival_count P X Y _ _)

theorem tail_bad {t : ℕ} (B : Finset (Words P n t))
    (fast : ∀ w ∉ B, ∃ i ≤ t, halted P (run P X Y (padWords P w) i) = true) :
    tailProb P X Y t ≤ (B.card:ℝ)/Fintype.card (Words P n t) := by
  rw [tail_fraction]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  by_contra hn
  obtain ⟨i,le,ok⟩ := fast w hn
  have bad := (mem_filter.mp hw).2
  rw [terminal,runFrom_start,run_halted P X Y _ ok le,ok] at bad
  contradiction

theorem tail_zero {t : ℕ} (stop : ∀ tape, ∃ i ≤ t, halted P (run P X Y tape i) = true) :
    tailProb P X Y t = 0 := by
  have h := tail_bad P X Y (t := t) ∅ (fun w _ => stop (padWords P w))
  simp only [card_empty,Nat.cast_zero,zero_div] at h
  exact le_antisymm h (survival_unit P X Y _ _).1

end XYSort


/-! Structured control flow for the word RAM in Def_XYMachine. Each
instruction consumes exactly one time step, including a tape position
whether or not the instruction reads that random word. -/
namespace XYSort.RAM

/-- Registers and memory, with the program counter supplied by compilation. -/
structure Data where
  reg : ℕ → ℕ
  mem : ℕ → ℕ

def Data.atPC (s : Data) (pc : ℕ) : State := ⟨pc,s.reg,s.mem⟩

def initial (n : ℕ) : Data := ⟨(start n).reg,(start n).mem⟩

def Data.write (s : Data) (B d v : ℕ) : Data :=
  ⟨fun i => if i = d then v % B else s.reg i, s.mem⟩

def Data.store (s : Data) (a x : ℕ) : Data :=
  ⟨s.reg,fun i => if i = s.reg a then s.reg x else s.mem i⟩

inductive Prim where
  | const (dst value : ℕ)
  | bin (dst : ℕ) (op : Op) (x y : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)
  | random (dst : ℕ)
  | query (dst : ℕ) (lhs rhs : List (Bool × ℕ))

def Prim.instr : Prim → Instr
  | .const d v => .const d v
  | .bin d op x y => .bin d op x y
  | .load d a => .load d a
  | .store a x => .store a x
  | .random d => .random d
  | .query d l r => .query d l r

noncomputable def Prim.eval {n : ℕ} (p : Prim) (P : Program) (X Y : Fin n → ℝ)
    (s : Data) (coin : Fin (radix P n)) : Data :=
  let B := radix P n
  match p with
  | .const d v => s.write B d v
  | .bin d op x y => s.write B d (op.eval B (s.reg x) (s.reg y))
  | .load d a => s.write B d (s.mem (s.reg a))
  | .store a x => s.store a x
  | .random d => s.write B d coin.val
  | .query d l r =>
    let a := readSum X Y (s.atPC 0) l
    let b := readSum X Y (s.atPC 0) r
    s.write B d (if a < b then 0 else if a = b then 1 else 2)

inductive Cmd where
  | skip
  | prim (p : Prim)
  | seq (first second : Cmd)
  | ifLE (x y : ℕ) (yes no : Cmd)
  | whileLE (x y : ℕ) (body : Cmd)

namespace Cmd

abbrev bin (d : ℕ) (op : Op) (x y : ℕ) : Cmd := .prim (.bin d op x y)
abbrev load (d a : ℕ) : Cmd := .prim (.load d a)

def size : Cmd → ℕ
  | .skip => 0
  | .prim _ => 1
  | .seq a b => a.size + b.size
  | .ifLE _ _ yes no => 1 + no.size + 1 + yes.size
  | .whileLE _ _ body => 2 + body.size + 1

/-- All jump targets are computed relative to the segment's base address.
An unconditional jump compares register zero with itself, preserving its value. -/
def code : Cmd → ℕ → List Instr
  | .skip, _ => []
  | .prim p, _ => [p.instr]
  | .seq a b, pc => a.code pc ++ b.code (pc + a.size)
  | .ifLE x y yes no, pc =>
    let target := pc + 1 + no.size + 1
    .branchLE x y target ::
      (no.code (pc+1) ++ (.branchLE 0 0 (target + yes.size) :: yes.code target))
  | .whileLE x y body, pc =>
    .branchLE x y (pc+2) :: .branchLE 0 0 (pc+2+body.size+1) ::
      (body.code (pc+2) ++ [.branchLE 0 0 pc])

@[simp] theorem length_code (c : Cmd) (pc : ℕ) : (c.code pc).length = c.size := by
  induction c generalizing pc with
  | skip => rfl
  | prim => rfl
  | seq a b ih jh => simp [code,size,ih,jh]
  | ifLE x y yes no ih jh => simp [code,size,ih,jh]; omega
  | whileLE x y body ih => simp [code,size,ih]; omega

/-- The machine reads a halt instruction when the counter reaches the end. -/
def program (c : Cmd) (factor : ℕ) : Program := ⟨factor,c.code 0⟩
end Cmd

def dropTape {α : Type} (tape : ℕ → α) (t : ℕ) : ℕ → α := fun i => tape (t+i)

/-- Exact timed big-step semantics. The two tests used to exit a loop are
a conditional branch and an unconditional jump. -/
inductive Exec {n : ℕ} (P : Program) (X Y : Fin n → ℝ) :
    (ℕ → Fin (radix P n)) → Cmd → Data → ℕ → Data → Prop where
  | skip {tape s} : Exec P X Y tape .skip s 0 s
  | prim {tape s} (p : Prim) :
      Exec P X Y tape (.prim p) s 1 (p.eval P X Y s (tape 0))
  | seq {tape a b s m z t u} :
      Exec P X Y tape a s t m →
      Exec P X Y (dropTape tape t) b m u z →
      Exec P X Y tape (.seq a b) s (t+u) z
  | ifTrue {tape x y yes no s z t} :
      s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) yes s t z →
      Exec P X Y tape (.ifLE x y yes no) s (1+t) z
  | ifFalse {tape x y yes no s z t} :
      ¬ s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) no s t z →
      Exec P X Y tape (.ifLE x y yes no) s (1+t+1) z
  | whileFalse {tape x y s body} :
      ¬ s.reg x ≤ s.reg y →
      Exec P X Y tape (.whileLE x y body) s 2 s
  | whileTrue {tape x y body s m z t u} :
      s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) body s t m →
      Exec P X Y (dropTape tape (1+t+1)) (.whileLE x y body) m u z →
      Exec P X Y tape (.whileLE x y body) s (1+t+1+u) z

/-- A code segment occupying exactly the indicated addresses in P. -/
def Segment (P : Program) (pc : ℕ) (L : List Instr) : Prop :=
  ∀ i op, L[i]? = some op → P.code[pc+i]? = some op

variable {P : Program} {pc n t u x y label : ℕ} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {s m z : Data} {c : Cmd}

namespace Segment

theorem whole (P : Program) : Segment P 0 P.code := by
  intro i op hi
  rwa [zero_add]

theorem cons {op : Instr} {L : List Instr} (h : Segment P pc (op :: L)) :
    P.code[pc]? = some op ∧ Segment P (pc+1) L := by
  refine ⟨h 0 op rfl,?_⟩
  intro i a hi
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (i+1) a hi

theorem append {A B : List Instr} (h : Segment P pc (A ++ B)) :
    Segment P pc A ∧ Segment P (pc+A.length) B := by
  constructor
  · intro i op hi
    have lt : i < A.length := by
      by_contra! he
      rw [List.getElem?_eq_none he] at hi
      contradiction
    exact h _ _ ((List.getElem?_append_left lt).trans hi)
  · intro i op hi
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hi]

theorem append_code {B : List Instr} (h : Segment P pc (c.code pc ++ B)) :
    Segment P pc (c.code pc) ∧ Segment P (pc+c.size) B := by
  simpa only [Cmd.length_code] using h.append

end Segment

theorem instruction_at {op : Instr} (h : P.code[pc]? = some op) (s : Data) :
    instruction P (s.atPC pc) = op := by
  simp [instruction, Data.atPC, h]

theorem step_prim {p : Prim} (h : P.code[pc]? = some p.instr)
    (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = (p.eval P X Y s coin).atPC (pc+1) := by
  unfold step
  rw [instruction_at h]
  cases p <;> rfl

theorem step_le (h : P.code[pc]? = some (.branchLE x y label))
    (hle : s.reg x ≤ s.reg y) (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = s.atPC label := by
  unfold step
  rw [instruction_at h]
  simp [Data.atPC,hle]

theorem step_gt (h : P.code[pc]? = some (.branchLE x y label))
    (hgt : ¬ s.reg x ≤ s.reg y) (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = s.atPC (pc+1) := by
  unfold step
  rw [instruction_at h]
  simp [Data.atPC,hgt]

theorem step_jump (h : P.code[pc]? = some (.branchLE 0 0 label))
    (coin : Fin (radix P n)) : step P X Y (s.atPC pc) coin = s.atPC label :=
  step_le h le_rfl coin

theorem runFrom_split (P : Program) (X Y : Fin n → ℝ) (u : State)
    (tape : ℕ → Fin (radix P n)) (a b : ℕ) :
    runFrom P X Y u tape (a+b) =
      runFrom P X Y (runFrom P X Y u tape a) (dropTape tape a) b :=
  runFrom_add P X Y u tape a b

/-- Compiled commands work in any surrounding code, with exactly the
same state changes, tape positions and elapsed time as the derivation. -/
theorem Exec.runFrom_eq (h : Exec P X Y tape c s t z) (seg : Segment P pc (c.code pc)) :
    runFrom P X Y (s.atPC pc) tape t = z.atPC (pc+c.size) := by
  induction h generalizing pc with
  | skip => rfl
  | prim p =>
    rw [Cmd.code] at seg
    exact step_prim seg.cons.1 _
  | seq ha hb iha ihb =>
    rw [Cmd.code] at seg
    obtain ⟨sa,sb⟩ := seg.append_code
    rw [runFrom_split,iha sa,ihb sb,Cmd.size,Nat.add_assoc]
  | @ifTrue tape x y yes no s z t hle hyes ih =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    have syes := rest.append_code.2.cons.2
    rw [runFrom_split,runFrom_one,step_le test hle,ih syes,Cmd.size]
    simp only [Nat.add_assoc]
  | @ifFalse tape x y yes no s z t hgt hno ih =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    obtain ⟨sno,tail⟩ := rest.append_code
    rw [runFrom,runFrom_split,runFrom_one,step_gt test hgt,ih sno,
      step_jump tail.cons.1,Cmd.size]
    simp only [Nat.add_assoc]
  | whileFalse hgt =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    rw [show 2 = 1+1 by rfl,runFrom,runFrom_one,step_gt test hgt,
      step_jump rest.cons.1,Cmd.size]
    simp only [Nat.add_assoc]
  | @whileTrue tape x y body s m z t u hle hbody hloop ihbody ihloop =>
    have full := seg
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    obtain ⟨inside,tail⟩ := rest.cons.2.append_code
    rw [runFrom_split,runFrom,runFrom_split,runFrom_one,step_le test hle,ihbody inside,
      step_jump tail.cons.1,ihloop full]

theorem Cmd.halted_end (c : Cmd) (factor : ℕ) (s : Data) :
    halted (c.program factor) (s.atPC c.size) = true := by
  have h : (c.program factor).code.length ≤ c.size := by simp [program]
  simp [halted,instruction,Data.atPC,List.getElem?_eq_none h]

/-- Whole program execution, starting at the stipulated RAM input and
halting via the implicit halt at the end of the instruction list. -/
theorem Exec.run_eq {factor : ℕ} {tape : ℕ → Fin (radix (c.program factor) n)}
    (h : Exec (c.program factor) X Y tape c (initial n) t z) :
    run (c.program factor) X Y tape t = z.atPC c.size ∧
    halted (c.program factor) (run (c.program factor) X Y tape t) = true := by
  have hs : Segment (c.program factor) 0 (c.code 0) := Segment.whole _
  have he := h.runFrom_eq hs
  rw [show (initial n).atPC 0 = start n by rfl,runFrom_start,zero_add] at he
  exact ⟨he,by rw [he,c.halted_end]⟩

end XYSort.RAM


namespace XYSort

variable (P : Program) {n m k : ℕ}

/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

/-- The two output words per cell fit even when the input is empty. -/
theorem radix_output_space (n : ℕ) (hP : 15 ≤ P.factor) :
    2*n^2 ≤ radix P n := by
  cases n with
  | zero => simp
  | succ n =>
    calc
      _ ≤ (n+1+1) * (n+1+1)^2 :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = (n+1+1)^3 := Nat.pow_succ'.symm
      _ ≤ (n+1+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := (radix_lower P _).le

end XYSort


namespace XYSort.RAM
open Finset
variable {n : ℕ}

/-- Row-major indexing of the n by n array. -/
def indexCell (n : ℕ) : Cell n ≃ Fin (n^2) :=
  finProdFinEquiv.trans (finCongr (pow_two n).symm)

theorem indexCell_val (i : Cell n) : (indexCell n i).val = i.1.val*n + i.2.val := by
  change i.2.val + n*i.1.val = _
  rw [Nat.mul_comm, Nat.add_comm]

variable (P : Program) (X Y : Fin n → ℝ)

end XYSort.RAM


namespace XYSort
open Finset Filter
variable {n : ℕ}

noncomputable def key (X Y : Fin n → ℝ) (p : Cell n) : ℝ ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (X p.1 + Y p.2, toLex p)

noncomputable def trueRank (X Y : Fin n → ℝ) (p : Cell n) : ℕ :=
  (univ.filter (fun q => key X Y q < key X Y p)).card

theorem trueRank_order (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ key X Y p < key X Y q := by
  constructor
  · intro h
    by_contra! he
    exact (not_le.mpr h) (card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,lt_of_lt_of_le (mem_filter.mp hi).2 he⟩))
  · intro h
    apply card_lt_card
    refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ i,lt_trans (mem_filter.mp hi).2 h⟩,?_⟩
    intro hsub
    exact lt_irrefl _ (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ p,h⟩))).2

theorem trueRank_inj (X Y : Fin n → ℝ) : Function.Injective (trueRank X Y) := by
  intro p q eq
  have he : key X Y p = key X Y q := by
    rcases lt_trichotomy (key X Y p) (key X Y q) with h|h|h
    · exact ((trueRank_order X Y p q).mpr h).ne eq |>.elim
    · exact h
    · exact ((trueRank_order X Y q p).mpr h).ne eq.symm |>.elim
  exact toLex.injective (congrArg Prod.snd (toLex.injective he))

theorem trueRank_lt_iff (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ X p.1 + Y p.2 < X q.1 + Y q.2 ∨
    (X p.1 + Y p.2 = X q.1 + Y q.2 ∧
      (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  simp only [trueRank_order,key,Prod.Lex.toLex_lt_toLex]

end XYSort


namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

def straight : List Prim → Cmd
  | [] => .skip
  | p :: ps => .seq (.prim p) (straight ps)

noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM


/-! Compare two row-major cells in the exact real-query word RAM.
Register 0 holds n, registers 11 and 12 hold the two cell indices.
Only registers 13 through 17 are scratch. Output 0 in register 17
means strict precedence, 1 means the reverse order or the same cell. -/
namespace XYSort.RAM
variable {n : ℕ}

theorem indexCell_decode (p : Cell n) :
    (indexCell n p).val / n = p.1.val ∧ (indexCell n p).val % n = p.2.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  rw [indexCell_val,Nat.add_comm,Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt p.2.isLt,Nat.zero_add,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt p.2.isLt]
  exact ⟨rfl,rfl⟩

theorem indexCell_lt_iff (p q : Cell n) :
    (indexCell n p).val < (indexCell n q).val ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rw [indexCell_val,indexCell_val]
  have aux (x y : Cell n) (h : x.1 < y.1) :
      x.1.val*n + x.2.val < y.1.val*n + y.2.val := by
    have hm := Nat.mul_le_mul_right n (show x.1.val+1 ≤ y.1.val from h)
    rw [Nat.succ_mul] at hm
    omega
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · exact iff_of_true (aux p q h) (.inl h)
  · simp [h]
  · have := aux q p h
    omega

/-- The query instruction's three possible results. -/
noncomputable def sumCode (X Y : Fin n → ℝ) (p q : Cell n) : ℕ :=
  let a := X p.1 + Y p.2
  let b := X q.1 + Y q.2
  if a < b then 0 else if a = b then 1 else 2

theorem sumCode_le (X Y : Fin n → ℝ) (p q : Cell n) : sumCode X Y p q ≤ 2 := by
  unfold sumCode
  dsimp only
  split_ifs <;> decide

/-- Add one to the comparison code exactly when the first index is
not earlier. Division by two then resolves ties, including p=q. -/
theorem compare_formula (X Y : Fin n → ℝ) (p q : Cell n) :
    (sumCode X Y p q + (if (indexCell n q).val ≤ (indexCell n p).val then 1 else 0)) / 2 =
      if trueRank X Y p < trueRank X Y q then 0 else 1 := by
  simp only [trueRank_lt_iff,← indexCell_lt_iff]
  unfold sumCode
  dsimp only
  rcases lt_trichotomy (X p.1 + Y p.2) (X q.1 + Y q.2) with h|h|h
  · simp only [h,if_true,true_or]
    split <;> decide
  · simp only [h,lt_self_iff_false,false_or,true_and,if_false,if_true]
    split_ifs <;> omega
  · simp only [h.not_gt, h.ne',if_false,false_and,or_self]
    split <;> decide

/-- The four coordinates, a single two-per-side query, and two constants. -/
def compareSetup : List Prim :=
  [.bin 13 .div 11 0, .bin 14 .rem 11 0, .bin 15 .div 12 0, .bin 16 .rem 12 0,
   .query 17 [(false,13),(true,14)] [(false,15),(true,16)], .const 13 2, .const 14 1]

def compareCells : Cmd :=
  .seq (straight compareSetup)
    (.seq (.ifLE 12 11 (.bin 17 .add 17 14) .skip) (.bin 17 .div 17 13))

variable (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data) (p q : Cell n)

private theorem four_fits (p : Cell n) : 4 ≤ radix P n := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  have h : 1 ≤ Nat.log 2 (n+1) :=
    Nat.le_log_of_pow_le (by decide) (show 2^1 ≤ n+1 by omega)
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ (P.factor+1) * (Nat.log 2 (n+1)+1) from
      (show 2 ≤ Nat.log 2 (n+1)+1 by omega).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

set_option maxHeartbeats 500000 in
private theorem exec_compareSetup (h0 : s.reg 0 = n)
    (hp : s.reg 11 = (indexCell n p).val) (hq : s.reg 12 = (indexCell n q).val) :
    ∃ z, Exec P X Y tape (straight compareSetup) s 7 z ∧ z.mem = s.mem ∧
      (∀ j, j < 13 ∨ 17 < j → z.reg j = s.reg j) ∧ z.reg 13 = 2 ∧ z.reg 14 = 1 ∧
      z.reg 17 = sumCode X Y p q := by
  have h4 := four_fits P p
  have h2 : 2 < radix P n := by omega
  have h1 : 1 < radix P n := by omega
  have hi := input_fits (n := n) P
  have hc : sumCode X Y p q < radix P n := by have := sumCode_le X Y p q; omega
  obtain ⟨p1,p2⟩ := indexCell_decode p
  obtain ⟨q1,q2⟩ := indexCell_decode q
  refine ⟨_,straight_exec P X Y compareSetup tape s,rfl,?_,?_,?_,?_⟩
  · intro j hj
    simp only [compareSetup,calculate,Prim.eval,Data.write,show j ≠ 13 by omega,
      show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 16 by omega,show j ≠ 17 by omega,
      if_false]
  · exact Nat.mod_eq_of_lt h2
  · exact Nat.mod_eq_of_lt h1
  · simp (config := {decide := true}) only [compareSetup,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h0,hp,hq,p1,p2,q1,q2,
      Nat.mod_eq_of_lt (p.1.isLt.trans hi),Nat.mod_eq_of_lt (p.2.isLt.trans hi),
      Nat.mod_eq_of_lt (q.1.isLt.trans hi),Nat.mod_eq_of_lt (q.2.isLt.trans hi),
      readSum,Data.atPC,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      p.1.isLt,p.2.isLt,q.1.isLt,q.2.isLt,dif_pos,Fin.eta,add_zero]
    exact Nat.mod_eq_of_lt hc

/-- The no branch executes an unconditional jump, so the two outcomes cost
the same number of steps. -/
private theorem exec_adjust (h4 : 4 ≤ radix P n) (h14 : s.reg 14 = 1) (h17 : s.reg 17 ≤ 2) :
    ∃ z, Exec P X Y tape (.ifLE 12 11 (.bin 17 .add 17 14) .skip) s 2 z ∧
      z.mem = s.mem ∧ (∀ j, j ≠ 17 → z.reg j = s.reg j) ∧
      z.reg 17 = s.reg 17 + (if s.reg 12 ≤ s.reg 11 then 1 else 0) := by
  by_cases h : s.reg 12 ≤ s.reg 11
  · have fit : s.reg 17 + s.reg 14 < radix P n := by omega
    refine ⟨s.write (radix P n) 17 (s.reg 17 + s.reg 14),.ifTrue h (.prim _),
      rfl,fun j hj => if_neg hj,?_⟩
    rw [if_pos h]
    exact (Nat.mod_eq_of_lt fit).trans (congrArg (s.reg 17 + ·) h14)
  · exact ⟨s,.ifFalse h .skip,rfl,fun _ _ => rfl,by rw [if_neg h,Nat.add_zero]⟩

/-- Verified strict comparison, independent of the tape and with fixed cost.
The key order is exactly the tie-broken order of the real sums. -/
theorem exec_compareCells (h0 : s.reg 0 = n)
    (hp : s.reg 11 = (indexCell n p).val) (hq : s.reg 12 = (indexCell n q).val) :
    ∃ z, Exec P X Y tape compareCells s 10 z ∧ z.mem = s.mem ∧
      (∀ j, j < 13 ∨ 17 < j → z.reg j = s.reg j) ∧
      z.reg 17 = if trueRank X Y p < trueRank X Y q then 0 else 1 := by
  have h4 := four_fits P p
  obtain ⟨r,pre,rm,reg,h13,h14,h17⟩ := exec_compareSetup P X Y tape s p q h0 hp hq
  obtain ⟨u,adj,um,stable,hu⟩ := exec_adjust P X Y (dropTape tape 7) r h4 h14
    (h17.trans_le (sumCode_le X Y p q))
  let z := u.write (radix P n) 17 (u.reg 17 / u.reg 13)
  have last : Exec P X Y (dropTape (dropTape tape 7) 2) (.bin 17 .div 17 13) u 1 z :=
    .prim _
  refine ⟨z,.seq pre (.seq adj last),um.trans rm,?_,?_⟩
  · intro j hj
    have ne : j ≠ 17 := by omega
    exact (show z.reg j = u.reg j from if_neg ne).trans ((stable j ne).trans (reg j hj))
  · rw [reg 12 (by decide),reg 11 (by decide),hp,hq,h17] at hu
    have hz : z.reg 17 = (u.reg 17 / u.reg 13) % radix P n := rfl
    rw [hz,hu,stable 13 (by decide),h13,compare_formula]
    apply Nat.mod_eq_of_lt
    split <;> omega

/-- Compare the two cell numbers pointed to by registers a and b.
Only b must survive the first load, which targets register 11. -/
def compareAt (a b : ℕ) : Cmd :=
  .seq (.load 11 a) (.seq (.load 12 b) compareCells)

theorem exec_compareAt (a b : ℕ) (hb : b ≠ 11) (space : n^2 ≤ radix P n)
    (h0 : s.reg 0 = n) (hp : s.mem (s.reg a) = (indexCell n p).val)
    (hq : s.mem (s.reg b) = (indexCell n q).val) :
    ∃ z, Exec P X Y tape (compareAt a b) s 12 z ∧ z.mem = s.mem ∧
      (∀ j, j < 11 ∨ 17 < j → z.reg j = s.reg j) ∧
      z.reg 11 = (indexCell n p).val ∧ z.reg 12 = (indexCell n q).val ∧ z.reg 17 ≤ 1 ∧
      (z.reg 17 = 0 ↔ trueRank X Y p < trueRank X Y q) := by
  let r := s.write (radix P n) 11 (s.mem (s.reg a))
  let u := r.write (radix P n) 12 (r.mem (r.reg b))
  have read₁ : Exec P X Y tape (.load 11 a) s 1 r := .prim _
  have read₂ : Exec P X Y (dropTape tape 1) (.load 12 b) r 1 u := .prim _
  have h11 : u.reg 11 = (indexCell n p).val := by
    simp [u,r,Data.write,hp,Nat.mod_eq_of_lt ((indexCell n p).isLt.trans_le space)]
  have h12 : u.reg 12 = (indexCell n q).val := by
    simp [u,r,Data.write,hb,hq,Nat.mod_eq_of_lt ((indexCell n q).isLt.trans_le space)]
  obtain ⟨z,exec,mem,reg,ord⟩ :=
    exec_compareCells P X Y (dropTape (dropTape tape 1) 1) u p q h0 h11 h12
  refine ⟨z,.seq read₁ (.seq read₂ exec),mem,?_,(reg 11 (by decide)).trans h11,
    (reg 12 (by decide)).trans h12,?_,?_⟩
  · intro j hj
    rw [reg j (by omega)]
    simp [u,r,Data.write,show j ≠ 11 by omega,show j ≠ 12 by omega]
  · rw [ord]; split <;> decide
  · simp [ord]

end XYSort.RAM


namespace XYSort.Charged
variable {n : ℕ}

/-- The three-way answer on one X+Y comparison, with the same encoding as
the machine's query instruction. -/
noncomputable def sumCode (X Y : Fin n → ℝ) (p q : Cell n) : ℕ :=
  let a := X p.1 + Y p.2
  let b := X q.1 + Y q.2
  if a < b then 0 else if a = b then 1 else 2

/-- Only on equal real sums are the integer indices needed. -/
noncomputable def sumCmp (X Y : Fin n → ℝ) (p q : Cell n) : Bool :=
  match sumCode X Y p q with
  | 0 => true
  | 1 => decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2)
  | _ => false

theorem sumCmp_eq (X Y : Fin n → ℝ) :
    sumCmp X Y = fun p q => decide (trueRank X Y p ≤ trueRank X Y q) := by
  funext p q
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← not_lt,trueRank_lt_iff]
  rcases lt_trichotomy (X p.1 + Y p.2) (X q.1 + Y q.2) with h|h|h
  · simp [sumCmp,sumCode,h,h.not_gt,h.ne']
  · simp [sumCmp,sumCode,h]
    omega
  · simp [sumCmp,sumCode,h,h.not_gt,h.ne']

end XYSort.Charged


/-! A reusable counted loop over a contiguous range on the word RAM. -/
namespace XYSort.RAM
open Finset

/-- The current register is the address of this iteration. The supplied
body preserves it, the last address and a register holding one. -/
def rangeLoop (cur last one : ℕ) (body : Cmd) : Cmd :=
  .whileLE cur last (.seq body (.bin cur .add cur one))

/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)

/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM


/-! Emit the sorted array of row-major cell numbers in the two-word format
of the sorting theorem. Input and output may overlap in already consumed cells. -/
namespace XYSort.RAM

/-- Register 0 is n and register 20 points at the first cell number.
Set register 3 to one, register 21 to the final source address and
register 22 to the first output address. -/
def outputSetup : List Prim :=
  [.const 3 1, .bin 21 .mul 0 0, .bin 21 .add 20 21, .bin 21 .sub 21 3, .const 22 0]

/-- Split a row-major cell number by division and remainder. -/
def outputBody : List Prim :=
  [.load 23 20, .bin 24 .div 23 0, .store 22 24, .bin 22 .add 22 3,
   .bin 24 .rem 23 0, .store 22 24, .bin 22 .add 22 3]

def outputLoop : Cmd :=
  .seq (straight outputSetup) (rangeLoop 20 21 3 (straight outputBody))

def outputTime (n : ℕ) := 10*n^2+7

variable {n base i : ℕ}

theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

variable (P : Program) (X Y : Fin n → ℝ)

private theorem setup_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (pos : 0 < base) (space : base+n^2 < radix P n)
    (h0 : s.reg 0 = n) (h20 : s.reg 20 = base) :
    ∃ z, Exec P X Y tape (straight outputSetup) s 5 z ∧ z.mem = s.mem ∧
      z.reg 3 = 1 ∧ z.reg 20 = base ∧ z.reg 21 = base+n^2-1 ∧ z.reg 22 = 0 ∧
      ∀ j, j ≠ 3 → j ≠ 21 → j ≠ 22 → z.reg j = s.reg j := by
  have hone : 1 < radix P n := by omega
  have hsquare : n*n < radix P n := by rw [← pow_two]; omega
  have hsum : base+n*n < radix P n := by rwa [← pow_two]
  have hsub : (base+n*n+radix P n - 1) % radix P n = base+n^2-1 := by
    rw [← pow_two, show base+n^2+radix P n-1 = radix P n + (base+n^2-1) by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y outputSetup tape s,rfl,?_,?_,?_,?_,?_⟩
  · simp [outputSetup,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt hone]
  · simp [outputSetup,calculate,Prim.eval,Data.write,h20]
  · simp (config := {decide := true}) only [outputSetup,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h20,h0,Nat.mod_eq_of_lt hone,Nat.mod_eq_of_lt hsquare,
      Nat.mod_eq_of_lt hsum,hsub]
  · simp [outputSetup,calculate,Prim.eval,Data.write]
  · intro j h3 h21 h22
    simp [outputSetup,calculate,Prim.eval,Data.write,h3,h21,h22]

private theorem body_exec (w : ℕ → Fin (radix P n)) (s : Data) (x : Cell n)
    (space : 2*n^2 < radix P n) (hi : i < n^2)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1) (h22 : s.reg 22 = 2*i)
    (hread : s.mem (s.reg 20) = (indexCell n x).val) :
    ∃ z, Exec P X Y w (straight outputBody) s 7 z ∧
      (∀ j, j ≠ 22 → j ≠ 23 → j ≠ 24 → z.reg j = s.reg j) ∧
      z.reg 22 = 2*(i+1) ∧
      ∀ j, z.mem j = if j = 2*i+1 then x.2.val else
        if j = 2*i then x.1.val else s.mem j := by
  have hm : (indexCell n x).val < radix P n := (indexCell n x).isLt.trans_le (by omega)
  have hf := x.1.isLt.trans (input_fits P)
  have hs := x.2.isLt.trans (input_fits P)
  have hj : 2*i+1 < radix P n := by omega
  have hj' : 2*i+1+1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y outputBody w s,?_,?_,?_⟩
  · intro j h22' h23 h24
    simp [outputBody,calculate,Prim.eval,Data.write,Data.store,h22',h23,h24]
  · simp (config := {decide := true}) only [outputBody,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,h22,h3,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj']
    omega
  · intro j
    simp (config := {decide := true}) only [outputBody,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,h22,h3,h0,hread,Nat.mod_eq_of_lt hm,indexCell_div,indexCell_rem,
      Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hj]

def outsideOutput (j : ℕ) := j ≠ 3 ∧ (j < 20 ∨ 24 < j)

def pairWritten (z : Data) (i : ℕ) (x : Cell n) : Prop :=
  z.mem (2*i) = x.1.val ∧ z.mem (2*i+1) = x.2.val

/-- Formal postcondition for the emitting loop. The protected memory suffix
can include the next source address even when the arrays overlap. -/
theorem exec_outputLoop (tape : ℕ → Fin (radix P n)) (s : Data)
    (order : Fin (n^2) → Cell n) (pos : 0 < base) (below : n^2 ≤ base)
    (space : base+n^2 < radix P n)
    (h0 : s.reg 0 = n) (h20 : s.reg 20 = base)
    (ids : ∀ k, s.mem (base+k.val) = (indexCell n (order k)).val) :
    ∃ z, Exec P X Y tape outputLoop s (outputTime n) z ∧
      (∀ k, pairWritten z k.val (order k)) ∧
      (∀ j, 2*n^2 ≤ j → z.mem j = s.mem j) ∧
      (∀ j, outsideOutput j → z.reg j = s.reg j) ∧
      z.reg 20 = base+n^2 ∧ z.reg 22 = 2*n^2 := by
  obtain ⟨a,hinit,amem,a3,a20,a21,a22,arep⟩ := setup_exec P X Y tape s pos space h0 h20
  let I := fun (i : ℕ) (b : Data) =>
    b.reg 22 = 2*i ∧
    (∀ j, outsideOutput j → b.reg j = s.reg j) ∧
    (∀ k : Fin (n^2), k.val < i → pairWritten b k.val (order k)) ∧
    ∀ j, 2*i ≤ j → b.mem j = s.mem j
  have hI : I 0 a := by
    refine ⟨a22,?_,fun _ hk => (Nat.not_lt_zero _ hk).elim,fun j _ => congrFun amem j⟩
    intro j hj
    unfold outsideOutput at hj
    exact arep _ hj.1 (by omega) (by omega)
  have hstep (i : ℕ) (hi : i < n^2) (b : Data) (w : ℕ → Fin (radix P n))
      (b20 : b.reg 20 = base+i) (b21 : b.reg 21 = base+n^2-1) (b3 : b.reg 3 = 1)
      (inv : I i b) :
      ∃ d, Exec P X Y w (straight outputBody) b 7 d ∧
        d.reg 20 = base+i ∧ d.reg 21 = base+n^2-1 ∧ d.reg 3 = 1 ∧
        I (i+1) (d.write (radix P n) 20 (base+i+1)) := by
    obtain ⟨b22,breg,done,rest⟩ := inv
    have b0 := (breg 0 (by unfold outsideOutput; decide)).trans h0
    have hread : b.mem (b.reg 20) = (indexCell n (order ⟨i,hi⟩)).val := by
      rw [b20,rest _ (by omega)]
      exact ids ⟨i,hi⟩
    obtain ⟨d,hd,regs,next,mem⟩ :=
      body_exec P X Y w b _ (by omega) hi b0 b3 b22 hread
    refine ⟨d,hd,(regs 20 (by decide) (by decide) (by decide)).trans b20,
      (regs 21 (by decide) (by decide) (by decide)).trans b21,
      (regs 3 (by decide) (by decide) (by decide)).trans b3,?_,?_,?_,?_⟩
    · simpa [Data.write] using next
    · intro j hj
      have hkeep := breg j hj
      unfold outsideOutput at hj
      simp [Data.write, show j ≠ 20 by omega]
      exact (regs _ (by omega) (by omega) (by omega)).trans hkeep
    · intro k hk
      change pairWritten d k.val (order k)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with he|hlt
      · have eq : k = ⟨i,hi⟩ := Fin.ext he
        subst k
        simp [pairWritten,mem]
      · obtain ⟨left,right⟩ := done k hlt
        unfold pairWritten
        rw [mem,mem,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        exact ⟨left,right⟩
    · intro j hj
      change d.mem j = _
      rw [mem,if_neg (by omega),if_neg (by omega),rest _ (by omega)]
  obtain ⟨z,hloop,end20,_,_,end22,frame,pairs,tail⟩ :=
    exec_range P X Y (dropTape tape 5) a (straight outputBody) I 7
      (cur := 20) (last := 21) (one := 3) (by decide) (by decide)
      (by omega) space a20 a21 a3 hI hstep
  refine ⟨z,?_,fun k => pairs k k.isLt,tail,frame,end20,end22⟩
  rw [show outputTime n = 5+((7+3)*n^2+2) by unfold outputTime; omega]
  exact .seq hinit hloop

/-- Use the array starting at address 1+n², including for n = 0. -/
def outputBaseCode : List Prim :=
  [.const 3 1,.bin 20 .mul 0 0,.bin 20 .add 3 20]

def emitCells := Cmd.seq (straight outputBaseCode) outputLoop

def emitTime (n : ℕ) := 10*n^2+10

theorem emit_space (hP : 2 ≤ P.factor) : 1+n^2+n^2 < radix P n := by
  have hb : (n+1)^3 ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (by nlinarith [Nat.zero_le (n^3)]) (hb.trans_lt (radix_lower P n))

theorem exec_emitCells (hP : 2 ≤ P.factor) (tape : ℕ → Fin (radix P n)) (s : Data)
    (order : Fin (n^2) → Cell n) (h0 : s.reg 0 = n)
    (ids : ∀ k, s.mem (1+n^2+k.val) = (indexCell n (order k)).val) :
    ∃ z, Exec P X Y tape emitCells s (emitTime n) z ∧
      (∀ k, pairWritten z k.val (order k)) ∧
      (∀ j, 2*n^2 ≤ j → z.mem j = s.mem j) ∧
      (∀ j, outsideOutput j → z.reg j = s.reg j) := by
  have space := emit_space (n := n) P hP
  have hone : 1 < radix P n := by omega
  have hsquare : n*n < radix P n := by rw [← pow_two]; omega
  have hbase : 1+n*n < radix P n := by rw [← pow_two]; omega
  let a := calculate P X Y tape s outputBaseCode
  have ha : Exec P X Y tape (straight outputBaseCode) s 3 a :=
    straight_exec P X Y outputBaseCode tape s
  have frame (j) (hj : outsideOutput j) : a.reg j = s.reg j := by
    unfold outsideOutput at hj
    simp [a,outputBaseCode,calculate,Prim.eval,Data.write,hj.1,show j ≠ 20 by omega]
  have a0 := (frame 0 (by unfold outsideOutput; decide)).trans h0
  have a20 : a.reg 20 = 1+n^2 := by
    simp (config := {decide := true}) only [a,outputBaseCode,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h0,Nat.mod_eq_of_lt hone,Nat.mod_eq_of_lt hsquare,
      Nat.mod_eq_of_lt hbase,pow_two]
  obtain ⟨z,hz,pairs,tail,regs,_⟩ := exec_outputLoop P X Y (dropTape tape 3) a order
    (by omega) (by omega) space a0 a20 ids
  refine ⟨z,?_,pairs,tail,fun j hj => (regs _ hj).trans (frame _ hj)⟩
  rw [show emitTime n = 3 + outputTime n by unfold emitTime outputTime; omega]
  exact .seq ha hz

theorem exec_emit_sorted (hP : 2 ≤ P.factor) (tape : ℕ → Fin (radix P n)) (s : Data)
    (order : Fin (n^2) ≃ Cell n) (mono : Monotone (fun i => X (order i).1 + Y (order i).2))
    (h0 : s.reg 0 = n)
    (ids : ∀ k, s.mem (1+n^2+k.val) = (indexCell n (order k)).val) :
    ∃ z, Exec P X Y tape emitCells s (emitTime n) z ∧ ∀ pc, sortedOutput X Y (z.atPC pc) := by
  obtain ⟨z,hz,written,_⟩ := exec_emitCells P X Y hP tape s order h0 ids
  exact ⟨z,hz,fun _ => ⟨order,written,mono⟩⟩

end XYSort.RAM


/-! Connect a timed body that produces sorted cell numbers to the timed
certificate for the mission. A one-instruction path handles n = 0. -/
namespace XYSort.RAM
open Finset

variable {n t u : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {body : Cmd} {s a b : Data}

/-- The body's only output obligations are the input size and one sorted
permutation encoded as row-major numbers starting at 1+n². -/
def Ready (X Y : Fin n → ℝ) (s : Data) : Prop :=
  s.reg 0 = n ∧ ∃ order : Fin (n^2) ≃ Cell n,
    Monotone (fun i => X (order i).1 + Y (order i).2) ∧
    ∀ k, s.mem (1+n^2+k.val) = (indexCell n (order k)).val

def guardedOutput (body : Cmd) : Cmd := .ifLE 0 1 .skip (.seq body emitCells)

theorem guarded_zero {P : Program} (X Y : Fin 0 → ℝ) (tape : ℕ → Fin (radix P 0))
    (body : Cmd) :
    Exec P X Y tape (guardedOutput body) (initial 0) 1 (initial 0) ∧
      ∀ pc, sortedOutput X Y ((initial 0).atPC pc) := by
  refine ⟨.ifTrue (show (initial 0).reg 0 ≤ (initial 0).reg 1 by decide) .skip,?_⟩
  intro pc
  refine ⟨(indexCell 0).symm,fun k => Fin.elim0 k,?_⟩
  intro i
  exact Fin.elim0 i

theorem guarded_positive (hP : 2 ≤ P.factor) (hn : 0 < n)
    (h : Exec P X Y (dropTape tape 1) body (initial n) t s) (ok : Ready X Y s) :
    ∃ z, Exec P X Y tape (guardedOutput body) (initial n) (1+(t+emitTime n)+1) z ∧
      ∀ pc, sortedOutput X Y (z.atPC pc) := by
  obtain ⟨h0,order,mono,ids⟩ := ok
  have hg : ¬(initial n).reg 0 ≤ (initial n).reg 1 := by simpa [initial,start] using hn.ne'
  obtain ⟨z,he,hs⟩ := exec_emit_sorted P X Y hP (dropTape (dropTape tape 1) t) s order mono h0 ids
  exact ⟨z,.ifFalse hg (.seq h he),hs⟩

end XYSort.RAM


/-! Contiguous arrays of cell IDs. Lengths and pointers are in words. -/
namespace XYSort.RAM.MS
variable {n : ℕ}

def Arr (s : Data) (u : ℕ) (xs : List (Cell n)) : Prop :=
  ∀ i (h : i < xs.length), s.mem (u+i) = (indexCell n xs[i]).val

def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

def Apart (u l v k : ℕ) := u+l ≤ v ∨ v+k ≤ u

def Stable (s z : Data) (m : ℕ) : Prop :=
  ∀ j, j < 2 ∨ j = 9 ∨ m < j → z.reg j = s.reg j

def Base (n : ℕ) (s : Data) : Prop :=
  s.reg 0 = n ∧ s.reg 1 = 1 ∧ s.reg 9 = 0

def MergeRegs (s : Data) (a b d k l : ℕ) : Prop :=
  s.reg 2 = a ∧ s.reg 3 = b ∧ s.reg 4 = k ∧ s.reg 5 = l ∧ s.reg 6 = d ∧ s.reg 8 = k+l

def MergeSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (xs ys : List (Cell n)) (a b d : ℕ),
    n^2 ≤ radix P n → a+xs.length < radix P n → b+ys.length < radix P n →
    d+(xs.length+ys.length) < radix P n →
    Apart a xs.length d (xs.length+ys.length) → Apart b ys.length d (xs.length+ys.length) →
    Base n s → MergeRegs s a b d xs.length ys.length → Arr s a xs → Arr s b ys →
    ∃ t ≤ 40*(xs.length+ys.length)+2, ∃ z, Exec P X Y tape cmd s t z ∧
      Stable s z 17 ∧ Frame s z d (xs.length+ys.length) ∧
      Arr z d (xs.merge ys (Charged.sumCmp X Y))

def PassRegs (s : Data) (a d l w : ℕ) : Prop :=
  s.reg 18 = a ∧ s.reg 19 = d ∧ s.reg 20 = l ∧ s.reg 21 = w

def Sorted (X Y : Fin n → ℝ) (xs : List (Cell n)) :=
  xs.Pairwise (fun a b => trueRank X Y a ≤ trueRank X Y b)

def Runs (X Y : Fin n → ℝ) (w : ℕ) (xs : List (Cell n)) :=
  ∀ i : ℕ, Sorted X Y ((xs.drop (i*w)).take w)

def PassSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (xs : List (Cell n)) (a d w : ℕ),
    n^2 ≤ radix P n → a+xs.length < radix P n → d+xs.length < radix P n →
    Apart a xs.length d xs.length → 0 < w → w < radix P n →
    Base n s → PassRegs s a d xs.length w → Arr s a xs → Runs X Y w xs →
    ∃ t ≤ 80*xs.length+2, ∃ z ys, Exec P X Y tape cmd s t z ∧
      Stable s z 21 ∧ Frame s z d xs.length ∧ Arr z d ys ∧ ys.Perm xs ∧ Runs X Y (2*w) ys

def SetupSpec (cmd : Cmd) : Prop :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a d m w : ℕ), 0 < m →
    a+m < radix P n → d+m < radix P n → 0 < w → w < radix P n →
    Base n s → PassRegs s a d m w →
    let k := min w m
    let l := min w (m-k)
    ∃ t ≤ 30, ∃ z, Exec P X Y tape cmd s t z ∧ z.mem = s.mem ∧
      Stable s z 21 ∧ MergeRegs z a (a+k) d k l ∧
      PassRegs z (a+(k+l)) (d+(k+l)) (m-(k+l)) w

end XYSort.RAM.MS


/-! The merge loop for the word RAM. Each branch writes one cell, advances
the chosen input pointer and the output pointer, and decrements both
the chosen run length and the total number of remaining cells. -/
namespace XYSort.RAM.MS

def copyHead (ptr len : ℕ) : List Prim :=
  [.load 10 ptr, .store 6 10, .bin ptr .add ptr 1, .bin len .sub len 1,
   .bin 6 .add 6 1, .bin 8 .sub 8 1]

/-- Compare the right head with the left head, so the left head wins ties.
The empty-run cases avoid reading past either input. -/
def mergeBody : Cmd :=
  .ifLE 4 9 (straight (copyHead 3 5))
    (.ifLE 5 9 (straight (copyHead 2 4))
      (.seq (compareAt 3 2)
        (.ifLE 17 9 (straight (copyHead 3 5)) (straight (copyHead 2 4)))))

def mergeCmd : Cmd := .whileLE 1 8 mergeBody

namespace MergeStep
variable {n a b d k l : ℕ}

def Moved (s z : Data) (d : ℕ) (p : Cell n) (a b k l : ℕ) : Prop :=
  Stable s z 17 ∧ (∀ i, z.mem i = if i = d then (indexCell n p).val else s.mem i) ∧
    MergeRegs z a b (d+1) k l

private theorem dec {B x : ℕ} (h : 0 < x) (hb : x < B) : (x+B-1) % B = x-1 := by
  rw [show x+B-1 = B+(x-1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)

theorem copy_left (x : Cell n) (space : n^2 ≤ radix P n)
    (fit : a+1 < radix P n) (out : d+(k+1+l) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d (k+1) l)
    (head : s.mem a = (indexCell n x).val) :
    ∃ z, Exec P X Y tape (straight (copyHead 2 4)) s 6 z ∧ Moved s z d x (a+1) b k l := by
  obtain ⟨_,one,_⟩ := base
  obtain ⟨ra,rb,rk,rl,rd,rt⟩ := regs
  have dx : d+1 < radix P n := by omega
  have dc : (k+1+radix P n-1) % radix P n = k :=
    (dec (by omega) (by omega)).trans (by omega)
  have dt : (k+1+l+radix P n-1) % radix P n = k+l :=
    (dec (by omega) (by omega)).trans (by omega)
  refine ⟨_,straight_exec P X Y (copyHead 2 4) tape s,?_,?_,?_⟩
  · intro j hj
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 10 by omega,show j ≠ 2 by omega,show j ≠ 4 by omega,
      show j ≠ 6 by omega,show j ≠ 8 by omega]
  · intro i
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,rd,ra,head,
      Nat.mod_eq_of_lt ((indexCell n x).isLt.trans_le space)]
  · simp (config := {decide := true}) only [MergeRegs,copyHead,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,ra,rb,rk,rl,rd,rt,one,dc,dt,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt dx,and_self]

theorem copy_right (x : Cell n) (space : n^2 ≤ radix P n)
    (fit : b+1 < radix P n) (out : d+(k+(l+1)) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d k (l+1))
    (head : s.mem b = (indexCell n x).val) :
    ∃ z, Exec P X Y tape (straight (copyHead 3 5)) s 6 z ∧ Moved s z d x a (b+1) k l := by
  obtain ⟨_,one,_⟩ := base
  obtain ⟨ra,rb,rk,rl,rd,rt⟩ := regs
  have dx : d+1 < radix P n := by omega
  have dc : (l+1+radix P n-1) % radix P n = l :=
    (dec (by omega) (by omega)).trans (by omega)
  have dt : (k+(l+1)+radix P n-1) % radix P n = k+l :=
    (dec (by omega) (by omega)).trans (by omega)
  refine ⟨_,straight_exec P X Y (copyHead 3 5) tape s,?_,?_,?_⟩
  · intro j hj
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,
      show j ≠ 10 by omega,show j ≠ 3 by omega,show j ≠ 5 by omega,
      show j ≠ 6 by omega,show j ≠ 8 by omega]
  · intro i
    simp [copyHead,calculate,Prim.eval,Data.write,Data.store,rd,rb,head,
      Nat.mod_eq_of_lt ((indexCell n x).isLt.trans_le space)]
  · simp (config := {decide := true}) only [MergeRegs,copyHead,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,ra,rb,rk,rl,rd,rt,one,dc,dt,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt dx,and_self]

end MergeStep
end XYSort.RAM.MS


/-! The body takes one head, preserving the two unread suffixes in memory. -/
namespace XYSort.RAM.MS.MergeStep

variable {n a b d k l : ℕ} {x : Cell n} {xs : List (Cell n)} {s v z : Data}

private theorem split_head (h : Arr s a (x::xs)) :
    s.mem a = (indexCell n x).val ∧ Arr s (a+1) xs := by
  refine ⟨h 0 (by simp),?_⟩
  intro i hi
  have e := h (i+1) (by simp [hi])
  rw [List.getElem_cons_succ] at e
  simpa only [Nat.add_assoc, Nat.add_comm i 1] using e

private theorem before_compare (hm : v.mem = s.mem)
    (hr : ∀ j, j < 11 ∨ 17 < j → v.reg j = s.reg j)
    (h : Moved v z d x a b k l) : Moved s z d x a b k l :=
  ⟨fun j hj => (h.1 j hj).trans (hr j (by omega)),
    fun i => by rw [h.2.1,hm],h.2.2⟩

/-- The lengths of the unread suffixes sum to one less than the original
length, and their end addresses stay fixed. -/
theorem body (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (xs ys : List (Cell n)) (a b d : ℕ)
    (pos : 0 < xs.length+ys.length) (space : n^2 ≤ radix P n)
    (ha : a+xs.length < radix P n) (hb : b+ys.length < radix P n)
    (hd : d+(xs.length+ys.length) < radix P n)
    (base : Base n s) (regs : MergeRegs s a b d xs.length ys.length)
    (hx : Arr s a xs) (hy : Arr s b ys) :
    ∃ t ≤ 24, ∃ z x, ∃ (us vs : List (Cell n)) (a' b' : ℕ),
      Exec P X Y tape mergeBody s t z ∧ Moved s z d x a' b' us.length vs.length ∧
      xs.merge ys (Charged.sumCmp X Y) = x :: us.merge vs (Charged.sumCmp X Y) ∧
      us.length+vs.length+1 = xs.length+ys.length ∧
      Arr s a' us ∧ Arr s b' vs ∧ a ≤ a' ∧ b ≤ b' ∧
      a'+us.length = a+xs.length ∧ b'+vs.length = b+ys.length := by
  have zero := base.2.2
  have rk := regs.2.2.1
  have rl := regs.2.2.2.1
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at pos
    | cons y ys =>
      obtain ⟨my,tail⟩ := split_head hy
      simp only [List.length_cons,List.length_nil] at rk hb
      obtain ⟨z,run,post⟩ := copy_right (a:=a) (b:=b) (d:=d) (k:=0) (l:=ys.length)
        P X Y (dropTape tape 1) s y space (by omega) hd base regs my
      exact ⟨7,by decide,z,y,[],ys,a,b+1,.ifTrue (by omega) run,post,by simp,
        by simp,hx,tail,le_rfl,by omega,rfl,by simp only [List.length_cons]; omega⟩
  | cons x xs =>
    obtain ⟨mx,tailx⟩ := split_head hx
    simp only [List.length_cons] at rk ha
    have left : ¬s.reg 4 ≤ s.reg 9 := by omega
    let w := dropTape (dropTape tape 1) 1
    cases ys with
    | nil =>
      simp only [List.length_nil] at rl
      obtain ⟨z,run,post⟩ := copy_left (a:=a) (b:=b) (d:=d) (k:=xs.length) (l:=0)
        P X Y w s x space (by omega) hd base regs mx
      exact ⟨9,by decide,z,x,xs,[],a+1,b,.ifFalse left (.ifTrue (by omega) run),post,
        by simp,by simp,tailx,hy,by omega,le_rfl,by simp only [List.length_cons]; omega,rfl⟩
    | cons y ys =>
      obtain ⟨my,taily⟩ := split_head hy
      simp only [List.length_cons] at rl hb
      have right : ¬s.reg 5 ≤ s.reg 9 := by omega
      obtain ⟨v,compare,mem,reg,_,_,_,order⟩ := exec_compareAt P X Y w s y x 3 2
        (by decide) space base.1 (by rw [regs.2.1,my]) (by rw [regs.1,mx])
      have bv : Base n v :=
        ⟨(reg 0 (by decide)).trans base.1,(reg 1 (by decide)).trans base.2.1,
          (reg 9 (by decide)).trans zero⟩
      have rv : MergeRegs v a b d (xs.length+1) (ys.length+1) := by
        unfold MergeRegs
        rw [reg 2 (by decide),reg 3 (by decide),reg 4 (by decide),reg 5 (by decide),
          reg 6 (by decide),reg 8 (by decide)]
        exact regs
      let w' := dropTape (dropTape w 12) 1
      by_cases lt : trueRank X Y y < trueRank X Y x
      · obtain ⟨z,run,post⟩ := copy_right P X Y w' v y space (by omega) hd bv rv
          (by rw [mem,my])
        have take : v.reg 17 ≤ v.reg 9 := by rw [order.mpr lt]; exact Nat.zero_le _
        have cmp : ¬Charged.sumCmp X Y x y = true := by
          rw [Charged.sumCmp_eq]; simp [lt.not_ge]
        refine ⟨23,by decide,z,y,x::xs,ys,a,b+1,
          .ifFalse left (.ifFalse right (.seq compare (.ifTrue take run))),
          before_compare mem reg post,?_,?_,hx,taily,le_rfl,by omega,rfl,?_⟩
        · rw [List.merge,if_neg cmp]
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      · obtain ⟨z,run,post⟩ := copy_left P X Y w' v x space (by omega) hd bv rv
          (by rw [mem,mx])
        have take : ¬v.reg 17 ≤ v.reg 9 := by
          have ne := mt order.mp lt
          rw [bv.2.2]
          omega
        have cmp : Charged.sumCmp X Y x y = true := by
          rw [Charged.sumCmp_eq]; simp [le_of_not_gt lt]
        refine ⟨24,by decide,z,x,xs,y::ys,a+1,b,
          .ifFalse left (.ifFalse right (.seq compare (.ifFalse take run))),
          before_compare mem reg post,?_,?_,tailx,hy,by omega,le_rfl,?_,rfl⟩
        · rw [List.merge,if_pos cmp]
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega

end XYSort.RAM.MS.MergeStep


/-! Merge two disjoint-from-output input arrays in linear time. -/
namespace XYSort.RAM.MS
variable {n a d k : ℕ} {s z : Data} {xs : List (Cell n)} {x : Cell n}

private theorem after_head (h : Arr s a xs)
    (mem : ∀ i, z.mem i = if i = d then (indexCell n x).val else s.mem i)
    (sep : a + xs.length ≤ d ∨ d < a) : Arr z a xs := by
  intro i hi
  rw [mem,if_neg (by omega)]
  exact h _ hi

private theorem prepend_head (h : Arr z (d+1) xs) (f : Frame s z (d+1) k)
    (head : s.mem d = (indexCell n x).val) : Arr z d (x::xs) := by
  intro i hi
  cases i with
  | zero => exact (f d (.inl (by omega))).trans head
  | succ i =>
    rw [List.getElem_cons_succ,show d+i.succ = d+1+i by omega]
    exact h _ (by simpa using hi)

/-- The loop spends at most 24 instructions on the body, two more on the
loop control at each cell and a final two on exit. It computes List.merge
for arbitrary inputs, including ties and empty runs. -/
theorem merge_correct : MergeSpec mergeCmd := by
  intro n P X Y tape s xs ys a b d space ha hb hd sepA sepB base regs hx hy
  generalize et : xs.length + ys.length = r
  induction r generalizing tape s xs ys a b d with
  | zero =>
    have one := base.2.1
    have rem := regs.2.2.2.2.2
    have nilX : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have nilY : ys = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨2,by omega,s,.whileFalse (by omega),fun _ _ => rfl,fun _ _ => rfl,?_⟩
    simp [nilX,nilY,Arr]
  | succ r ih =>
    have one := base.2.1
    have rem := regs.2.2.2.2.2
    obtain ⟨t,cost,v,x,us,vs,a',b',step,⟨stable,mem,regs'⟩,eq,len,hu,hv,pa,pb,ea,eb⟩ :=
      MergeStep.body P X Y (dropTape tape 1) s xs ys a b d (by omega)
        space ha hb hd base regs hx hy
    have bv : Base n v :=
      ⟨(stable 0 (by decide)).trans base.1,(stable 1 (by decide)).trans one,
        (stable 9 (by decide)).trans base.2.2⟩
    unfold Apart at sepA sepB
    have vu := after_head hu mem (by omega)
    have vv := after_head hv mem (by omega)
    obtain ⟨j,jcost,z,loop,keep,frame,output⟩ :=
      ih (dropTape tape (1+t+1)) v us vs a' b' (d+1) (by omega) (by omega)
        (by omega) (by unfold Apart; omega) (by unfold Apart; omega)
        bv regs' vu vv (by omega)
    refine ⟨1+t+1+j,by omega,z,.whileTrue (by omega) step loop,?_,?_,?_⟩
    · exact fun i hi => (keep i hi).trans (stable i hi)
    · intro i hi
      rw [frame i (by omega),mem,if_neg (by omega)]
    · rw [eq]
      exact prepend_head output frame (by rw [mem,if_pos rfl])

end XYSort.RAM.MS


/-! Set up the two runs to merge, including a partial or empty right run.
Pointers and lengths count words in both input and output arrays. -/
namespace XYSort.RAM.MS

/-- Take one run from the remaining length in r20. -/
def takeChunk (d : ℕ) : Cmd :=
  .seq (.ifLE 21 20 (.bin d .add 21 9) (.bin d .add 20 9))
    (.bin 20 .sub 20 d)

/-- Copy the two input pointers and the output pointer, record the
combined run length, then advance the pointers for the next iteration. -/
def advanceCode : List Prim :=
  [.bin 2 .add 18 9, .bin 3 .add 18 4, .bin 6 .add 19 9,
   .bin 8 .add 4 5, .bin 18 .add 18 8, .bin 19 .add 19 8]

def setupCmd : Cmd :=
  .seq (takeChunk 4) (.seq (takeChunk 5) (straight advanceCode))

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

private theorem takeChunk_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (d w len : ℕ) (hd : d ≠ 20) (space : len < radix P n)
    (zero : s.reg 9 = 0) (width : s.reg 21 = w) (rem : s.reg 20 = len) :
    ∃ t ≤ 4, ∃ z, Exec P X Y tape (takeChunk d) s t z ∧ z.mem = s.mem ∧
      (∀ j, j ≠ d → j ≠ 20 → z.reg j = s.reg j) ∧
      z.reg d = min w len ∧ z.reg 20 = len - min w len := by
  have left : ∃ t ≤ 3, ∃ r, Exec P X Y tape
      (.ifLE 21 20 (.bin d .add 21 9) (.bin d .add 20 9)) s t r ∧
      r.mem = s.mem ∧ (∀ j, j ≠ d → r.reg j = s.reg j) ∧ r.reg d = min w len := by
    by_cases h : s.reg 21 ≤ s.reg 20
    · refine ⟨2,by decide,s.write (radix P n) d (s.reg 21 + s.reg 9),
        .ifTrue h (.prim _),rfl,fun j hj => if_neg hj,?_⟩
      simp only [Data.write,if_true]
      rw [zero,add_zero,Nat.mod_eq_of_lt (by omega),width,min_eq_left (by omega)]
    · refine ⟨3,le_rfl,s.write (radix P n) d (s.reg 20 + s.reg 9),
        .ifFalse h (.prim _),rfl,fun j hj => if_neg hj,?_⟩
      simp only [Data.write,if_true]
      rw [zero,add_zero,rem,Nat.mod_eq_of_lt space,min_eq_right (by omega)]
  obtain ⟨t,ht,r,he,hm,keep,val⟩ := left
  let z := r.write (radix P n) 20 (r.reg 20 + radix P n - r.reg d)
  have last : Exec P X Y (dropTape tape t) (.bin 20 .sub 20 d) r 1 z := .prim _
  refine ⟨t+1,by omega,z,.seq he last,hm,?_,?_,?_⟩
  · intro j hj h20
    exact (show z.reg j = r.reg j from if_neg h20).trans (keep j hj)
  · exact (show z.reg d = r.reg d from if_neg hd).trans val
  · change (r.reg 20 + radix P n - r.reg d) % radix P n = _
    rw [keep 20 hd.symm,rem,val,show len + radix P n - min w len =
      radix P n + (len - min w len) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

private theorem advance_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (a d k l : ℕ) (ha : a+(k+l) < radix P n) (hd : d+(k+l) < radix P n)
    (h9 : s.reg 9 = 0) (h18 : s.reg 18 = a) (h19 : s.reg 19 = d)
    (h4 : s.reg 4 = k) (h5 : s.reg 5 = l) :
    ∃ z, Exec P X Y tape (straight advanceCode) s 6 z ∧ z.mem = s.mem ∧
      Stable s z 19 ∧ MergeRegs z a (a+k) d k l ∧ z.reg 18 = a+(k+l) ∧
      z.reg 19 = d+(k+l) := by
  have fa : a < radix P n := by omega
  have fb : a+k < radix P n := by omega
  have fd : d < radix P n := by omega
  have fk : k+l < radix P n := by omega
  refine ⟨_,straight_exec P X Y advanceCode tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [advanceCode,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 6 by omega,show j ≠ 8 by omega,
      show j ≠ 18 by omega,show j ≠ 19 by omega,if_false]
  · simp (config := {decide := true}) only [MergeRegs,advanceCode,calculate,Prim.eval,
      Op.eval,Data.write,if_false,if_true,h9,h18,h19,h4,h5,add_zero,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt fd,
      Nat.mod_eq_of_lt fk,and_self]

theorem setup_correct : SetupSpec setupCmd := by
  intro n P X Y tape s a d m w _ ha hd _ _ base pass k l
  obtain ⟨h18,h19,h20,h21⟩ := pass
  obtain ⟨t,ht,r,first,rm,rkeep,r4,r20⟩ :=
    takeChunk_exec P X Y tape s 4 w m (by decide) (by omega) base.2.2 h21 h20
  obtain ⟨u,hu,b,second,bm,bkeep,b5,b20⟩ :=
    takeChunk_exec P X Y (dropTape tape t) r 5 w (m-k) (by decide) (by omega)
      ((rkeep 9 (by decide) (by decide)).trans base.2.2)
      ((rkeep 21 (by decide) (by decide)).trans h21) r20
  have keep (j : ℕ) (h4 : j ≠ 4) (h5 : j ≠ 5) (h20 : j ≠ 20) : b.reg j = s.reg j :=
    (bkeep j h5 h20).trans (rkeep j h4 h20)
  have short : k+l ≤ m := by unfold l k; omega
  obtain ⟨z,last,zm,zkeep,regs,z18,z19⟩ := advance_exec P X Y
    (dropTape (dropTape tape t) u) b a d k l (by omega) (by omega)
    ((keep 9 (by decide) (by decide) (by decide)).trans base.2.2)
    ((keep 18 (by decide) (by decide) (by decide)).trans h18)
    ((keep 19 (by decide) (by decide) (by decide)).trans h19)
    ((bkeep 4 (by decide) (by decide)).trans r4) b5
  refine ⟨t+(u+6),by omega,z,.seq first (.seq second last),zm.trans (bm.trans rm),?_,
    regs,z18,z19,?_,?_⟩
  · intro j hj
    exact (zkeep j (by omega)).trans (keep j (by omega) (by omega) (by omega))
  · rw [zkeep 20 (by decide),b20,Nat.sub_sub]
  · rw [zkeep 21 (by decide),keep 21 (by decide) (by decide) (by decide),h21]

end XYSort.RAM.MS


namespace XYSort.RAM.MS

variable {n : ℕ} {X Y : Fin n → ℝ} {w : ℕ} {xs ys : List (Cell n)}

theorem Runs.one (X Y : Fin n → ℝ) (xs : List (Cell n)) : Runs X Y 1 xs := by
  intro i
  cases xs.drop (i*1) <;> simp [Sorted]

theorem Runs.sorted (h : Runs X Y w xs) (hw : xs.length ≤ w) : Sorted X Y xs := by
  simpa only [Nat.zero_mul,List.drop_zero,List.take_of_length_le hw] using h 0

theorem Runs.tail (h : Runs X Y w xs) : Runs X Y w ((xs.drop w).drop w) := by
  intro i
  simpa only [List.drop_drop,Nat.add_mul,two_mul,add_comm (i*w)] using h (i+2)

theorem Sorted.merge (h : Sorted X Y xs) (h' : Sorted X Y ys) :
    Sorted X Y (xs.merge ys (Charged.sumCmp X Y)) := by
  have ht : ∀ a b c, Charged.sumCmp X Y a b → Charged.sumCmp X Y b c →
      Charged.sumCmp X Y a c := by
    simp only [Charged.sumCmp_eq,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have hf : ∀ a b, Charged.sumCmp X Y a b || Charged.sumCmp X Y b a := by
    simp only [Charged.sumCmp_eq,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  have eq (l : List (Cell n)) :
      l.Pairwise (fun a b => Charged.sumCmp X Y a b = true) ↔ Sorted X Y l := by
    simp only [Charged.sumCmp_eq,decide_eq_true_eq,Sorted]
  exact (eq _).mp (List.pairwise_merge ht hf _ _ ((eq xs).mpr h) ((eq ys).mpr h'))

/-- Prepend the merged first two runs to the processed suffix. A short
merge is possible only when the suffix is empty. -/
theorem Runs.cons_merge (h : Runs X Y w xs) (hw : 0 < w)
    (perm : ys.Perm ((xs.drop w).drop w)) (hs : Runs X Y (2*w) ys) :
    let zs := (xs.take w).merge ((xs.drop w).take w) (Charged.sumCmp X Y) ++ ys
    zs.Perm xs ∧ Runs X Y (2*w) zs := by
  let z := (xs.take w).merge ((xs.drop w).take w) (Charged.sumCmp X Y)
  have h₁ : Sorted X Y (xs.take w) := by simpa using h 0
  have h₂ : Sorted X Y ((xs.drop w).take w) := by simpa using h 1
  have hz : Sorted X Y z := h₁.merge h₂
  have hzperm : z.Perm (xs.take w ++ (xs.drop w).take w) := List.merge_perm_append _
  have all : (z ++ ys).Perm xs := by
    simpa only [List.append_assoc,List.take_append_drop] using hzperm.append perm
  have cut : (z ++ ys).take (2*w) = z ∧ (z ++ ys).drop (2*w) = ys := by
    have len : z.length = min (2*w) xs.length := by
      rw [hzperm.length_eq,List.length_append,List.length_take,List.length_take,List.length_drop]
      omega
    by_cases long : 2*w ≤ xs.length
    · rw [← (len.trans (min_eq_left long)),List.take_append_length,List.drop_append_length]
      exact ⟨rfl,rfl⟩
    · have hy : ys = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [perm.length_eq,List.length_drop,List.length_drop]
        omega
      have hh : z.length ≤ 2*w := by omega
      rw [hy,List.append_nil,List.take_of_length_le hh,List.drop_eq_nil_of_le hh]
      exact ⟨rfl,rfl⟩
  refine ⟨all,?_⟩
  change Runs X Y (2*w) (z ++ ys)
  rintro (_|i)
  · rw [Nat.zero_mul,List.drop_zero,cut.1]
    exact hz
  · rw [Nat.succ_mul i (2*w),Nat.add_comm (i*(2*w)),← List.drop_drop,cut.2]
    exact hs i

end XYSort.RAM.MS


namespace XYSort.RAM.MS

variable {n : ℕ} {s z : Data} {a d k : ℕ} {xs ys : List (Cell n)}

private theorem split_arr (h : Arr s a (xs ++ ys)) :
    Arr s a xs ∧ Arr s (a+xs.length) ys := by
  constructor
  · intro i hi
    have hh := h i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at hh
  · intro i hi
    have hh := h (xs.length+i) (by rw [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at hh
    simpa only [Nat.add_sub_cancel_left, Nat.add_assoc] using hh

private theorem join_arr (hx : Arr s a xs) (hy : Arr s (a+xs.length) ys) :
    Arr s a (xs ++ ys) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    rw [show a+i = a+xs.length+(i-xs.length) by omega]
    exact hy _ (by omega)

private theorem frame_arr (h : Arr s a xs) (fr : Frame s z d k)
    (sep : Apart a xs.length d k) : Arr z a xs := by
  unfold Apart at sep
  intro i hi
  rw [fr _ (by omega)]
  exact h i hi

private theorem base_of_stable {m : ℕ} (hb : Base n s) (hs : Stable s z m) : Base n z :=
  ⟨(hs 0 (by omega)).trans hb.1, (hs 1 (by omega)).trans hb.2.1,
    (hs 9 (by omega)).trans hb.2.2⟩

def passCmd (setup merge : Cmd) : Cmd := .whileLE 1 20 (.seq setup merge)

/-- Process the first two runs, then use the untouched suffix as the input
    to the next iteration. The loop takes at most 80 instructions per word
    plus the final unsuccessful guard and jump. -/
theorem pass_correct {setup merge : Cmd} (hs : SetupSpec setup) (hm : MergeSpec merge) :
    PassSpec (passCmd setup merge) := by
  intro n P X Y tape s xs a d w hn ha hd sep hw hwr hb hr hx hrun
  induction xs using (measure (fun v : List (Cell n) => v.length)).wf.induction
      generalizing tape s a d with
  | h xs ih =>
    have one := hb.2.1
    have rem := hr.2.2.1
    by_cases empty : xs = []
    · subst xs
      simp only [List.length_nil] at rem
      exact ⟨2,by simp,s,[],.whileFalse (by omega),fun _ _ => rfl,fun _ _ => rfl,
        by simp [Arr],List.Perm.refl _,fun i => by simp [Sorted]⟩
    have pos := List.length_pos_iff.mpr empty
    let L := xs.take w
    let R := (xs.drop w).take w
    let T := (xs.drop w).drop w
    let K := L.length + R.length
    have llen : L.length = min w xs.length := List.length_take
    have rlen : R.length = min w (xs.length-L.length) := by
      simp only [R,List.length_take,List.length_drop,llen]
      omega
    have lengths : K + T.length = xs.length := by
      simp only [K,T,List.length_drop,llen,rlen]
      omega
    have nonempty : 0 < K := by unfold K; omega
    have shorter : T.length < xs.length := by omega
    obtain ⟨i,ic,u,init,um,us,ur,up⟩ :=
      hs P X Y (dropTape tape 1) s a d xs.length w pos ha hd hw hwr hb hr
    rw [← llen,← rlen] at ur up
    have ub := base_of_stable hb us
    have ux : Arr u a xs := by intro j hj; rw [um]; exact hx j hj
    have hL : Arr u a (L ++ xs.drop w) := by simpa only [L,List.take_append_drop] using ux
    obtain ⟨left,rest⟩ := split_arr hL
    have hR : Arr u (a+L.length) (R ++ T) := by
      simpa only [R,T,List.take_append_drop] using rest
    obtain ⟨right,tail⟩ := split_arr hR
    unfold Apart at sep
    have split : L.length + R.length = K := rfl
    obtain ⟨j,jc,v,run,vs,vf,vx⟩ :=
      hm P X Y (dropTape (dropTape tape 1) i) u L R a (a+L.length) d hn
        (by omega) (by omega) (by omega) (by unfold Apart; omega)
        (by unfold Apart; omega) ub ur left right
    have vb := base_of_stable ub vs
    have vp : PassRegs v (a+K) (d+K) T.length w := by
      unfold PassRegs at up ⊢
      rw [vs 18 (by omega),vs 19 (by omega),vs 20 (by omega),vs 21 (by omega)]
      omega
    have vt : Arr v (a+K) T := by
      rw [Nat.add_assoc] at tail
      exact frame_arr tail vf (by unfold Apart; omega)
    obtain ⟨k,kc,z,ys,loop,zs,zf,zx,zp,zr⟩ :=
      ih T shorter (dropTape tape (1+(i+j)+1)) v (a+K) (d+K)
        (by omega) (by omega) (by unfold Apart; omega) vb vp vt hrun.tail
    refine ⟨1+(i+j)+1+k,by omega,z,L.merge R (Charged.sumCmp X Y) ++ ys,
      .whileTrue (by omega) (.seq init run) loop,?_,?_,?_,hrun.cons_merge hw zp zr⟩
    · intro x hx'
      exact (zs x hx').trans ((vs x (by omega)).trans (us x hx'))
    · intro x hx'
      rw [zf x (by omega),vf x (by omega),um]
    · apply join_arr
      · exact frame_arr vx zf (by unfold Apart; rw [List.length_merge]; omega)
      · rw [List.length_merge]
        exact zx

end XYSort.RAM.MS



/-! Two bottom-up merge passes return the result to the original
array. The source and scratch bases do not change between rounds. -/
namespace XYSort.RAM.MS
variable {n : ℕ} {pass : Cmd} (P : Program) (X Y : Fin n → ℝ)

def roundPrep (a d : ℕ) : List Prim :=
  [.bin 18 .add a 9, .bin 19 .add d 9, .bin 20 .add 24 9, .bin 21 .add 25 9]

def sweep (pass : Cmd) (a d : ℕ) :=
  Cmd.seq (straight (roundPrep a d)) (.seq pass (.bin 25 .add 25 25))

def RoundRegs (s : Data) (a d l w : ℕ) : Prop :=
  s.reg 22 = a ∧ s.reg 23 = d ∧ s.reg 24 = l ∧ s.reg 25 = w

def Outside (s z : Data) (a d l : ℕ) : Prop :=
  ∀ j, (j < a ∨ a+l ≤ j) → (j < d ∨ d+l ≤ j) → z.mem j = s.mem j

private theorem roundPrep_spec (tape : ℕ → Fin (radix P n)) (s : Data)
    (i j : ℕ) (hi : 21 < i) (hj : 21 < j) (h : Base n s)
    (a d l w : ℕ) (ha : s.reg i = a) (hd : s.reg j = d)
    (hl : s.reg 24 = l) (hw : s.reg 25 = w)
    (sa : a+l < radix P n) (sd : d+l < radix P n) (sw : 2*w < radix P n) :
    ∃ z, Exec P X Y tape (straight (roundPrep i j)) s 4 z ∧ z.mem = s.mem ∧
        Stable s z 21 ∧ PassRegs z a d l w := by
  have ha' : a < radix P n := by omega
  have hd' : d < radix P n := by omega
  have hl' : l < radix P n := by omega
  have hw' : w < radix P n := by omega
  refine ⟨_,straight_exec P X Y (roundPrep i j) tape s,rfl,?_,?_⟩
  · intro k hk
    simp [roundPrep,calculate,Prim.eval,Data.write,show k ≠ 18 by omega,
      show k ≠ 19 by omega,show k ≠ 20 by omega,show k ≠ 21 by omega]
  · simp [PassRegs,roundPrep,calculate,Prim.eval,Data.write,Op.eval,show j ≠ 18 by omega,
      h.2.2,ha,hd,hl,hw,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hd',
      Nat.mod_eq_of_lt hl',Nat.mod_eq_of_lt hw']

private theorem exec_sweep (hp : PassSpec pass) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (i j : ℕ) (hi : 21 < i) (hj : 21 < j)
    (a d w : ℕ) (ha : s.reg i = a) (hd : s.reg j = d)
    (hl : s.reg 24 = xs.length) (hw : s.reg 25 = w)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 2*w < radix P n) (apart : Apart a xs.length d xs.length)
    (pw : 0 < w) (h : Base n s) (arr : Arr s a xs) (runs : Runs X Y w xs) :
    ∃ t ≤ 80*xs.length+7, ∃ z ys, Exec P X Y tape (sweep pass i j) s t z ∧
      (∀ r, (r < 2 ∨ r = 9 ∨ 21 < r) → r ≠ 25 → z.reg r = s.reg r) ∧
      z.reg 25 = 2*w ∧ Frame s z d xs.length ∧ Arr z d ys ∧ ys.Perm xs ∧ Runs X Y (2*w) ys := by
  obtain ⟨u,pre,mem,stable,regs⟩ := roundPrep_spec P X Y tape s i j hi hj h a d _ w ha hd hl hw sa sd sw
  have keep : Base n u := ⟨(stable _ (by decide)).trans h.1,
    (stable _ (by decide)).trans h.2.1,(stable _ (by decide)).trans h.2.2⟩
  have input : Arr u a xs := fun r hr => by rw [mem]; exact arr r hr
  obtain ⟨t,ht,z,ys,exec,st,fr,output,perm,next⟩ :=
    hp P X Y (dropTape tape 4) u xs a d w space sa sd apart pw (by omega) keep regs input runs
  have endw : z.reg 25 = w := (st _ (by decide)).trans ((stable _ (by decide)).trans hw)
  refine ⟨4+(t+1),by omega,_,ys,.seq pre (.seq exec (.prim _)),?_,?_,?_,output,perm,next⟩
  · intro r hr ne
    simp [Prim.eval,Data.write,ne,st r hr,stable r hr]
  · simp [Prim.eval,Data.write,Op.eval,endw,← two_mul,Nat.mod_eq_of_lt sw]
  · intro r hr
    exact (fr r hr).trans (congrFun mem r)

def doubleSweep (pass : Cmd) : Cmd := .seq (sweep pass 22 23) (sweep pass 23 22)

theorem double_correct (hp : PassSpec pass) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d w : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 4*w < radix P n) (apart : Apart a xs.length d xs.length)
    (pw : 0 < w) (h : Base n s) (reg : RoundRegs s a d xs.length w)
    (arr : Arr s a xs) (runs : Runs X Y w xs) :
    ∃ t ≤ 160*xs.length+14, ∃ z ys, Exec P X Y tape (doubleSweep pass) s t z ∧
      Stable s z 25 ∧ RoundRegs z a d xs.length (4*w) ∧ Outside s z a d xs.length ∧
      Arr z a ys ∧ ys.Perm xs ∧ Runs X Y (4*w) ys := by
  obtain ⟨ha,hd,hl,hw⟩ := reg
  obtain ⟨t,ht,u,ys,e,st,uw,frame,out,perm,next⟩ :=
    exec_sweep P X Y hp tape s xs 22 23 (by decide) (by decide) a d w ha hd hl hw
      space sa sd (by omega) apart pw h arr runs
  have base : Base n u := ⟨(st _ (by decide) (by decide)).trans h.1,
    (st _ (by decide) (by decide)).trans h.2.1,(st _ (by decide) (by decide)).trans h.2.2⟩
  have len := perm.length_eq
  obtain ⟨k,hk,z,vs,e',st',zw,frame',out',perm',next'⟩ :=
    exec_sweep P X Y hp (dropTape tape t) u ys 23 22 (by decide) (by decide) d a (2*w)
      ((st _ (by decide) (by decide)).trans hd) ((st _ (by decide) (by decide)).trans ha)
      ((st _ (by decide) (by decide)).trans (hl.trans len.symm)) uw space
      (by omega) (by omega) (by omega) (by unfold Apart at *; omega) (by omega) base out next
  rw [len] at frame'
  rw [show 2*(2*w) = 4*w by omega] at zw next'
  have same : ∀ r, (r < 2 ∨ r = 9 ∨ 21 < r) → r ≠ 25 → z.reg r = s.reg r :=
    fun r hr ne => (st' r hr ne).trans (st r hr ne)
  exact ⟨t+k,by omega,z,vs,.seq e e',fun r hr => same r (by omega) (by omega),
    ⟨(same _ (by decide) (by decide)).trans ha,(same _ (by decide) (by decide)).trans hd,
      (same _ (by decide) (by decide)).trans hl,zw⟩,
    fun i ia id => (frame' i ia).trans (frame i id),out',perm'.trans perm,next'⟩
end XYSort.RAM.MS


/-! Initialize the two array pointers, the length and the initial run width,
then store the row-major cell numbers in the first array. -/
namespace XYSort.RAM.MS

def fillSetup : List Prim :=
  [.const 1 1, .const 9 0, .bin 24 .mul 0 0, .bin 22 .add 1 24, .bin 23 .add 22 24,
   .const 25 1, .const 26 0, .bin 27 .sub 24 1]

def fillBody : List Prim := [.bin 28 .add 22 26, .store 28 26]

def fillCmd : Cmd :=
  .seq (straight fillSetup) (rangeLoop 26 27 1 (straight fillBody))

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

private def FillRegs (n : ℕ) (a : Data) : Prop :=
  Base n a ∧ a.reg 22 = 1+n^2 ∧ a.reg 23 = 1+2*n^2 ∧ a.reg 24 = n^2 ∧ a.reg 25 = 1

private theorem fill_setup (hn : 0 < n^2) (space : 1+n^2+n^2 < radix P n)
    (h0 : s.reg 0 = n) :
    ∃ z, Exec P X Y tape (straight fillSetup) s 8 z ∧
      FillRegs n z ∧ z.reg 26 = 0 ∧ z.reg 27 = n^2-1 := by
  have hone : 1 < radix P n := by omega
  have hsquare : n^2 < radix P n := by omega
  have hbase : 1+n^2 < radix P n := by omega
  have hsub : (n^2+radix P n-1) % radix P n = n^2-1 := by
    rw [show n^2+radix P n-1 = radix P n+(n^2-1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y fillSetup tape s,?_⟩
  simp (config := {decide := true}) only [FillRegs, Base, fillSetup, calculate, Prim.eval,
    Data.write, Op.eval, if_true, if_false, h0, ← pow_two, Nat.mod_eq_of_lt hone,
    Nat.mod_eq_of_lt hsquare, Nat.mod_eq_of_lt hbase, Nat.mod_eq_of_lt space, hsub,
    Nat.zero_mod, and_self, true_and, and_true]
  omega

/-- All n² identifiers are written once, without assumptions on initial memory
or on registers other than the input size. The exact cost is 5n²+10 steps. -/
theorem fill_correct (hn : 0 < n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n) :
    ∃ t ≤ 30*n^2, ∃ z, Exec P X Y tape fillCmd s t z ∧ Base n z ∧
      z.reg 22 = 1+n^2 ∧ z.reg 23 = 1+2*n^2 ∧ z.reg 24 = n^2 ∧ z.reg 25 = 1 ∧
      Arr z (1+n^2) (List.ofFn (indexCell n).symm) := by
  have space := emit_space (n := n) P (by omega)
  have hn2 : 0 < n^2 := Nat.pow_pos hn
  obtain ⟨a,init,regs,a26,a27⟩ := fill_setup P X Y tape s hn2 space h0
  let I := fun (i : ℕ) (b : Data) => FillRegs n b ∧ ∀ j < i, b.mem (1+n^2+j) = j
  have hI : I 0 a := ⟨regs,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  have step (i : ℕ) (hi : i < n^2) (b : Data) (w : ℕ → Fin (radix P n))
      (b26 : b.reg 26 = 0+i) (b27 : b.reg 27 = 0+n^2-1) (b1 : b.reg 1 = 1)
      (inv : I i b) :
      ∃ d, Exec P X Y w (straight fillBody) b 2 d ∧
        d.reg 26 = 0+i ∧ d.reg 27 = 0+n^2-1 ∧ d.reg 1 = 1 ∧
        I (i+1) (d.write (radix P n) 26 (0+i+1)) := by
    obtain ⟨hb,prev⟩ := inv
    have fits : 1+n^2+i < radix P n := by omega
    refine ⟨_,straight_exec P X Y fillBody w b,b26,b27,b1,hb,?_⟩
    intro j hj
    simp (config := {decide := true}) only [fillBody,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,hb.2.1,b26,Nat.zero_add,Nat.mod_eq_of_lt fits]
    by_cases he : j = i
    · subst j
      rw [if_pos rfl]
    · rw [if_neg (by omega),prev j (by omega)]
  obtain ⟨z,loop,_,_,_,⟨base,r22,r23,r24,r25⟩,ids⟩ :=
    exec_range P X Y (dropTape tape 8) a (straight fillBody) I 2
      (cur := 26) (last := 27) (one := 1) (base := 0) (m := n^2)
      (by decide) (by decide) (by omega) (by omega) a26 (by omega) regs.1.2.1 hI step
  refine ⟨8+((2+3)*n^2+2),by omega,z,.seq init loop,base,r22,r23,r24,r25,?_⟩
  intro i hi
  rw [List.getElem_ofFn,Equiv.apply_symm_apply]
  exact ids i (by simpa using hi)

end XYSort.RAM.MS



namespace XYSort.RAM.MS
variable {n : ℕ}

/-- Strict increase in the tie-broken rank ensures that n² stored cells
enumerate the entire grid and their real sums are nondecreasing. -/
theorem ready_of_f (X Y : Fin n → ℝ) (s : Data) (h0 : s.reg 0 = n)
    (f : Fin (n^2) → Cell n) (strict : StrictMono (trueRank X Y ∘ f))
    (mem : ∀ i, s.mem (1+n^2+i.val) = (indexCell n (f i)).val) : Ready X Y s := by
  have inj : Function.Injective f := fun _ _ h => strict.injective (congrArg (trueRank X Y) h)
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,Fintype.card_congr (indexCell n).symm⟩
  refine ⟨h0,Equiv.ofBijective f bij,?_,mem⟩
  intro i j hij
  rcases hij.eq_or_lt with h|h
  · subst j
    exact le_rfl
  rcases (trueRank_lt_iff X Y (f i) (f j)).mp (strict h) with low|tie
  · exact low.le
  · exact tie.1.le

/-- A sorted permutation of the row-major enumeration is ready for emission. -/
theorem ready_of_sort (X Y : Fin n → ℝ) (s : Data) (xs : List (Cell n)) (h0 : s.reg 0 = n)
    (arr : Arr s (1+n^2) xs) (perm : xs.Perm (List.ofFn (indexCell n).symm))
    (sort : Sorted X Y xs) : Ready X Y s := by
  have len : xs.length = n^2 := perm.length_eq.trans List.length_ofFn
  have nd : xs.Nodup := perm.nodup_iff.mpr
    (List.nodup_ofFn_ofInjective (indexCell n).symm.injective)
  have strict : xs.Pairwise (fun a b => trueRank X Y a < trueRank X Y b) := by
    unfold Sorted at sort
    apply (sort.and nd).imp
    intro a b h
    exact lt_of_le_of_ne h.1 ((trueRank_inj X Y).ne h.2)
  let f := fun i : Fin (n^2) => xs.get (Fin.cast len.symm i)
  apply ready_of_f X Y s h0 f
  · intro i j h
    exact List.pairwise_iff_get.mp strict _ _ ((Fin.cast_lt_cast len.symm).mpr h)
  · intro i
    exact arr i.val (Fin.cast len.symm i).isLt

end XYSort.RAM.MS


/-! A single RAM sorting subroutine for any segment of cell IDs. Each
iteration makes two merge passes, so the result always occupies the input
segment. Memory outside this segment and the scratch segment is preserved. -/
namespace XYSort.RAM.MS
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

def pass : Cmd := passCmd setupCmd mergeCmd
def sort : Cmd := .whileLE 25 24 (doubleSweep pass)

theorem pass_spec : PassSpec pass := pass_correct setup_correct merge_correct

private theorem sort_aux (k : ℕ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d w : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 4*xs.length < radix P n) (apart : Apart a xs.length d xs.length)
    (pw : 0 < w) (h : Base n s) (reg : RoundRegs s a d xs.length w)
    (arr : Arr s a xs) (runs : Runs X Y w xs) (remaining : xs.length < 2^k*w) :
    ∃ t ≤ (160*xs.length+16)*k+2, ∃ z ys, Exec P X Y tape sort s t z ∧
      Stable s z 25 ∧ Outside s z a d xs.length ∧ Arr z a ys ∧ ys.Perm xs ∧ Sorted X Y ys := by
  induction k generalizing w s xs tape with
  | zero =>
    rw [pow_zero,one_mul] at remaining
    have stop : ¬s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; omega
    exact ⟨2,by omega,s,xs,.whileFalse stop,fun _ _ => rfl,fun _ _ _ => rfl,
      arr,.refl _,runs.sorted remaining.le⟩
  | succ k ih =>
    by_cases more : w ≤ xs.length
    · have go : s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; exact more
      obtain ⟨t,ht,u,ys,e,st,r,fr,out,perm,next⟩ := double_correct P X Y pass_spec (dropTape tape 1)
        s xs a d w space sa sd (by omega) apart pw h reg arr runs
      have len := perm.length_eq
      have base : Base n u := ⟨(st _ (by decide)).trans h.1,
        (st _ (by decide)).trans h.2.1,(st _ (by decide)).trans h.2.2⟩
      have rem : ys.length < 2^k*(4*w) := by
        rw [len]
        rw [pow_succ,Nat.mul_assoc] at remaining
        exact remaining.trans_le (Nat.mul_le_mul_left _ (by omega))
      obtain ⟨v,hv,z,zs,exec,stable,frame,f,prm,done⟩ :=
        ih (dropTape tape (1+t+1)) u ys (4*w) (by rwa [len]) (by rwa [len]) (by rwa [len])
          (by rwa [len]) (by omega) base (by rwa [len]) out next rem
      rw [len] at frame hv
      refine ⟨1+t+1+v,?_,z,zs,.whileTrue go e exec,fun i hi => (stable i hi).trans (st i hi),
        fun i ia id => (frame i ia id).trans (fr i ia id),f,prm.trans perm,done⟩
      rw [Nat.mul_succ]
      omega
    · have stop : ¬s.reg 25 ≤ s.reg 24 := by rw [reg.2.2.2,reg.2.2.1]; exact more
      exact ⟨2,by omega,s,xs,.whileFalse stop,fun _ _ => rfl,fun _ _ _ => rfl,
        arr,.refl _,runs.sorted (by omega)⟩

theorem sort_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (xs : List (Cell n)) (a d : ℕ)
    (space : n^2 ≤ radix P n) (sa : a+xs.length < radix P n) (sd : d+xs.length < radix P n)
    (sw : 4*xs.length < radix P n) (apart : Apart a xs.length d xs.length)
    (h : Base n s) (reg : RoundRegs s a d xs.length 1)
    (arr : Arr s a xs) :
    ∃ t ≤ (160*xs.length+16)*(Nat.log 2 xs.length+1)+2, ∃ z ys, Exec P X Y tape sort s t z ∧
      Stable s z 25 ∧ Outside s z a d xs.length ∧ Arr z a ys ∧ ys.Perm xs ∧ Sorted X Y ys := by
  exact sort_aux P X Y _ tape s xs a d 1 space sa sd sw apart (by decide) h reg arr
    (Runs.one _ _ _) (by rw [mul_one]; exact Nat.lt_pow_succ_log_self (by decide) _)

def fallback : Cmd := .seq fillCmd sort

theorem space_four (hn : 0 < n) (hf : 15 ≤ P.factor) : 4*n^2 < radix P n := by
  have h : 4 ≤ (n+1)^2 := by nlinarith
  calc
    _ ≤ (n+1)^2*(n+1)^2 := Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) _)
    _ = (n+1)^4 := by ring
    _ ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ < _ := radix_lower P n

/-- On every tape, from arbitrary memory and scratch registers, list all
cells in row-major order, sort, and prepare for output. -/
theorem fallback_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (hn : 0 < n) (hf : 15 ≤ P.factor) (h0 : s.reg 0 = n) :
    ∃ t ≤ 400*(n^2*(Nat.log 2 n+1)), ∃ z, Exec P X Y tape fallback s t z ∧ Ready X Y z := by
  have sz : 0 < n^2 := by positivity
  obtain ⟨t,ht,u,fill,base,a,d,l,w,arr⟩ := fill_correct P X Y tape s hn hf h0
  let xs := List.ofFn (indexCell n).symm
  have len : xs.length = n^2 := List.length_ofFn
  have space := space_four P hn hf
  have reg : RoundRegs u (1+n^2) (1+2*n^2) xs.length 1 := ⟨a,d,l.trans len.symm,w⟩
  obtain ⟨v,hv,z,ys,exec,stable,_,out,perm,sorted⟩ :=
    sort_correct P X Y (dropTape tape t) u xs (1+n^2) (1+2*n^2)
      (by omega) (by omega) (by omega) (by omega) (by unfold Apart; omega) base reg arr
  refine ⟨t+v,?_,z,.seq fill exec,ready_of_sort X Y z ys
    ((stable _ (by decide)).trans base.1) out perm sorted⟩
  rw [len] at hv
  have lg : Nat.log 2 (n^2) < (Nat.log 2 n+1)*2 := by
    apply Nat.log_lt_of_lt_pow sz.ne'
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
  have time := Nat.mul_le_mul (show 160*n^2+16 ≤ 176*n^2 by omega) (show Nat.log 2 (n^2)+1 ≤ (Nat.log 2 n+1)*2 from lg)
  rw [show 176*n^2*((Nat.log 2 n+1)*2) = 352*(n^2*(Nat.log 2 n+1)) by ring] at time
  have large : n^2 ≤ n^2*(Nat.log 2 n+1) := Nat.le_mul_of_pos_right (n^2) (Nat.succ_pos (Nat.log 2 n))
  omega

end XYSort.RAM.MS


/-! Deterministic fallback on the submitted word RAM. -/
namespace XYSort.RAM
open Finset

def ordinary : Program := (guardedOutput MS.fallback).program 15

theorem ordinary_run {n : ℕ} (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix ordinary n)) :
    ∃ t ≤ 422*(n^2*(Nat.log 2 n+1))+1,
      halted ordinary (run ordinary X Y tape t) = true ∧
      sortedOutput X Y (run ordinary X Y tape t) := by
  by_cases small : n = 0
  · subst n
    obtain ⟨e,valid⟩ := guarded_zero (P:=ordinary) X Y tape MS.fallback
    obtain ⟨eq,h⟩ := e.run_eq
    exact ⟨1,by omega,h,eq.symm ▸ valid _⟩
  have pos : 0 < n := by omega
  have hf : 15 ≤ ordinary.factor := by exact le_rfl
  obtain ⟨t,ht,s,exec,ok⟩ := MS.fallback_correct ordinary X Y (dropTape tape 1) (initial n)
    pos hf (by simp [initial,start])
  obtain ⟨z,runz,ready⟩ := guarded_positive (tape:=tape) (by omega) pos exec ok
  obtain ⟨eq,h⟩ := runz.run_eq
  refine ⟨_,?_,h,?_⟩
  · have low : n^2 ≤ n^2*(Nat.log 2 n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have sq : 0 < n^2 := by positivity
    unfold emitTime
    omega
  · unfold ordinary
    rw [eq]
    exact ready _

/-- Uniform unconditional sorting in O(n² log n) worst-case instructions. -/
theorem ordinary_verified : lasVegas ordinary ∧
    ∀ (n : ℕ) (X Y : Fin n → ℝ),
      meanAtMost ordinary X Y (422*(n^2*(Nat.log 2 n+1))+1) ∧
      tailProb ordinary X Y (422*(n^2*(Nat.log 2 n+1))+1) = 0 := by
  have ok (n : ℕ) (X Y : Fin n → ℝ) :
      meanAtMost ordinary X Y (422*(n^2*(Nat.log 2 n+1))+1) ∧
      tailProb ordinary X Y (422*(n^2*(Nat.log 2 n+1))+1) = 0 := by
    have hz : tailProb ordinary X Y (422*(n^2*(Nat.log 2 n+1))+1) = 0 := by
      apply tail_zero
      intro tape
      obtain ⟨t,ht,h,_⟩ := ordinary_run X Y tape
      exact ⟨t,ht,h⟩
    refine ⟨fun t => ?_,hz⟩
    have hb := truncated_bound ordinary X Y (422*(n^2*(Nat.log 2 n+1))+1) _ t hz
    rw [hz,mul_zero,add_zero] at hb
    exact hb
  refine ⟨?_,ok⟩
  intro n X Y
  refine ⟨radix_output_space ordinary n le_rfl,?_,_,(ok n X Y).1⟩
  intro tape t done
  obtain ⟨u,_,stop,valid⟩ := ordinary_run X Y tape
  rcases le_total t u with h | h
  · rw [← run_halted ordinary X Y tape done h]
    exact valid
  · rw [run_halted ordinary X Y tape stop h]
    exact valid

end XYSort.RAM

theorem solution : ∃ P : Program, lasVegas P ∧ ∀ (n : ℕ) (X Y : Fin n → ℝ),
    meanAtMost P X Y (422*(n^2*(Nat.log 2 n+1))+1) ∧
    tailProb P X Y (422*(n^2*(Nat.log 2 n+1))+1) = 0 := by
  exact ⟨RAM.ordinary, RAM.ordinary_verified⟩
