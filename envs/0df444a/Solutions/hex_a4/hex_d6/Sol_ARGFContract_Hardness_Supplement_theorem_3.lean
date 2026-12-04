-- Prove2me | solution 1 for ARGFContract.Hardness.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:26:58.694611+00:00
-- url     : https://prove2.me/submissions/fbfa32f6-362c-4f48-bcd8-61ae9e3b7e35

import Mathlib
import Definitions.hex_15.hex_41.Def_ARGFContract_Hardness_Supplement_OracleMachine
import Definitions.hex_aa.hex_1d.Def_ARGFContract_Hardness_Supplement_Prefixes
import Definitions.hex_5b.hex_71.Def_ARGFContract_Hardness_ARGF

section
/-! A small structured language compiled to the value-oracle real RAM, with
Hoare-style rules that carry step bounds. -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement

/-- A machine state without the program counter. -/
structure Mem (n : ℕ) where
  r : ℕ → ℝ
  p : ℕ → ℤ
  m : ℤ → ℝ
  im : ℤ → ℤ
  w : Finset (Fin n)
  q : List (Finset (Fin n))

def toState {n : ℕ} (pc : ℕ) (M : Mem n) : OracleState n :=
  ⟨⟨pc, M.r, M.p, M.m⟩, M.im, M.w, M.q⟩

/-- Effect of a straight-line instruction. -/
noncomputable def exec {n : ℕ} (f : Finset (Fin n) → ℝ) (i : OracleInstr) (M : Mem n) : Mem n :=
  match i with
  | .core (.const d c) => { M with r := Function.update M.r d c }
  | .core (.add d a b) => { M with r := Function.update M.r d (M.r a + M.r b) }
  | .core (.sub d a b) => { M with r := Function.update M.r d (M.r a - M.r b) }
  | .core (.mul d a b) => { M with r := Function.update M.r d (M.r a * M.r b) }
  | .core (.div d a b) => { M with r := Function.update M.r d (M.r a / M.r b) }
  | .core (.load d a) => { M with r := Function.update M.r d (M.m (M.p a)) }
  | .core (.store a s) => { M with m := Function.update M.m (M.p a) (M.r s) }
  | .core (.pset d c) => { M with p := Function.update M.p d c }
  | .core (.pcopy d a) => { M with p := Function.update M.p d (M.p a) }
  | .core (.pinc d) => { M with p := Function.update M.p d (M.p d + 1) }
  | .core (.pdec d) => { M with p := Function.update M.p d (M.p d - 1) }
  | .padd d a b => { M with p := Function.update M.p d (M.p a + M.p b) }
  | .psub d a b => { M with p := Function.update M.p d (M.p a - M.p b) }
  | .iload d a => { M with p := Function.update M.p d (M.im (M.p a)) }
  | .istore a b => { M with im := Function.update M.im (M.p a) (M.p b) }
  | .ptoReal d a => { M with r := Function.update M.r d (M.p a : ℝ) }
  | .insertAgent e =>
      match agentAt n (M.p e) with
      | some j => { M with w := insert j M.w }
      | none => M
  | .eraseAgent e =>
      match agentAt n (M.p e) with
      | some j => { M with w := M.w.erase j }
      | none => M
  | .query d => { M with r := Function.update M.r d (f M.w), q := M.q ++ [M.w] }
  | _ => M

def straight : OracleInstr → Prop
  | .core (.jle _ _) => False
  | .core (.pjle _ _ _) => False
  | .core .accept => False
  | .core .reject => False
  | .halt => False
  | _ => True

instance : DecidablePred straight := fun i => by
  unfold straight; split <;> infer_instance

theorem step_straight {n : ℕ} (prog : OracleProgram) (f : Finset (Fin n) → ℝ) (pc : ℕ)
    (M : Mem n) (i : OracleInstr) (hs : straight i) (h : prog[pc]? = some i) :
    oracleStep prog f (toState pc M) = toState (pc + 1) (exec f i M) := by
  unfold oracleStep
  simp only [toState, h]
  cases i with
  | core j =>
    cases j <;> first | exact absurd hs id | simp [exec, SmaleNinth.RAMStep]
  | halt => exact absurd hs id
  | insertAgent e =>
    simp only [exec]
    cases agentAt n (M.p e) <;> rfl
  | eraseAgent e =>
    simp only [exec]
    cases agentAt n (M.p e) <;> rfl
  | _ => rfl

theorem step_pjle {n : ℕ} (prog : OracleProgram) (f : Finset (Fin n) → ℝ) (pc : ℕ)
    (M : Mem n) (a b t : ℕ) (h : prog[pc]? = some (.core (.pjle a b t))) :
    oracleStep prog f (toState pc M) = toState (if M.p a ≤ M.p b then t else pc + 1) M := by
  unfold oracleStep
  simp only [toState, h]
  rfl

theorem step_jle {n : ℕ} (prog : OracleProgram) (f : Finset (Fin n) → ℝ) (pc : ℕ)
    (M : Mem n) (a t : ℕ) (h : prog[pc]? = some (.core (.jle a t))) :
    oracleStep prog f (toState pc M) = toState (if M.r a ≤ 0 then t else pc + 1) M := by
  unfold oracleStep
  simp only [toState, h]
  rfl

inductive Stmt where
  | blk (l : List OracleInstr)
  | seq (a b : Stmt)
  | ifp (x y : ℕ) (t e : Stmt)
  | ifr (x : ℕ) (t e : Stmt)
  | whl (x y : ℕ) (body : Stmt)

namespace Stmt

def len : Stmt → ℕ
  | blk l => l.length
  | seq a b => a.len + b.len
  | ifp _ _ t e => e.len + t.len + 2
  | ifr _ t e => e.len + t.len + 2
  | whl _ _ b => b.len + 2

def compile : Stmt → ℕ → List OracleInstr
  | blk l, _ => l
  | seq a b, base => a.compile base ++ b.compile (base + a.len)
  | ifp x y t e, base =>
      OracleInstr.core (.pjle x y (base + e.len + 2)) :: (e.compile (base + 1) ++
        OracleInstr.core (.pjle 0 0 (base + (e.len + t.len + 2))) :: t.compile (base + e.len + 2))
  | ifr x t e, base =>
      OracleInstr.core (.jle x (base + e.len + 2)) :: (e.compile (base + 1) ++
        OracleInstr.core (.pjle 0 0 (base + (e.len + t.len + 2))) :: t.compile (base + e.len + 2))
  | whl x y b, base =>
      OracleInstr.core (.pjle y x (base + (b.len + 2))) :: (b.compile (base + 1) ++
        [OracleInstr.core (.pjle 0 0 base)])

theorem length_compile (c : Stmt) : ∀ base, (c.compile base).length = c.len := by
  induction c with
  | blk l => intro; rfl
  | seq a b iha ihb => intro base; simp [compile, len, iha, ihb]
  | ifp x y t e iht ihe => intro base; simp [compile, len, iht, ihe]; omega
  | ifr x t e iht ihe => intro base; simp [compile, len, iht, ihe]; omega
  | whl x y b ih => intro base; simp [compile, len, ih]

/-- All straight-line instructions of `c` satisfy `A`, and `c` only uses straight blocks. -/
def Adm : Stmt → Prop
  | blk l => Admissible l
  | seq a b => a.Adm ∧ b.Adm
  | ifp _ _ t e => t.Adm ∧ e.Adm
  | ifr _ t e => t.Adm ∧ e.Adm
  | whl _ _ b => b.Adm

end Stmt

theorem adm_append {a b : OracleProgram} (ha : Admissible a) (hb : Admissible b) :
    Admissible (a ++ b) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact ha i h
  · exact hb i h

theorem adm_cons {i : OracleInstr} {b : OracleProgram} (ha : Admissible [i]) (hb : Admissible b) :
    Admissible (i :: b) := adm_append ha hb

theorem adm_pjle (a b t : ℕ) : Admissible [.core (.pjle a b t)] := by
  intro i hi; simp only [List.mem_singleton] at hi; subst hi; trivial

theorem adm_jle (a t : ℕ) : Admissible [.core (.jle a t)] := by
  intro i hi; simp only [List.mem_singleton] at hi; subst hi; trivial

theorem adm_compile (c : Stmt) : c.Adm → ∀ base, Admissible (c.compile base) := by
  induction c with
  | blk l => intro h _; exact h
  | seq a b iha ihb => intro h base; exact adm_append (iha h.1 _) (ihb h.2 _)
  | ifp x y t e iht ihe =>
    intro h base
    exact adm_cons (adm_pjle _ _ _) (adm_append (ihe h.2 _) (adm_cons (adm_pjle _ _ _) (iht h.1 _)))
  | ifr x t e iht ihe =>
    intro h base
    exact adm_cons (adm_jle _ _) (adm_append (ihe h.2 _) (adm_cons (adm_pjle _ _ _) (iht h.1 _)))
  | whl x y b ih =>
    intro h base
    exact adm_cons (adm_pjle _ _ _) (adm_append (ih h _) (adm_pjle _ _ _))

def CodeAt (prog : OracleProgram) (base : ℕ) (l : List OracleInstr) : Prop :=
  ∀ i, i < l.length → prog[base + i]? = l[i]?

theorem CodeAt.left {prog base a b} (h : CodeAt prog base (a ++ b)) : CodeAt prog base a := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem CodeAt.right {prog base a b} (h : CodeAt prog base (a ++ b)) :
    CodeAt prog (base + a.length) b := by
  intro i hi
  rw [Nat.add_assoc, h (a.length + i) (by simp; omega),
    List.getElem?_append_right (by omega)]
  simp

theorem CodeAt.head {prog base x l} (h : CodeAt prog base (x :: l)) : prog[base]? = some x := by
  simpa using h 0 (by simp)

theorem CodeAt.tail {prog base x l} (h : CodeAt prog base (x :: l)) :
    CodeAt prog (base + 1) l := CodeAt.right (a := [x]) h

variable {n : ℕ} {f : Finset (Fin n) → ℝ}

/-- From `M`, the statement `c` finishes within `T` steps in a state satisfying `Q`. -/
def Tri (f : Finset (Fin n) → ℝ) (c : Stmt) (M : Mem n) (T : ℕ) (Q : Mem n → Prop) : Prop :=
  ∀ (prog : OracleProgram) (base : ℕ), CodeAt prog base (c.compile base) →
    ∃ t ≤ T, ∃ M', oracleRun prog f (toState base M) t = toState (base + c.len) M' ∧ Q M'

theorem run_add (prog : OracleProgram) (s : OracleState n) (a b : ℕ) :
    oracleRun prog f s (a + b) = oracleRun prog f (oracleRun prog f s a) b := by
  unfold oracleRun
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem run_one (prog : OracleProgram) (s : OracleState n) :
    oracleRun prog f s 1 = oracleStep prog f s := rfl

theorem tri_mono {c : Stmt} {M : Mem n} {T T' : ℕ} {Q Q' : Mem n → Prop}
    (h : Tri f c M T Q) (hT : T ≤ T') (hQ : ∀ M', Q M' → Q' M') : Tri f c M T' Q' := by
  intro prog base hc
  obtain ⟨t, ht, M', hr, hq⟩ := h prog base hc
  exact ⟨t, le_trans ht hT, M', hr, hQ _ hq⟩

noncomputable def execL (f : Finset (Fin n) → ℝ) (l : List OracleInstr) (M : Mem n) : Mem n :=
  l.foldl (fun M i => exec f i M) M

theorem run_blk (prog : OracleProgram) (l : List OracleInstr) :
    ∀ (base : ℕ) (M : Mem n), (∀ i ∈ l, straight i) → CodeAt prog base l →
      oracleRun prog f (toState base M) l.length = toState (base + l.length) (execL f l M) := by
  induction l with
  | nil => intro base M _ _; rfl
  | cons x l ih =>
    intro base M hs hc
    rw [List.length_cons, Nat.add_comm l.length 1, run_add, run_one,
      step_straight prog f base M x (hs x List.mem_cons_self) hc.head,
      ih (base + 1) _ (fun i hi => hs i (List.mem_cons_of_mem _ hi)) hc.tail, Nat.add_assoc]
    rfl

theorem tri_blk {l : List OracleInstr} {M : Mem n} {Q : Mem n → Prop}
    (hs : ∀ i ∈ l, straight i) (h : Q (execL f l M)) : Tri f (.blk l) M l.length Q := by
  intro prog base hc
  exact ⟨l.length, le_rfl, _, run_blk prog l base M hs hc, h⟩

theorem tri_seq {a b : Stmt} {M : Mem n} {T1 T2 : ℕ} {Q : Mem n → Prop}
    (h : Tri f a M T1 (fun M1 => Tri f b M1 T2 Q)) : Tri f (.seq a b) M (T1 + T2) Q := by
  intro prog base hc
  have hc1 : CodeAt prog base (a.compile base) := CodeAt.left hc
  have hc2 : CodeAt prog (base + a.len) (b.compile (base + a.len)) := by
    have := CodeAt.right (a := a.compile base) hc
    rwa [Stmt.length_compile] at this
  obtain ⟨t1, ht1, M1, hr1, h1⟩ := h prog base hc1
  obtain ⟨t2, ht2, M2, hr2, h2⟩ := h1 prog _ hc2
  refine ⟨t1 + t2, by omega, M2, ?_, h2⟩
  rw [run_add, hr1, hr2, Stmt.len, Nat.add_assoc]

theorem tri_ifp {x y : ℕ} {t e : Stmt} {M : Mem n} {T : ℕ} {Q : Mem n → Prop}
    (ht : M.p x ≤ M.p y → Tri f t M T Q) (he : ¬ M.p x ≤ M.p y → Tri f e M T Q) :
    Tri f (.ifp x y t e) M (T + 2) Q := by
  intro prog base hc
  unfold Stmt.compile at hc
  have h0 := step_pjle prog f base M x y _ hc.head
  have hr := hc.tail
  have hce : CodeAt prog (base + 1) (e.compile (base + 1)) := CodeAt.left hr
  have hr2 := CodeAt.right (a := e.compile (base + 1)) hr
  rw [Stmt.length_compile] at hr2
  have hct : CodeAt prog (base + e.len + 2) (t.compile (base + e.len + 2)) := by
    have := hr2.tail
    rwa [show base + 1 + e.len + 1 = base + e.len + 2 by omega] at this
  by_cases h : M.p x ≤ M.p y
  · obtain ⟨t1, ht1, M1, hr1, h1⟩ := ht h prog _ hct
    refine ⟨1 + t1, by omega, M1, ?_, h1⟩
    rw [run_add, run_one, h0, if_pos h, hr1]
    simp only [Stmt.len]
    congr 1; omega
  · obtain ⟨t1, ht1, M1, hr1, h1⟩ := he h prog _ hce
    refine ⟨1 + t1 + 1, by omega, M1, ?_, h1⟩
    have e1 : oracleRun prog f (toState base M) 1 = toState (base + 1) M := by
      rw [run_one, h0, if_neg h]
    have e2 : oracleRun prog f (toState (base + 1 + e.len) M1) 1 =
        toState (base + (e.len + t.len + 2)) M1 := by
      rw [run_one, step_pjle prog f _ M1 0 0 _ hr2.head, if_pos le_rfl]
    rw [run_add, run_add, e1, hr1, e2]
    simp only [Stmt.len]

theorem tri_ifr {x : ℕ} {t e : Stmt} {M : Mem n} {T : ℕ} {Q : Mem n → Prop}
    (ht : M.r x ≤ 0 → Tri f t M T Q) (he : ¬ M.r x ≤ 0 → Tri f e M T Q) :
    Tri f (.ifr x t e) M (T + 2) Q := by
  intro prog base hc
  unfold Stmt.compile at hc
  have h0 := step_jle prog f base M x _ hc.head
  have hr := hc.tail
  have hce : CodeAt prog (base + 1) (e.compile (base + 1)) := CodeAt.left hr
  have hr2 := CodeAt.right (a := e.compile (base + 1)) hr
  rw [Stmt.length_compile] at hr2
  have hct : CodeAt prog (base + e.len + 2) (t.compile (base + e.len + 2)) := by
    have := hr2.tail
    rwa [show base + 1 + e.len + 1 = base + e.len + 2 by omega] at this
  by_cases h : M.r x ≤ 0
  · obtain ⟨t1, ht1, M1, hr1, h1⟩ := ht h prog _ hct
    refine ⟨1 + t1, by omega, M1, ?_, h1⟩
    rw [run_add, run_one, h0, if_pos h, hr1]
    simp only [Stmt.len]
    congr 1; omega
  · obtain ⟨t1, ht1, M1, hr1, h1⟩ := he h prog _ hce
    refine ⟨1 + t1 + 1, by omega, M1, ?_, h1⟩
    have e1 : oracleRun prog f (toState base M) 1 = toState (base + 1) M := by
      rw [run_one, h0, if_neg h]
    have e2 : oracleRun prog f (toState (base + 1 + e.len) M1) 1 =
        toState (base + (e.len + t.len + 2)) M1 := by
      rw [run_one, step_pjle prog f _ M1 0 0 _ hr2.head, if_pos le_rfl]
    rw [run_add, run_add, e1, hr1, e2]
    simp only [Stmt.len]

/-- Loop rule: `V` is a potential which pays for each iteration. -/
theorem tri_whl {x y : ℕ} {body : Stmt} {M : Mem n} {Q : Mem n → Prop}
    (I : Mem n → Prop) (V : Mem n → ℕ)
    (hexit : ∀ M, I M → ¬ M.p x < M.p y → Q M)
    (hbody : ∀ M, I M → M.p x < M.p y →
      ∃ T, Tri f body M T (fun M' => I M' ∧ V M' + T + 2 ≤ V M))
    (hI : I M) : Tri f (.whl x y body) M (V M + 1) Q := by
  intro prog base hc
  unfold Stmt.compile at hc
  have hr := hc.tail
  have hcb : CodeAt prog (base + 1) (body.compile (base + 1)) := CodeAt.left hr
  have hr2 := CodeAt.right (a := body.compile (base + 1)) hr
  rw [Stmt.length_compile] at hr2
  suffices H : ∀ k (M : Mem n), V M ≤ k → I M → ∃ t ≤ V M + 1, ∃ M',
      oracleRun prog f (toState base M) t = toState (base + (body.len + 2)) M' ∧ Q M' by
    simpa only [Stmt.len] using H (V M) M le_rfl hI
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M hk hI
    have h0 := step_pjle prog f base M y x _ hc.head
    by_cases h : M.p x < M.p y
    · obtain ⟨T, hT⟩ := hbody M hI h
      obtain ⟨t1, ht1, M1, hr1, hI1, hV⟩ := hT prog _ hcb
      obtain ⟨t2, ht2, M2, hr2', hq⟩ := ih (V M1) (by omega) M1 le_rfl hI1
      refine ⟨1 + t1 + 1 + t2, by omega, M2, ?_, hq⟩
      have e1 : oracleRun prog f (toState base M) 1 = toState (base + 1) M := by
        rw [run_one, h0, if_neg (by omega)]
      have e2 : oracleRun prog f (toState (base + 1 + body.len) M1) 1 = toState base M1 := by
        rw [run_one, step_pjle prog f _ M1 0 0 _ hr2.head, if_pos le_rfl]
      rw [run_add, run_add, run_add, e1, hr1, e2, hr2']
    · refine ⟨1, by omega, M, ?_, hexit M hI h⟩
      rw [run_one, h0, if_pos (by omega)]

/-- The complete program for a statement. -/
def progOf (c : Stmt) : OracleProgram := c.compile 0 ++ [.halt]

theorem adm_progOf (c : Stmt) (h : c.Adm) : Admissible (progOf c) := by
  refine adm_append (adm_compile c h 0) ?_
  intro i hi; simp only [List.mem_singleton] at hi; subst hi; trivial

theorem sum_le_len {α : Type*} (l : List α) (g : α → ℕ) (B : ℕ) (h : ∀ a, g a ≤ B) :
    (l.map g).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := h a; omega

theorem runs_of_tri (c : Stmt) (τ : ℕ → ℕ) (reals : ℤ → ℝ) (ints : ℤ → ℤ) (T B bound : ℕ)
    (Out : Finset (Fin n) → ℝ → List (Finset (Fin n)) → Prop)
    (hτ : ∀ S : Finset (Fin n), τ S.card ≤ B)
    (h : Tri f c ⟨fun _ => 0, fun _ => 0, reals, ints, ∅, []⟩ T
      (fun M => Out M.w (M.r 0) M.q ∧ T + M.q.length * B ≤ bound)) :
    RunsWithin (progOf c) f τ (initState n reals ints) bound Out := by
  have hc : CodeAt (progOf c) 0 (c.compile 0) := by
    intro i hi
    rw [Nat.zero_add, progOf, List.getElem?_append_left hi]
  obtain ⟨t, ht, M', hr, hout, hb⟩ := h (progOf c) 0 hc
  have hinit : initState n reals ints = toState 0 ⟨fun _ => 0, fun _ => 0, reals, ints, ∅, []⟩ := rfl
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [hinit, hr]
    show (progOf c)[0 + c.len]? = some OracleInstr.halt
    rw [Nat.zero_add, progOf, List.getElem?_append_right (by rw [Stmt.length_compile]),
      Stmt.length_compile]
    simp
  · rw [hinit, hr]
    have : oracleTime τ (toState (0 + c.len) M') ≤ M'.q.length * B :=
      sum_le_len M'.q (fun S => τ S.card) B hτ
    omega
  · rw [hinit, hr]; exact hout

end ARGFContract.Dev.RAM
end

section
/-! Pure facts behind the programs: merge sort, ranks inside blocks, prefix sets and the
mixed-radix numbering of profiles. -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

section MergePure
variable {α : Type*}

def passList (le : α → α → Bool) (w : ℕ) (l : List α) : List α :=
  if h : l = [] ∨ w = 0 then l
  else List.merge (l.take w) ((l.drop w).take w) le ++ passList le w (l.drop (2 * w))
termination_by l.length
decreasing_by
  rw [not_or] at h
  have := List.length_pos_of_ne_nil h.1
  rw [List.length_drop]; omega

def sortList (le : α → α → Bool) (n w : ℕ) (l : List α) : List α :=
  if _h : w < n ∧ 0 < w then sortList le n (2 * w) (passList le w l) else l
termination_by n - w

theorem passList_nil (le : α → α → Bool) (w : ℕ) : passList le w [] = [] := by
  rw [passList]; simp

theorem passList_step (le : α → α → Bool) (w : ℕ) (hw : 0 < w) (l : List α) :
    passList le w l = List.merge (l.take w) ((l.drop w).take w) le ++
      passList le w (l.drop (2 * w)) := by
  rw [passList]
  split
  · next h =>
    rcases h with h | h
    · subst h; simp [passList_nil]
    · omega
  · rfl

theorem take_two_eq (w : ℕ) (l : List α) :
    l.take w ++ (l.drop w).take w = l.take (2 * w) := by
  rw [two_mul, List.take_add]

theorem passList_perm (le : α → α → Bool) (w : ℕ) (hw : 0 < w) (l : List α) :
    (passList le w l).Perm l := by
  induction hl : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    by_cases h : l = []
    · subst h; rw [passList_nil]
    · rw [passList_step le w hw]
      have hpos := List.length_pos_of_ne_nil h
      have h1 := ih (l.drop (2 * w)).length (by rw [List.length_drop]; omega) _ rfl
      refine ((List.merge_perm_append le).append h1).trans ?_
      rw [take_two_eq, List.take_append_drop]

theorem passList_length (le : α → α → Bool) (w : ℕ) (hw : 0 < w) (l : List α) :
    (passList le w l).length = l.length := (passList_perm le w hw l).length_eq

/-- Every aligned block of width `w` is sorted. -/
def Blocks (le : α → α → Bool) (w : ℕ) (l : List α) : Prop :=
  ∀ k, ((l.drop (k * w)).take w).Pairwise (fun a b => le a b = true)

theorem blocks_drop (le : α → α → Bool) (w j : ℕ) (l : List α) (h : Blocks le w l) :
    Blocks le w (l.drop (j * w)) := by
  intro k
  rw [List.drop_drop, ← Nat.add_mul]
  exact h (j + k)

theorem blocks_pass (le : α → α → Bool)
    (trans : ∀ (a b c : α), le a b → le b c → le a c)
    (total : ∀ (a b : α), le a b || le b a) (w : ℕ) (hw : 0 < w) (l : List α)
    (h : Blocks le w l) : Blocks le (2 * w) (passList le w l) := by
  induction hl : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    by_cases h0 : l = []
    · subst h0; rw [passList_nil]; intro k; simp
    have hpos := List.length_pos_of_ne_nil h0
    have hM : (List.merge (l.take w) ((l.drop w).take w) le).Pairwise (fun a b => le a b = true) := by
      refine List.pairwise_merge trans total _ _ ?_ ?_
      · simpa using h 0
      · simpa using h 1
    have hMlen : (List.merge (l.take w) ((l.drop w).take w) le).length = min (2 * w) l.length := by
      rw [List.length_merge, ← List.length_append, take_two_eq, List.length_take]
    have hrest : Blocks le (2 * w) (passList le w (l.drop (2 * w))) :=
      ih (l.drop (2 * w)).length (by rw [List.length_drop]; omega) _
        (blocks_drop le w 2 l h) rfl
    rw [passList_step le w hw]
    intro k
    by_cases hlen : 2 * w ≤ l.length
    · rw [Nat.min_eq_left hlen] at hMlen
      cases k with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero]
        rw [List.take_left' hMlen]
        exact hM
      | succ k =>
        have e : (k + 1) * (2 * w) = 2 * w + k * (2 * w) := by ring
        rw [e, ← List.drop_drop, List.drop_left' hMlen]
        exact hrest k
    · have hd : l.drop (2 * w) = [] := List.drop_of_length_le (by omega)
      rw [hd, passList_nil, List.append_nil]
      cases k with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero]
        exact hM.sublist (List.take_sublist _ _)
      | succ k =>
        have : 2 * w ≤ (k + 1) * (2 * w) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        rw [List.drop_of_length_le (by omega)]
        simp

theorem sortList_spec (le : α → α → Bool)
    (trans : ∀ (a b c : α), le a b → le b c → le a c)
    (total : ∀ (a b : α), le a b || le b a) (n w : ℕ) (hw : 0 < w) (l : List α)
    (hl : l.length = n) (h : Blocks le w l) :
    (sortList le n w l).Perm l ∧ (sortList le n w l).Pairwise (fun a b => le a b = true) := by
  induction hm : n - w using Nat.strong_induction_on generalizing w l with
  | _ m ih =>
    rw [sortList]
    split
    · next hc =>
      have hp := passList_perm le w hw l
      have := ih (n - 2 * w) (by omega) (2 * w) (by omega) (passList le w l)
        (by rw [passList_length le w hw, hl]) (blocks_pass le trans total w hw l h) rfl
      exact ⟨this.1.trans hp, this.2⟩
    · next hc =>
      refine ⟨List.Perm.refl _, ?_⟩
      have := h 0
      simpa [List.take_of_length_le (show l.length ≤ w by omega)] using this

theorem blocks_one (le : α → α → Bool) (l : List α) : Blocks le 1 l := by
  intro k
  cases h : l.drop (k * 1) <;> simp

end MergePure

section Ranks
variable {n : ℕ} (key : Fin n → ℝ) (lab : Fin n → ℕ)

noncomputable def ordKey (i : Fin n) : ℕ ×ₗ ℝ ×ₗ Fin n := toLex (lab i, toLex (key i, i))

noncomputable def leB (i j : Fin n) : Bool := decide (ordKey key lab i ≤ ordKey key lab j)

theorem ordKey_inj : Function.Injective (ordKey key lab) := by
  intro i j h
  have := congrArg (fun z => (ofLex (ofLex z).2).2) h
  simpa [ordKey] using this

theorem leB_trans (a b c : Fin n) : leB key lab a b → leB key lab b c → leB key lab a c := by
  simp only [leB, decide_eq_true_eq]; exact le_trans

theorem leB_total (a b : Fin n) : leB key lab a b || leB key lab b a := by
  simp only [leB, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _

theorem leB_iff (i j : Fin n) : leB key lab i j = true ↔
    lab i < lab j ∨ (lab i = lab j ∧ ¬ precedes key j i) := by
  have h2 : precedes key j i ↔ toLex (key j, j) < toLex (key i, i) := by
    rw [Prod.Lex.toLex_lt_toLex]; rfl
  rw [leB, decide_eq_true_eq, ordKey, ordKey, Prod.Lex.toLex_le_toLex, h2, not_lt]

theorem ordKey_lt_iff (i j : Fin n) : ordKey key lab j < ordKey key lab i ↔
    lab j < lab i ∨ (lab j = lab i ∧ precedes key j i) := by
  have h2 : precedes key j i ↔ toLex (key j, j) < toLex (key i, i) := by
    rw [Prod.Lex.toLex_lt_toLex]; rfl
  rw [ordKey, ordKey, Prod.Lex.toLex_lt_toLex, h2]

/-- The sorted list of all agents. -/
noncomputable def sorted : List (Fin n) := sortList (leB key lab) n 1 (List.finRange n)

theorem sorted_perm : (sorted key lab).Perm (List.finRange n) :=
  (sortList_spec _ (leB_trans key lab) (leB_total key lab) n 1 one_pos _ (by simp)
    (blocks_one _ _)).1

theorem sorted_pairwise : (sorted key lab).Pairwise (fun a b => leB key lab a b = true) :=
  (sortList_spec _ (leB_trans key lab) (leB_total key lab) n 1 one_pos _ (by simp)
    (blocks_one _ _)).2

theorem sorted_length : (sorted key lab).length = n := by
  simpa using (sorted_perm key lab).length_eq

theorem sorted_nodup : (sorted key lab).Nodup :=
  (sorted_perm key lab).nodup_iff.mpr (List.nodup_finRange n)

theorem sorted_mem (i : Fin n) : i ∈ sorted key lab :=
  (sorted_perm key lab).mem_iff.mpr (List.mem_finRange i)

/-- Number of agents of the same block preceding `i`. -/
noncomputable def rank (i : Fin n) : ℕ := by
  classical
  exact (univ.filter (fun j => lab j = lab i ∧ precedes key j i)).card

def cnt (a : ℕ) : ℕ := (univ.filter (fun j : Fin n => lab j = a)).card

def start (a : ℕ) : ℕ := (univ.filter (fun j : Fin n => lab j < a)).card

theorem start_zero : start lab 0 = 0 := by simp [start]

theorem start_succ (a : ℕ) : start lab (a + 1) = start lab a + cnt lab a := by
  unfold start cnt
  rw [← card_union_of_disjoint, ← filter_or]
  · congr 1; ext j; simp; omega
  · rw [disjoint_filter]; intro x _ h; omega

theorem pos_eq (t : ℕ) (ht : t < (sorted key lab).length) :
    t = start lab (lab (sorted key lab)[t]) + rank key lab (sorted key lab)[t] := by
  classical
  set L := sorted key lab with hL
  have hnd : L.Nodup := sorted_nodup key lab
  have hlt : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b →
      ordKey key lab L[a] < ordKey key lab L[b] := by
    intro a b ha hb hab
    have := List.pairwise_iff_getElem.mp (sorted_pairwise key lab) a b ha hb hab
    simp only [leB, decide_eq_true_eq] at this
    refine lt_of_le_of_ne this (fun e => ?_)
    have := (List.Nodup.getElem_inj_iff hnd).mp (ordKey_inj key lab e)
    omega
  have hset : univ.filter (fun j => ordKey key lab j < ordKey key lab L[t]) =
      (L.take t).toFinset := by
    ext j
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp (sorted_mem key lab j)
    constructor
    · intro h
      have hut : u < t := by
        by_contra hc
        rcases Nat.lt_or_ge t u with h' | h'
        · exact lt_asymm h (hlt t u ht hu h')
        · have : u = t := by omega
          subst this; exact lt_irrefl _ h
      exact List.mem_take_iff_getElem.mpr ⟨u, by omega, rfl⟩
    · intro h
      obtain ⟨v, hv, e⟩ := List.mem_take_iff_getElem.mp h
      have : v = u := (List.Nodup.getElem_inj_iff hnd).mp e
      exact hlt u t hu ht (by omega)
  have hcard : (L.take t).toFinset.card = t := by
    rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have hsplit : (univ.filter (fun j => ordKey key lab j < ordKey key lab L[t])).card =
      start lab (lab L[t]) + rank key lab L[t] := by
    unfold start rank
    rw [← card_union_of_disjoint, ← filter_or]
    · refine congrArg card (filter_congr (fun j _ => ?_))
      rw [ordKey_lt_iff]
    · rw [disjoint_filter]; intro x _ h h'; omega
  rw [← hsplit, hset, hcard]

theorem rank_lt_cnt (i : Fin n) : rank key lab i < cnt lab (lab i) := by
  classical
  unfold rank cnt
  refine card_lt_card ⟨?_, fun h => ?_⟩
  · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.1
  · have := h (show i ∈ univ.filter (fun j => lab j = lab i) by simp)
    rw [mem_filter] at this
    rcases this.2.2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

theorem rank_inj (i j : Fin n) (hl : lab i = lab j) (hr : rank key lab i = rank key lab j) :
    i = j := by
  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp (sorted_mem key lab i)
  obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp (sorted_mem key lab j)
  have h1 := pos_eq key lab u hu
  have h2 := pos_eq key lab v hv
  rw [hl, hr] at h1
  have : u = v := by omega
  subst this; rfl

theorem exists_rank (a x : ℕ) (hx : x < cnt lab a) :
    ∃ i, lab i = a ∧ rank key lab i = x := by
  classical
  have himg : (univ.filter (fun j : Fin n => lab j = a)).image (rank key lab) =
      range (cnt lab a) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [mem_image, mem_filter, mem_univ, true_and] at hy
      obtain ⟨i, rfl, rfl⟩ := hy
      exact mem_range.mpr (rank_lt_cnt key lab i)
    · rw [card_range, card_image_of_injOn]
      · rfl
      · intro i hi j hj h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
        exact rank_inj key lab i j (hi.trans hj.symm) h
  have : x ∈ range (cnt lab a) := mem_range.mpr hx
  rw [← himg] at this
  simpa [mem_image] using this

/-- The element of the sorted list at position `x` of block `a`. -/
theorem sorted_block (a x : ℕ) (hx : x < cnt lab a) :
    ∃ h : start lab a + x < (sorted key lab).length,
      lab (sorted key lab)[start lab a + x] = a ∧
      rank key lab (sorted key lab)[start lab a + x] = x := by
  obtain ⟨i, rfl, rfl⟩ := exists_rank key lab a x hx
  obtain ⟨u, hu, e⟩ := List.mem_iff_getElem.mp (sorted_mem key lab i)
  have := pos_eq key lab u hu
  rw [e] at this
  subst this
  exact ⟨hu, by rw [e], by rw [e]⟩

noncomputable def prefSet (x : ℕ → ℕ) : Finset (Fin n) :=
  univ.filter (fun i => rank key lab i < x (lab i))

theorem prefSet_zero : prefSet key lab (fun _ => 0) = ∅ := by
  simp [prefSet]

theorem prefSet_step (x y : ℕ → ℕ) (a : ℕ) (e : Fin n) (hl : lab e = a)
    (hr : rank key lab e = x a) (ha : y a = x a + 1) (ho : ∀ b, b ≠ a → y b = x b) :
    prefSet key lab y = insert e (prefSet key lab x) ∧ e ∉ prefSet key lab x := by
  refine ⟨?_, by simp [prefSet, hl, hr]⟩
  ext i
  simp only [prefSet, mem_insert, mem_filter, mem_univ, true_and]
  by_cases h : lab i = a
  · rw [h, ha]
    constructor
    · intro hi
      by_cases h2 : rank key lab i = x a
      · exact Or.inl (rank_inj key lab i e (h.trans hl.symm) (h2.trans hr.symm))
      · exact Or.inr (by omega)
    · rintro (rfl | h2) <;> omega
  · rw [ho _ h]
    constructor
    · exact Or.inr
    · rintro (rfl | h2)
      · exact absurd hl h
      · exact h2

/-- The prefix sets of the statements are `prefSet`s. -/
theorem keyPrefix_block {m : ℕ} (cls : Fin n → Fin m) (a : Fin m) (x : ℕ) (i : Fin n) :
    i ∈ keyPrefix key (block cls a) x ↔
      cls i = a ∧ rank key (fun j => (cls j : ℕ)) i < x := by
  classical
  have : cls i = a →
      ((block cls a).filter (fun j => precedes key j i)).card =
        rank key (fun j => (cls j : ℕ)) i := by
    intro h
    unfold rank block
    rw [filter_filter]
    refine congrArg card (filter_congr (fun j _ => ?_))
    rw [← h, Fin.val_inj]
  simp only [keyPrefix, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    have hc : cls i = a := by simpa [block] using h1
    refine ⟨hc, ?_⟩
    rw [← this hc]
    convert h2
  · rintro ⟨hc, h2⟩
    refine ⟨by simpa [block] using hc, ?_⟩
    rw [← this hc] at h2
    convert h2

def ext0 {m : ℕ} (y : Fin m → ℕ) : ℕ → ℕ := fun a => if h : a < m then y ⟨a, h⟩ else 0

theorem biUnion_keyPrefix {m : ℕ} (cls : Fin n → Fin m) (y : Fin m → ℕ) :
    univ.biUnion (fun a => keyPrefix key (block cls a) (y a)) =
      prefSet key (fun j => (cls j : ℕ)) (ext0 y) := by
  ext i
  simp only [mem_biUnion, mem_univ, true_and, keyPrefix_block, prefSet, mem_filter, ext0,
    Fin.is_lt, dif_pos, Fin.eta]
  constructor
  · rintro ⟨a, rfl, h⟩; exact h
  · intro h; exact ⟨_, rfl, h⟩

theorem cnt_block {m : ℕ} (cls : Fin n → Fin m) (a : Fin m) :
    cnt (fun j => (cls j : ℕ)) a = (block cls a).card := by
  unfold cnt block
  refine congrArg card (filter_congr (fun j _ => ?_))
  exact Fin.val_inj

end Ranks

section Radix
variable (ν : ℕ → ℕ)

def Pr (a : ℕ) : ℕ := ∏ b ∈ range a, (ν b + 1)

def Rk (K : ℕ) (x : ℕ → ℕ) : ℕ := ∑ a ∈ range K, x a * Pr ν a

def Valid (K : ℕ) (x : ℕ → ℕ) : Prop := (∀ a, a < K → x a ≤ ν a) ∧ (∀ a, K ≤ a → x a = 0)

theorem Pr_succ (a : ℕ) : Pr ν (a + 1) = Pr ν a * (ν a + 1) := prod_range_succ _ _

theorem Pr_pos (a : ℕ) : 0 < Pr ν a := prod_pos (fun _ _ => Nat.succ_pos _)

theorem Rk_full (K : ℕ) : Rk ν K ν + 1 = Pr ν K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    unfold Rk at ih ⊢
    rw [sum_range_succ, Pr_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm (Pr ν K)]
    omega

theorem Rk_lt (K : ℕ) (x : ℕ → ℕ) (h : ∀ a, a < K → x a ≤ ν a) : Rk ν K x < Pr ν K := by
  have : Rk ν K x ≤ Rk ν K ν :=
    sum_le_sum (fun a ha => Nat.mul_le_mul_right _ (h a (mem_range.mp ha)))
  have := Rk_full ν K
  omega

theorem Rk_inj (K : ℕ) (x y : ℕ → ℕ) (hx : ∀ a, a < K → x a ≤ ν a)
    (hy : ∀ a, a < K → y a ≤ ν a) (h : Rk ν K x = Rk ν K y) : ∀ a, a < K → x a = y a := by
  induction K with
  | zero => intro a ha; omega
  | succ K ih =>
    have h1 := Rk_lt ν K x (fun a ha => hx a (by omega))
    have h2 := Rk_lt ν K y (fun a ha => hy a (by omega))
    unfold Rk at h h1 h2
    rw [sum_range_succ, sum_range_succ] at h
    have hP := Pr_pos ν K
    have e1 : x K = y K := by
      have := congrArg (· / Pr ν K) h
      simpa [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] using this
    rw [e1] at h
    have e2 : Rk ν K x = Rk ν K y := by unfold Rk; omega
    intro a ha
    by_cases hak : a = K
    · subst hak; exact e1
    · exact ih (fun a ha => hx a (by omega)) (fun a ha => hy a (by omega)) e2 a (by omega)

theorem Valid_inj (K : ℕ) (x y : ℕ → ℕ) (hx : Valid ν K x) (hy : Valid ν K y)
    (h : Rk ν K x = Rk ν K y) : x = y := by
  funext a
  by_cases ha : a < K
  · exact Rk_inj ν K x y hx.1 hy.1 h a ha
  · rw [hx.2 a (by omega), hy.2 a (by omega)]

/-- Reset the digits below `a`. -/
def resetBelow (a : ℕ) (x : ℕ → ℕ) : ℕ → ℕ := fun b => if b < a then 0 else x b

/-- The successor profile when `a` is the first digit that is not maximal. -/
def bump (a : ℕ) (x : ℕ → ℕ) : ℕ → ℕ :=
  fun b => if b = a then x a + 1 else resetBelow a x b

theorem Rk_bump (K a : ℕ) (x : ℕ → ℕ) (ha : a < K) (hfull : ∀ b, b < a → x b = ν b) :
    Rk ν K (bump a x) = Rk ν K x + 1 := by
  unfold Rk
  have split : ∀ z : ℕ → ℕ, ∑ b ∈ range K, z b * Pr ν b =
      ∑ b ∈ range a, z b * Pr ν b + z a * Pr ν a + ∑ b ∈ Ico (a + 1) K, z b * Pr ν b := by
    intro z
    rw [← sum_range_succ, sum_range_add_sum_Ico _ (by omega : a + 1 ≤ K)]
  rw [split (bump a x), split x]
  have h1 : ∑ b ∈ range a, bump a x b * Pr ν b = 0 := by
    refine sum_eq_zero (fun b hb => ?_)
    have : b < a := mem_range.mp hb
    simp [bump, resetBelow, this, Nat.ne_of_lt this]
  have h2 : ∑ b ∈ range a, x b * Pr ν b = Rk ν a ν := by
    refine sum_congr rfl (fun b hb => ?_)
    rw [hfull b (mem_range.mp hb)]
  have h3 : ∑ b ∈ Ico (a + 1) K, bump a x b * Pr ν b = ∑ b ∈ Ico (a + 1) K, x b * Pr ν b := by
    refine sum_congr rfl (fun b hb => ?_)
    have : a + 1 ≤ b := (mem_Ico.mp hb).1
    have e1 : b ≠ a := by omega
    have e2 : ¬ b < a := by omega
    simp [bump, resetBelow, e1, e2]
  have h4 : bump a x a = x a + 1 := by simp [bump]
  rw [h1, h2, h3, h4, Nat.add_mul, Nat.one_mul]
  have := Rk_full ν a
  omega

theorem Valid_bump (K a : ℕ) (x : ℕ → ℕ) (hx : Valid ν K x) (ha : a < K) (hlt : x a < ν a) :
    Valid ν K (bump a x) := by
  constructor
  · intro b hb
    simp only [bump, resetBelow]
    split
    · next h => subst h; omega
    · split
      · omega
      · exact hx.1 b hb
  · intro b hb
    have e1 : b ≠ a := by omega
    have e2 : ¬ b < a := by omega
    simp [bump, resetBelow, e1, e2, hx.2 b hb]

theorem Valid_zero (K : ℕ) : Valid ν K (fun _ => 0) := ⟨fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩

theorem Rk_zero (K : ℕ) : Rk ν K (fun _ => 0) = 0 := by simp [Rk]

theorem Rk_le_of_full (K : ℕ) (x y : ℕ → ℕ) (hx : ∀ a, a < K → x a = ν a)
    (hy : Valid ν K y) : Rk ν K y ≤ Rk ν K x ∧ Rk ν K x + 1 = Pr ν K := by
  have e : Rk ν K x = Rk ν K ν :=
    sum_congr rfl (fun a ha => by rw [hx a (mem_range.mp ha)])
  have := Rk_full ν K
  have := Rk_lt ν K y hy.1
  omega

end Radix

end ARGFContract.Dev.RAM
end

section
/-! The common first phase of all programs: constants, keys, and a bottom-up merge sort of
the agent numbers by (label, key, index). -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

variable {n : ℕ} {f : Finset (Fin n) → ℝ}

theorem tri_blk' {l : List OracleInstr} {M : Mem n} {T : ℕ} {Q : Mem n → Prop}
    (hs : ∀ i ∈ l, straight i) (hT : l.length ≤ T) (h : Q (execL f l M)) :
    Tri f (.blk l) M T Q :=
  tri_mono (tri_blk hs h) hT (fun _ h => h)

theorem tri_seq' {a b : Stmt} {M : Mem n} {T T1 T2 : ℕ} {P Q : Mem n → Prop}
    (ha : Tri f a M T1 P) (hb : ∀ M1, P M1 → Tri f b M1 T2 Q) (hT : T1 + T2 ≤ T) :
    Tri f (.seq a b) M T Q :=
  tri_mono (tri_seq (tri_mono ha le_rfl hb)) hT (fun _ h => h)

theorem tri_bs {l : List OracleInstr} {b : Stmt} {M : Mem n} {T T2 : ℕ} {Q : Mem n → Prop}
    (hs : ∀ i ∈ l, straight i) (h : Tri f b (execL f l M) T2 Q) (hT : l.length + T2 ≤ T) :
    Tri f (.seq (.blk l) b) M T Q :=
  tri_seq' (P := fun M' => M' = execL f l M) (tri_blk hs rfl) (fun _ e => e ▸ h) hT

structure Consts (K : ℕ) (M : Mem n) : Prop where
  c0 : M.p 0 = 0
  c1 : M.p 1 = 1
  c2 : M.p 2 = n
  c3 : M.p 3 = K
  c4 : M.p 4 = 2
  c5 : M.p 5 = n + 2
  c6 : M.p 6 = 2 * n + 2
  c7 : M.p 7 = 3 * n + 2
  c8 : M.p 8 = 2 * n
  c9 : M.p 9 = 3 * n + 2 + K
  c10 : M.p 10 = 3 * n + 2 + 2 * K
  c11 : M.p 11 = 3 * n + 2 + 3 * K

theorem Consts.congr {K : ℕ} {M M' : Mem n} (h : Consts K M) (e : ∀ q, q < 12 → M'.p q = M.p q) :
    Consts K M' :=
  ⟨by rw [e 0 (by omega), h.c0], by rw [e 1 (by omega), h.c1], by rw [e 2 (by omega), h.c2],
   by rw [e 3 (by omega), h.c3], by rw [e 4 (by omega), h.c4], by rw [e 5 (by omega), h.c5],
   by rw [e 6 (by omega), h.c6], by rw [e 7 (by omega), h.c7], by rw [e 8 (by omega), h.c8],
   by rw [e 9 (by omega), h.c9], by rw [e 10 (by omega), h.c10],
   by rw [e 11 (by omega), h.c11]⟩

/-- Things the sorting code never changes. -/
structure Same (M0 M : Mem n) : Prop where
  hm : ∀ z : ℤ, z < 2 * n → M.m z = M0.m z
  hw : M.w = M0.w
  hq : M.q = M0.q
  hr0 : M.r 0 = M0.r 0
  hr1 : M.r 1 = M0.r 1
  hp : ∀ q, q < 12 → M.p q = M0.p q
  him : ∀ z : ℤ, (z < n + 2 ∨ 3 * n + 2 ≤ z) → M.im z = M0.im z

theorem Same.refl (M : Mem n) : Same M M :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Same.trans {A B C : Mem n} (h : Same A B) (h' : Same B C) : Same A C :=
  ⟨fun z hz => (h'.hm z hz).trans (h.hm z hz), h'.hw.trans h.hw, h'.hq.trans h.hq,
   h'.hr0.trans h.hr0, h'.hr1.trans h.hr1, fun q hq => (h'.hp q hq).trans (h.hp q hq),
   fun z hz => (h'.him z hz).trans (h.him z hz)⟩

def Arr (im : ℤ → ℤ) (base : ℤ) (l : List (Fin n)) : Prop :=
  ∀ (t : ℕ) (h : t < l.length), im (base + t) = ((l[t].val : ℕ) : ℤ)

/-! ### Setup and keys -/

def setupCode : List OracleInstr :=
  [.core (.pset 0 0), .core (.pset 1 1), .core (.pset 4 2), .iload 2 0, .iload 3 1,
   .padd 5 2 4, .padd 6 5 2, .padd 7 6 2, .padd 8 2 2, .padd 9 7 3, .padd 10 9 3,
   .padd 11 10 3, .core (.pset 12 0)]

/-- Key of agent `p[12]` into `r[2]`: minus its competency. -/
def compKey : List OracleInstr := [.padd 13 2 12, .core (.load 3 13), .core (.sub 2 1 3)]

def keyBody (kc : List OracleInstr) : Stmt :=
  .seq (.blk kc) (.blk [.padd 14 8 12, .core (.store 14 2), .padd 15 5 12, .istore 15 12,
    .core (.pinc 12)])

def initStmt (kc : List OracleInstr) : Stmt := .seq (.blk setupCode) (.whl 12 2 (keyBody kc))

/-- What a key routine must do. -/
def KeySpec (kc : List OracleInstr) (key : Fin n → ℝ) (M0 : Mem n) : Prop :=
  (∀ i ∈ kc, straight i) ∧ kc.length ≤ 3 ∧
  ∀ (M : Mem n) (i : Fin n), M.p 12 = (i.val : ℤ) → M.p 2 = n → M.r 1 = 0 →
    (∀ z : ℤ, z < 2 * n → M.m z = M0.m z) →
    let M' := execL f kc M
    M'.r 2 = key i ∧ M'.r 0 = M.r 0 ∧ M'.r 1 = M.r 1 ∧ M'.m = M.m ∧ M'.im = M.im ∧
      M'.w = M.w ∧ M'.q = M.q ∧ (∀ q, q < 13 → M'.p q = M.p q)

theorem compKey_spec (p : Fin n → ℝ) (M0 : Mem n)
    (h : ∀ i : Fin n, M0.m ((n : ℤ) + i.val) = p i) :
    KeySpec (f := f) compKey (fun i => -p i) M0 := by
  refine ⟨by simp [compKey, straight], by simp [compKey], ?_⟩
  intro M i h12 h2 h1 hm
  have : M.m ((n : ℤ) + i.val) = p i := by rw [hm _ (by have := i.isLt; omega), h]
  simp [compKey, execL, exec, h12, h2, this, h1]
  intro q hq
  simp [Function.update_apply, show q ≠ 13 by omega]

structure Loaded (K : ℕ) (key : Fin n → ℝ) (M : Mem n) : Prop where
  consts : Consts K M
  keys : ∀ i : Fin n, M.m (2 * (n : ℤ) + i.val) = key i
  arr : Arr M.im ((n : ℤ) + 2) (List.finRange n)

theorem init_spec (K : ℕ) (kc : List OracleInstr) (key : Fin n → ℝ) (M0 : Mem n)
    (hk : KeySpec (f := f) kc key M0) (hn : M0.im 0 = n) (hK : M0.im 1 = K)
    (hr1 : M0.r 1 = 0) :
    Tri f (initStmt kc) M0 (20 * n + 20) (fun M => Loaded K key M ∧
      (∀ z : ℤ, z < 2 * n → M.m z = M0.m z) ∧ M.w = M0.w ∧ M.q = M0.q ∧ M.r 0 = M0.r 0 ∧
      M.r 1 = 0 ∧ (∀ z : ℤ, (z < n + 2 ∨ 3 * n + 2 ≤ z) → M.im z = M0.im z)) := by
  unfold initStmt
  refine tri_bs (T2 := 12 * n + 1) (by simp [setupCode, straight]) ?_ (by simp [setupCode]; omega)
  set M1 := execL f setupCode M0 with hM1
  have hC : Consts K M1 := by
    constructor <;> simp [hM1, setupCode, execL, exec, Function.update_apply, hn, hK] <;> ring
  have h12 : M1.p 12 = 0 := by simp [hM1, setupCode, execL, exec]
  have hsame : M1.m = M0.m ∧ M1.im = M0.im ∧ M1.w = M0.w ∧ M1.q = M0.q ∧ M1.r = M0.r := by
    simp [hM1, setupCode, execL, exec]
  refine tri_mono (tri_whl
    (I := fun M => ∃ t : ℕ, t ≤ n ∧ M.p 12 = (t : ℤ) ∧ Consts K M ∧
      (∀ i : Fin n, i.val < t → M.m (2 * (n : ℤ) + i.val) = key i) ∧
      (∀ s : ℕ, s < t → M.im ((n : ℤ) + 2 + s) = (s : ℤ)) ∧
      (∀ z : ℤ, z < 2 * n → M.m z = M0.m z) ∧ M.w = M0.w ∧ M.q = M0.q ∧ M.r 0 = M0.r 0 ∧
      M.r 1 = 0 ∧ (∀ z : ℤ, (z < n + 2 ∨ 3 * n + 2 ≤ z) → M.im z = M0.im z))
    (V := fun M => 12 * (n - (M.p 12).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M ⟨t, ht, e12, hC', hkeys, harr, hm, hw, hq, h0, h1, him⟩ hx
    rw [e12, hC'.c2] at hx
    have : t = n := by omega
    subst this
    refine ⟨⟨hC', fun i => hkeys i i.isLt, ?_⟩, hm, hw, hq, h0, h1, him⟩
    intro s hs
    simp only [List.length_finRange] at hs
    simp [harr s hs]
  · rintro M ⟨t, ht, e12, hC', hkeys, harr, hm, hw, hq, h0, h1, him⟩ hx
    rw [e12, hC'.c2] at hx
    have htn : t < n := by omega
    refine ⟨8, ?_⟩
    obtain ⟨hs, hlen, hspec⟩ := hk
    have hsp := hspec M ⟨t, htn⟩ e12 hC'.c2 h1 hm
    unfold keyBody
    refine tri_bs (T2 := 5) hs ?_ (by omega)
    set M2 := execL f kc M with hM2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hsp
    refine tri_blk' (by simp [straight]) (by simp) ?_
    have e5 : M2.p 5 = n + 2 := by rw [a8 5 (by omega), hC'.c5]
    have e8 : M2.p 8 = 2 * n := by rw [a8 8 (by omega), hC'.c8]
    have e12' : M2.p 12 = t := by rw [a8 12 (by omega), e12]
    set M3 := execL f [.padd 14 8 12, .core (.store 14 2), .padd 15 5 12, .istore 15 12,
      .core (.pinc 12)] M2 with hM3
    have f12 : M3.p 12 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM3, execL, exec, Function.update_apply, e12']
    have fm : M3.m = Function.update M.m (2 * (n : ℤ) + t) (key ⟨t, htn⟩) := by
      simp [hM3, execL, exec, Function.update_apply, e8, e12', a1, a4]
    have fim : M3.im = Function.update M.im ((n : ℤ) + 2 + t) (t : ℤ) := by
      simp [hM3, execL, exec, Function.update_apply, e5, e12', a5]
    have fw : M3.w = M.w := by simp [hM3, execL, exec, a6]
    have fq : M3.q = M.q := by simp [hM3, execL, exec, a7]
    have fr : M3.r = M2.r := by simp [hM3, execL, exec]
    have fp : ∀ q, q < 12 → M3.p q = M.p q := by
      intro q hq
      rw [← a8 q (by omega)]
      simp [hM3, execL, exec, Function.update_apply, show q ≠ 12 by omega,
        show q ≠ 14 by omega, show q ≠ 15 by omega]
    refine ⟨⟨t + 1, htn, f12, hC'.congr fp, ?_, ?_, ?_, by rw [fw, hw], by rw [fq, hq],
      by rw [fr, a2, h0], by rw [fr, a3, h1], ?_⟩, ?_⟩
    · intro i hi
      rw [fm, Function.update_apply]
      split
      · next h =>
        have : i = ⟨t, htn⟩ := Fin.ext (by simp; omega)
        rw [this]
      · next h => exact hkeys i (by omega)
    · intro s hs
      rw [fim, Function.update_apply]
      split
      · next h => omega
      · next h => exact harr s (by omega)
    · intro z hz
      rw [fm, Function.update_of_ne (by omega), hm z hz]
    · intro z hz
      rw [fim, Function.update_of_ne (by omega), him z hz]
    · simp only [f12, e12, Int.toNat_natCast]; omega
  · refine ⟨0, by omega, by simpa using h12, hC, fun i hi => by omega, fun s hs => by omega,
      ?_, hsame.2.2.1, hsame.2.2.2.1, by rw [hsame.2.2.2.2], by rw [hsame.2.2.2.2, hr1], ?_⟩
    · intro z _; rw [hsame.1]
    · intro z _; rw [hsame.2.1]
  · simp only [h12, Int.toNat_zero]; omega

/-! ### Merge sort -/

def takeFrom (s : ℕ) : Stmt :=
  .blk [.padd 22 5 s, .iload 23 22, .padd 24 6 18, .istore 24 23, .core (.pinc s)]

def cmpStmt (tl tr : Stmt) : Stmt :=
  .seq (.blk [.padd 22 5 16, .iload 25 22, .padd 22 5 17, .iload 26 22,
    .padd 27 4 25, .iload 28 27, .padd 27 4 26, .iload 29 27])
  (.ifp 28 29
    (.ifp 29 28
      (.seq (.blk [.padd 27 8 25, .core (.load 4 27), .padd 27 8 26, .core (.load 5 27),
          .core (.sub 6 5 4)])
        (.ifr 6
          (.seq (.blk [.core (.sub 7 4 5)])
            (.ifr 7 (.ifp 25 26 tl tr) tr))
          tl))
      tl)
    tr)

def mergeBody : Stmt :=
  .seq (.ifp 14 16 (takeFrom 17) (.ifp 15 17 (takeFrom 16) (cmpStmt (takeFrom 16) (takeFrom 17))))
    (.blk [.core (.pinc 18)])

def boundsStmt : Stmt :=
  .seq (.blk [.padd 14 13 12])
  (.seq (.ifp 2 14 (.blk [.core (.pcopy 14 2)]) (.blk []))
  (.seq (.blk [.padd 15 14 12])
  (.seq (.ifp 2 15 (.blk [.core (.pcopy 15 2)]) (.blk []))
    (.blk [.core (.pcopy 16 13), .core (.pcopy 17 14), .core (.pcopy 18 13)]))))

def pairStmt : Stmt :=
  .seq boundsStmt (.seq (.whl 18 15 mergeBody) (.blk [.core (.pcopy 13 15)]))

def copyStmt : Stmt :=
  .seq (.blk [.core (.pset 16 0)])
    (.whl 16 2 (.blk [.padd 22 6 16, .iload 23 22, .padd 22 5 16, .istore 22 23,
      .core (.pinc 16)]))

def sortStmt : Stmt :=
  .seq (.blk [.core (.pcopy 12 1)])
    (.whl 12 2 (.seq (.seq (.blk [.core (.pset 13 0)]) (.whl 13 2 pairStmt))
      (.seq copyStmt (.blk [.padd 12 12 12]))))

variable (key : Fin n → ℝ) (lab : Fin n → ℕ)

/-- Data read by comparisons. -/
structure CmpData (K : ℕ) (M : Mem n) : Prop where
  consts : Consts K M
  keys : ∀ i : Fin n, M.m (2 * (n : ℤ) + i.val) = key i
  labs : ∀ i : Fin n, M.im (2 + (i.val : ℤ)) = (lab i : ℤ)

/-- What `takeFrom` and comparisons need to know about two states. -/
structure Tmp (M M' : Mem n) : Prop where
  hm : M'.m = M.m
  him : M'.im = M.im
  hw : M'.w = M.w
  hq : M'.q = M.q
  hr0 : M'.r 0 = M.r 0
  hr1 : M'.r 1 = M.r 1
  hp : ∀ q, q < 22 → M'.p q = M.p q

theorem Tmp.refl (M : Mem n) : Tmp M M := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Tmp.trans {A B C : Mem n} (h : Tmp A B) (h' : Tmp B C) : Tmp A C :=
  ⟨h'.hm.trans h.hm, h'.him.trans h.him, h'.hw.trans h.hw, h'.hq.trans h.hq,
   h'.hr0.trans h.hr0, h'.hr1.trans h.hr1, fun q hq => (h'.hp q hq).trans (h.hp q hq)⟩

theorem cmp_spec (K : ℕ) (tl tr : Stmt) (M : Mem n) (T : ℕ) (Q : Mem n → Prop)
    (hd : CmpData key lab K M) (a b : Fin n)
    (ha : M.im (M.p 5 + M.p 16) = (a.val : ℤ)) (hb : M.im (M.p 5 + M.p 17) = (b.val : ℤ))
    (htl : leB key lab a b = true → ∀ M', Tmp M M' → Tri f tl M' T Q)
    (htr : leB key lab a b = false → ∀ M', Tmp M M' → Tri f tr M' T Q) :
    Tri f (cmpStmt tl tr) M (T + 24) Q := by
  unfold cmpStmt
  refine tri_bs (T2 := T + 16) (by simp [straight]) ?_ (by simp; omega)
  set M1 := execL f [.padd 22 5 16, .iload 25 22, .padd 22 5 17, .iload 26 22,
    .padd 27 4 25, .iload 28 27, .padd 27 4 26, .iload 29 27] M with hM1
  have e25 : M1.p 25 = a.val := by simp [hM1, execL, exec, Function.update_apply, ha]
  have e26 : M1.p 26 = b.val := by simp [hM1, execL, exec, Function.update_apply, hb]
  have e28 : M1.p 28 = lab a := by
    simp [hM1, execL, exec, Function.update_apply, ha, hd.consts.c4, hd.labs]
  have e29 : M1.p 29 = lab b := by
    simp [hM1, execL, exec, Function.update_apply, hb, hd.consts.c4, hd.labs]
  have t1 : Tmp M M1 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_⟩
    simp [hM1, execL, exec, Function.update_apply, show q ≠ 22 by omega, show q ≠ 25 by omega,
      show q ≠ 26 by omega, show q ≠ 27 by omega, show q ≠ 28 by omega, show q ≠ 29 by omega]
  have e8 : M1.p 8 = 2 * n := by rw [t1.hp 8 (by omega), hd.consts.c8]
  have hle := leB_iff key lab a b
  have no : ¬ (leB key lab a b = true) → leB key lab a b = false := fun h => by simpa using h
  refine tri_mono (tri_ifp (T := T + 14) ?_ ?_) (by omega) (fun _ h => h)
  swap
  · intro h
    rw [e28, e29] at h
    refine tri_mono (htr (no (fun h' => ?_)) M1 t1) (by omega) (fun _ h => h)
    rcases hle.mp h' with h'' | ⟨h'', _⟩ <;> omega
  intro h
  rw [e28, e29] at h
  refine tri_mono (tri_ifp (T := T + 12) ?_ ?_) (by omega) (fun _ h => h)
  swap
  · intro h2
    rw [e28, e29] at h2
    exact tri_mono (htl (hle.mpr (Or.inl (by omega))) M1 t1) (by omega) (fun _ h => h)
  intro h2
  rw [e28, e29] at h2
  have hlab : lab a = lab b := by omega
  refine tri_bs (T2 := T + 7) (by simp [straight]) ?_ (by simp; omega)
  set M2 := execL f [.padd 27 8 25, .core (.load 4 27), .padd 27 8 26, .core (.load 5 27),
    .core (.sub 6 5 4)] M1 with hM2
  have f4 : M2.r 4 = key a := by
    simp [hM2, execL, exec, Function.update_apply, e8, e25, t1.hm, hd.keys]
  have f5 : M2.r 5 = key b := by
    simp [hM2, execL, exec, Function.update_apply, e8, e26, t1.hm, hd.keys]
  have f6 : M2.r 6 = key b - key a := by
    simp [hM2, execL, exec, Function.update_apply, e8, e25, e26, t1.hm, hd.keys]
  have t2 : Tmp M1 M2 := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun q hq => ?_⟩
    · simp [hM2, execL, exec, Function.update_apply]
    · simp [hM2, execL, exec, Function.update_apply]
    · simp [hM2, execL, exec, Function.update_apply, show q ≠ 27 by omega]
  have g25 : M2.p 25 = a.val := by
    rw [← e25]; simp [hM2, execL, exec, Function.update_apply]
  have g26 : M2.p 26 = b.val := by
    rw [← e26]; simp [hM2, execL, exec, Function.update_apply]
  have prec : precedes key b a ↔ key b < key a ∨ (key b = key a ∧ b < a) := Iff.rfl
  refine tri_mono (tri_ifr (T := T + 5) ?_ ?_) (by omega) (fun _ h => h)
  swap
  · intro h3
    rw [f6] at h3
    refine tri_mono (htl (hle.mpr (Or.inr ⟨hlab, ?_⟩)) M2 (t1.trans t2)) (by omega) (fun _ h => h)
    rw [prec]
    rintro (h4 | ⟨h4, _⟩)
    · exact h3 (by linarith)
    · exact h3 (by linarith)
  intro h3
  rw [f6] at h3
  refine tri_bs (T2 := T + 4) (by simp [straight]) ?_ (by simp; omega)
  set M3 := execL f [.core (.sub 7 4 5)] M2 with hM3
  have k7 : M3.r 7 = key a - key b := by simp [hM3, execL, exec, f4, f5]
  have t3 : Tmp M2 M3 := by
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, fun q _ => rfl⟩
    · simp [hM3, execL, exec]
    · simp [hM3, execL, exec]
  have t13 := (t1.trans t2).trans t3
  refine tri_mono (tri_ifr (T := T + 2) ?_ ?_) (by omega) (fun _ h => h)
  swap
  · intro h4
    rw [k7] at h4
    refine tri_mono (htr (no (fun h' => ?_)) M3 t13) (by omega) (fun _ h => h)
    rcases hle.mp h' with h'' | ⟨_, h''⟩
    · omega
    · exact h'' (Or.inl (by linarith [not_le.mp h4]))
  intro h4
  rw [k7] at h4
  have hkey : key a = key b := by linarith
  have k25 : M3.p 25 = a.val := g25
  have k26 : M3.p 26 = b.val := g26
  refine tri_ifp ?_ ?_
  · intro h5
    rw [k25, k26] at h5
    refine htl (hle.mpr (Or.inr ⟨hlab, ?_⟩)) M3 t13
    rw [prec]
    rintro (h6 | ⟨_, h6⟩)
    · linarith
    · have : b.val < a.val := h6
      omega
  · intro h5
    rw [k25, k26] at h5
    refine htr (no (fun h' => ?_)) M3 t13
    rcases hle.mp h' with h'' | ⟨_, h''⟩
    · omega
    · exact h'' (Or.inr ⟨hkey.symm, show b.val < a.val by omega⟩)

/-- Effect of moving one element from position `x` of `A` to position `k` of `B`. -/
theorem take_spec (K : ℕ) (s x k : ℕ) (hs : s = 16 ∨ s = 17) (M : Mem n) (a : Fin n)
    (hC : Consts K M) (hx : M.p s = x) (hk : M.p 18 = k)
    (ha : M.im ((n : ℤ) + 2 + x) = (a.val : ℤ)) (Q : Mem n → Prop)
    (h : ∀ M', M'.p s = ((x + 1 : ℕ) : ℤ) → (∀ q, q < 22 → q ≠ s → M'.p q = M.p q) →
      M'.im = Function.update M.im (2 * (n : ℤ) + 2 + k) (a.val : ℤ) →
      M'.m = M.m → M'.w = M.w → M'.q = M.q → M'.r = M.r → Q M') :
    Tri f (takeFrom s) M 5 Q := by
  refine tri_blk' (by simp [straight]) (by simp) (h _ ?_ ?_ ?_ rfl rfl rfl rfl)
  · rcases hs with rfl | rfl <;> simp [execL, exec, Function.update_apply, hx]
  · intro q hq hqs
    rcases hs with rfl | rfl <;>
    simp [execL, exec, Function.update_apply, hqs, show q ≠ 22 by omega, show q ≠ 23 by omega,
      show q ≠ 24 by omega]
  · rcases hs with rfl | rfl <;>
    simp [execL, exec, Function.update_apply, hx, hk, hC.c5, hC.c6, ha]

/-- Invariant of the merge loop for the pair starting at `lo`. -/
structure MInv (K : ℕ) (M0 : Mem n) (w lo mid hi : ℕ) (l L R : List (Fin n)) (M : Mem n) :
    Prop where
  same : Same M0 M
  data : CmpData key lab K M
  p12 : M.p 12 = w
  p13 : M.p 13 = lo
  p14 : M.p 14 = mid
  p15 : M.p 15 = hi
  arr : Arr M.im ((n : ℤ) + 2) l
  done : ∀ z : ℤ, 2 * (n : ℤ) + 2 ≤ z → z < 2 * n + 2 + lo → M.im z = M0.im z
  ex : ∃ (i j : ℕ) (out : List (Fin n)), i ≤ L.length ∧ j ≤ R.length ∧ out.length = i + j ∧
      M.p 16 = ((lo + i : ℕ) : ℤ) ∧ M.p 17 = ((mid + j : ℕ) : ℤ) ∧
      M.p 18 = ((lo + i + j : ℕ) : ℤ) ∧
      List.merge L R (leB key lab) = out ++ List.merge (L.drop i) (R.drop j) (leB key lab) ∧
      Arr M.im (2 * (n : ℤ) + 2 + lo) out

theorem data_frame (K : ℕ) (M0 M : Mem n) (hd : CmpData key lab K M0) (h : Same M0 M)
    (hk : ∀ i : Fin n, M.m (2 * (n : ℤ) + i.val) = M0.m (2 * (n : ℤ) + i.val)) :
    CmpData key lab K M :=
  ⟨hd.consts.congr h.hp, fun i => by rw [hk, hd.keys], fun i => by
    rw [h.him _ (Or.inl (by have := i.isLt; omega)), hd.labs]⟩

theorem merge_body (K : ℕ) (M0 : Mem n) (w lo mid hi : ℕ) (l L R : List (Fin n))
    (hl : l.length = n) (hmid : mid = lo + L.length) (hhi : hi = mid + R.length) (hin : hi ≤ n)
    (hL : ∀ t (h : t < L.length), ∃ h' : lo + t < l.length, L[t] = l[lo + t])
    (hR : ∀ t (h : t < R.length), ∃ h' : mid + t < l.length, R[t] = l[mid + t])
    (M : Mem n) (hI : MInv key lab K M0 w lo mid hi l L R M) (hlt : M.p 18 < M.p 15) :
    Tri f mergeBody M 40 (fun M' => MInv key lab K M0 w lo mid hi l L R M' ∧
      M'.p 18 = M.p 18 + 1) := by
  obtain ⟨i, j, out, hi1, hj1, hlen, e16, e17, e18, hmerge, hout⟩ := hI.ex
  rw [e18, hI.p15] at hlt
  have hij : i < L.length ∨ j < R.length := by omega
  have hC := hI.data.consts
  -- the effect of appending `a` to the output
  have finish : ∀ (M' : Mem n) (a : Fin n) (i' j' : ℕ), i' ≤ L.length → j' ≤ R.length →
      i' + j' = i + j + 1 →
      M'.p 16 = ((lo + i' : ℕ) : ℤ) → M'.p 17 = ((mid + j' : ℕ) : ℤ) →
      M'.p 18 = M.p 18 → (∀ q, q < 16 → M'.p q = M.p q) →
      M'.im = Function.update M.im (2 * (n : ℤ) + 2 + ((lo + i + j : ℕ) : ℤ)) (a.val : ℤ) →
      M'.m = M.m → M'.w = M.w → M'.q = M.q → M'.r 0 = M.r 0 → M'.r 1 = M.r 1 →
      List.merge (L.drop i) (R.drop j) (leB key lab) =
        a :: List.merge (L.drop i') (R.drop j') (leB key lab) →
      Tri f (.blk [.core (.pinc 18)]) M' 1 (fun M'' =>
        MInv key lab K M0 w lo mid hi l L R M'' ∧ M''.p 18 = M.p 18 + 1) := by
    intro M' a i' j' h1 h2 h3 f16 f17 f18 fp fim fm fw fq fr0 fr1 hm
    refine tri_blk' (by simp [straight]) (by simp) ?_
    set M'' := execL f [.core (.pinc 18)] M' with hM''
    have g : ∀ q, q ≠ 18 → M''.p q = M'.p q := fun q hq => by
      simp [hM'', execL, exec, Function.update_apply, hq]
    have g18 : M''.p 18 = M.p 18 + 1 := by simp [hM'', execL, exec, f18]
    have gim : M''.im = M'.im := rfl
    have hsame : Same M M'' := by
      refine ⟨fun z _ => by rw [show M''.m = M'.m from rfl, fm], fw, fq, fr0, fr1, ?_, ?_⟩
      · intro q hq; rw [g q (by omega), fp q (by omega)]
      · intro z hz
        rw [gim, fim, Function.update_of_ne]
        omega
    refine ⟨⟨hI.same.trans hsame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g18⟩
    · exact data_frame key lab K M M'' hI.data hsame (fun _ => by
        rw [show M''.m = M'.m from rfl, fm])
    · rw [g 12 (by omega), fp 12 (by omega), hI.p12]
    · rw [g 13 (by omega), fp 13 (by omega), hI.p13]
    · rw [g 14 (by omega), fp 14 (by omega), hI.p14]
    · rw [g 15 (by omega), fp 15 (by omega), hI.p15]
    · intro t ht
      rw [gim, fim, Function.update_of_ne (by omega)]
      exact hI.arr t ht
    · intro z hz1 hz2
      rw [gim, fim, Function.update_of_ne (by omega)]
      exact hI.done z hz1 hz2
    · refine ⟨i', j', out ++ [a], h1, h2, by simp; omega, by rw [g 16 (by omega), f16],
        by rw [g 17 (by omega), f17], by rw [g18, e18]; push_cast; omega, ?_, ?_⟩
      · rw [hmerge, hm]; simp
      · intro t ht
        rw [gim, fim, Function.update_apply]
        simp only [List.length_append, List.length_singleton] at ht
        by_cases h : t = out.length
        · subst h
          rw [if_pos (by omega), List.getElem_append_right (le_refl _)]
          simp
        · rw [if_neg (by omega), List.getElem_append_left (by omega)]
          exact hout t (by omega)
  -- the two ways of advancing
  have left : ∀ (M' : Mem n) (hiL : i < L.length), Tmp M M' →
      List.merge (L.drop i) (R.drop j) (leB key lab) =
        L[i] :: List.merge (L.drop (i + 1)) (R.drop j) (leB key lab) →
      Tri f (takeFrom 16) M' 5 (fun M1 => Tri f (.blk [.core (.pinc 18)]) M1 1 (fun M'' =>
        MInv key lab K M0 w lo mid hi l L R M'' ∧ M''.p 18 = M.p 18 + 1)) := by
    intro M' hiL ht hm
    obtain ⟨h', e⟩ := hL i hiL
    refine take_spec K 16 (lo + i) (lo + i + j) (Or.inl rfl) M' L[i]
      (hC.congr (fun q hq => ht.hp q (by omega))) (by rw [ht.hp 16 (by omega), e16])
      (by rw [ht.hp 18 (by omega), e18]) (by rw [ht.him, hI.arr _ h', e]) _ ?_
    intro M1 a1 a2 a3 a4 a5 a6 a7
    refine finish M1 L[i] (i + 1) j (by omega) hj1 (by omega) (by rw [a1]; push_cast; ring)
      (by rw [a2 17 (by omega) (by omega), ht.hp 17 (by omega), e17])
      (by rw [a2 18 (by omega) (by omega), ht.hp 18 (by omega)])
      (fun q hq => by rw [a2 q (by omega) (by omega), ht.hp q (by omega)])
      (by rw [a3, ht.him]) (by rw [a4, ht.hm]) (by rw [a5, ht.hw]) (by rw [a6, ht.hq])
      (by rw [a7, ht.hr0]) (by rw [a7, ht.hr1]) hm
  have right : ∀ (M' : Mem n) (hjR : j < R.length), Tmp M M' →
      List.merge (L.drop i) (R.drop j) (leB key lab) =
        R[j] :: List.merge (L.drop i) (R.drop (j + 1)) (leB key lab) →
      Tri f (takeFrom 17) M' 5 (fun M1 => Tri f (.blk [.core (.pinc 18)]) M1 1 (fun M'' =>
        MInv key lab K M0 w lo mid hi l L R M'' ∧ M''.p 18 = M.p 18 + 1)) := by
    intro M' hjR ht hm
    obtain ⟨h', e⟩ := hR j hjR
    refine take_spec K 17 (mid + j) (lo + i + j) (Or.inr rfl) M' R[j]
      (hC.congr (fun q hq => ht.hp q (by omega))) (by rw [ht.hp 17 (by omega), e17])
      (by rw [ht.hp 18 (by omega), e18]) (by rw [ht.him, hI.arr _ h', e]) _ ?_
    intro M1 a1 a2 a3 a4 a5 a6 a7
    refine finish M1 R[j] i (j + 1) hi1 (by omega) (by omega)
      (by rw [a2 16 (by omega) (by omega), ht.hp 16 (by omega), e16])
      (by rw [a1]; push_cast; ring)
      (by rw [a2 18 (by omega) (by omega), ht.hp 18 (by omega)])
      (fun q hq => by rw [a2 q (by omega) (by omega), ht.hp q (by omega)])
      (by rw [a3, ht.him]) (by rw [a4, ht.hm]) (by rw [a5, ht.hw]) (by rw [a6, ht.hq])
      (by rw [a7, ht.hr0]) (by rw [a7, ht.hr1]) hm
  unfold mergeBody
  refine tri_mono (tri_seq (T1 := 38) (T2 := 1) ?_) (by omega) (fun _ h => h)
  refine tri_mono (tri_ifp (T := 36) ?_ ?_) (by omega) (fun _ h => h)
  · intro h
    rw [hI.p14, e16] at h
    have hiL : i = L.length := by omega
    have hjR : j < R.length := by omega
    refine tri_mono (right M hjR (Tmp.refl _) ?_) (by omega) (fun _ h => h)
    rw [List.drop_of_length_le (le_of_eq hiL.symm), List.drop_eq_getElem_cons hjR]
    simp
  intro h
  rw [hI.p14, e16] at h
  have hiL : i < L.length := by omega
  refine tri_mono (tri_ifp (T := 34) ?_ ?_) (by omega) (fun _ h => h)
  · intro h2
    rw [hI.p15, e17] at h2
    have hjR : j = R.length := by omega
    refine tri_mono (left M hiL (Tmp.refl _) ?_) (by omega) (fun _ h => h)
    rw [List.drop_of_length_le (le_of_eq hjR.symm), List.drop_eq_getElem_cons hiL]
    simp
  intro h2
  rw [hI.p15, e17] at h2
  have hjR : j < R.length := by omega
  obtain ⟨hl', eL⟩ := hL i hiL
  obtain ⟨hr', eR⟩ := hR j hjR
  have hm : List.merge (L.drop i) (R.drop j) (leB key lab) =
      if leB key lab L[i] R[j] then
        L[i] :: List.merge (L.drop (i + 1)) (R.drop j) (leB key lab)
      else R[j] :: List.merge (L.drop i) (R.drop (j + 1)) (leB key lab) := by
    rw [List.drop_eq_getElem_cons hiL, List.drop_eq_getElem_cons hjR, List.cons_merge_cons]
  refine tri_mono (cmp_spec key lab K (takeFrom 16) (takeFrom 17) M 5 _ hI.data L[i] R[j]
    (by rw [hC.c5, e16, hI.arr _ hl', eL]) (by rw [hC.c5, e17, hI.arr _ hr', eR]) ?_ ?_)
    (by omega) (fun _ h => h)
  · intro hle M' ht
    exact left M' hiL ht (by rw [hm, if_pos hle])
  · intro hle M' ht
    exact right M' hjR ht (by rw [hm, if_neg (by simp [hle])])

structure PInv (K : ℕ) (M0 : Mem n) (w lo : ℕ) (l done : List (Fin n)) (M : Mem n) : Prop where
  same : Same M0 M
  data : CmpData key lab K M
  p12 : M.p 12 = w
  p13 : M.p 13 = lo
  lo_le : lo ≤ n
  arr : Arr M.im ((n : ℤ) + 2) l
  out : Arr M.im (2 * (n : ℤ) + 2) done
  len : done.length = lo
  eq : passList (leB key lab) w l = done ++ passList (leB key lab) w (l.drop lo)

theorem bounds_spec (K : ℕ) (M : Mem n) (w lo : ℕ) (hC : Consts K M) (h12 : M.p 12 = w)
    (h13 : M.p 13 = lo) (hlo : lo ≤ n) :
    Tri f boundsStmt M 13 (fun M' =>
      M'.p 14 = (min (lo + w) n : ℕ) ∧ M'.p 15 = (min (min (lo + w) n + w) n : ℕ) ∧
      M'.p 16 = lo ∧ M'.p 17 = (min (lo + w) n : ℕ) ∧ M'.p 18 = lo ∧
      (∀ q, q < 14 → M'.p q = M.p q) ∧ M'.m = M.m ∧ M'.im = M.im ∧ M'.w = M.w ∧ M'.q = M.q ∧
      M'.r = M.r) := by
  unfold boundsStmt
  refine tri_bs (T2 := 12) (by simp [straight]) ?_ (by simp)
  set M1 := execL f [.padd 14 13 12] M with hM1
  have a14 : M1.p 14 = ((lo + w : ℕ) : ℤ) := by simp [hM1, execL, exec, h12, h13]
  have a1 : ∀ q, q ≠ 14 → M1.p q = M.p q := fun q hq => by
    simp [hM1, execL, exec, Function.update_apply, hq]
  have f1 : M1.m = M.m ∧ M1.im = M.im ∧ M1.w = M.w ∧ M1.q = M.q ∧ M1.r = M.r :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine tri_seq' (T1 := 3) (T2 := 8) (P := fun M2 => M2.p 14 = (min (lo + w) n : ℕ) ∧
    (∀ q, q ≠ 14 → M2.p q = M.p q) ∧ M2.m = M.m ∧ M2.im = M.im ∧ M2.w = M.w ∧ M2.q = M.q ∧
    M2.r = M.r) ?_ ?_ (by omega)
  · refine tri_mono (tri_ifp (T := 1) ?_ ?_) (by omega) (fun _ h => h)
    · intro h
      rw [a1 2 (by omega), hC.c2, a14] at h
      refine tri_blk' (by simp [straight]) (by simp) ?_
      refine ⟨?_, fun q hq => ?_, f1⟩
      · have g2 : M1.p 2 = n := by rw [a1 2 (by clear * - ; omega), hC.c2]
        have g : execL f [.core (.pcopy 14 2)] M1 = { M1 with p := Function.update M1.p 14 (M1.p 2) } := rfl
        rw [g]
        show Function.update M1.p 14 (M1.p 2) 14 = _
        rw [Function.update_self, g2]
        congr 1; clear * - h; omega
      · simp [execL, exec, Function.update_apply, hq, a1 q hq]
    · intro h
      rw [a1 2 (by omega), hC.c2, a14] at h
      refine tri_blk' (by simp) (by simp) ?_
      refine ⟨?_, a1, f1⟩
      show M1.p 14 = _
      rw [a14]; congr 1; clear * - h; omega
  rintro M2 ⟨b14, b1, g1, g2, g3, g4, g5⟩
  refine tri_bs (T2 := 7) (by simp [straight]) ?_ (by simp)
  set M3 := execL f [.padd 15 14 12] M2 with hM3
  have c15 : M3.p 15 = ((min (lo + w) n + w : ℕ) : ℤ) := by
    simp [hM3, execL, exec, b14, b1 12 (by omega), h12]
  have c1 : ∀ q, q ≠ 15 → M3.p q = M2.p q := fun q hq => by
    simp [hM3, execL, exec, Function.update_apply, hq]
  have c2 : M3.p 2 = n := by rw [c1 2 (by omega), b1 2 (by omega), hC.c2]
  have k1 : M3.m = M.m ∧ M3.im = M.im ∧ M3.w = M.w ∧ M3.q = M.q ∧ M3.r = M.r :=
    ⟨g1, g2, g3, g4, g5⟩
  refine tri_seq' (T1 := 3) (T2 := 3) (P := fun M4 =>
    M4.p 15 = (min (min (lo + w) n + w) n : ℕ) ∧
    (∀ q, q ≠ 15 → M4.p q = M2.p q) ∧ M4.m = M.m ∧ M4.im = M.im ∧ M4.w = M.w ∧ M4.q = M.q ∧
    M4.r = M.r) ?_ ?_ (by omega)
  · refine tri_mono (tri_ifp (T := 1) ?_ ?_) (by omega) (fun _ h => h)
    · intro h
      rw [c2, c15] at h
      refine tri_blk' (by simp [straight]) (by simp) ?_
      refine ⟨?_, fun q hq => ?_, k1⟩
      · have g : execL f [.core (.pcopy 15 2)] M3 = { M3 with p := Function.update M3.p 15 (M3.p 2) } := rfl
        rw [g]
        show Function.update M3.p 15 (M3.p 2) 15 = _
        rw [Function.update_self, c2]
        congr 1; clear * - h; omega
      · simp [execL, exec, Function.update_apply, hq, c1 q hq]
    · intro h
      rw [c2, c15] at h
      refine tri_blk' (by simp) (by simp) ?_
      refine ⟨?_, c1, k1⟩
      show M3.p 15 = _
      rw [c15]; congr 1; clear * - h; omega
  rintro M4 ⟨d15, d1, g1', g2', g3', g4', g5'⟩
  refine tri_blk' (by simp [straight]) (by simp) ?_
  have e13 : M4.p 13 = lo := by rw [d1 13 (by omega), b1 13 (by omega), h13]
  have e14 : M4.p 14 = (min (lo + w) n : ℕ) := by rw [d1 14 (by omega), b14]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, g1', g2', g3', g4', g5'⟩
  · simpa [execL, exec, Function.update_apply] using e14
  · simpa [execL, exec, Function.update_apply] using d15
  · simp [execL, exec, Function.update_apply, e13]
  · simpa [execL, exec, Function.update_apply] using e14
  · simp [execL, exec, Function.update_apply, e13]
  · intro q hq
    simp [execL, exec, Function.update_apply, show q ≠ 16 by omega, show q ≠ 17 by omega,
      show q ≠ 18 by omega]
    rw [d1 q (by omega), b1 q (by omega)]

set_option maxHeartbeats 1000000 in
theorem pair_spec (K : ℕ) (M0 : Mem n) (w lo : ℕ) (hw : 0 < w) (l done : List (Fin n))
    (hl : l.length = n) (M : Mem n) (h : PInv key lab K M0 w lo l done M) (hlo : lo < n) :
    ∃ T, Tri f pairStmt M T (fun M' => (∃ lo' done', PInv key lab K M0 w lo' l done' M' ∧
      lo < lo' ∧ T + 2 + 100 * (n - lo') ≤ 100 * (n - lo))) := by
  obtain ⟨mid, hmid'⟩ : ∃ m, m = min (lo + w) n := ⟨_, rfl⟩
  obtain ⟨hi, hhi'⟩ : ∃ m, m = min (mid + w) n := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ m, m = (l.drop lo).take w := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ m, m = (l.drop (lo + w)).take w := ⟨_, rfl⟩
  have hbounds : lo < mid ∧ mid ≤ hi ∧ hi ≤ n ∧ mid ≤ n := by
    clear * - hmid' hhi' hlo hw; omega
  obtain ⟨hlomid, hmidhi, hin, hmidn⟩ := hbounds
  have hmw : mid < n → mid = lo + w := by clear * - hmid'; omega
  have hfull : lo + 2 * w ≤ n → lo + 2 * w = hi := by clear * - hmid' hhi'; omega
  have hshort : ¬ lo + 2 * w ≤ n → hi = n := by clear * - hmid' hhi'; omega
  have hLlen : L.length = mid - lo := by
    rw [hLdef, List.length_take, List.length_drop, hl, hmid']
    clear * - hlo; omega
  have hRlen : R.length = hi - mid := by
    rw [hRdef, List.length_take, List.length_drop, hl, hhi', hmid']
    clear * - hlo; omega
  have hmid : mid = lo + L.length := by clear * - hLlen hlomid; omega
  have hhi : hi = mid + R.length := by clear * - hRlen hmidhi; omega
  have hlohi : lo < hi := lt_of_lt_of_le hlomid hmidhi
  have hL : ∀ t (h : t < L.length), ∃ h' : lo + t < l.length, L[t] = l[lo + t] := by
    intro t ht
    refine ⟨by clear * - ht hmid hmidn hl; omega, ?_⟩
    simp [hLdef]
  have hR : ∀ t (h : t < R.length), ∃ h' : mid + t < l.length, R[t] = l[mid + t] := by
    intro t ht
    have hb : mid + t < n := by clear * - ht hhi hin; omega
    have : mid = lo + w := hmw (lt_of_le_of_lt (Nat.le_add_right _ _) hb)
    refine ⟨by rw [hl]; exact hb, ?_⟩
    simp [hRdef, this]
  have hbs := bounds_spec (f := f) K M w lo h.data.consts h.p12 h.p13 h.lo_le
  rw [← hmid', ← hhi'] at hbs
  clear hmid' hhi' hLlen hRlen hmw
  refine ⟨13 + (50 * (hi - lo) + 1) + 1, ?_⟩
  unfold pairStmt
  refine tri_seq' (T1 := 13) (T2 := 50 * (hi - lo) + 1 + 1)
    hbs ?_ (by clear * - ; omega)
  rintro M1 ⟨e14, e15, e16, e17, e18, ep, em, eim, ew, eq, er⟩
  have hsame : Same M M1 := ⟨fun _ _ => by rw [em], ew, eq, by rw [er], by rw [er],
    fun q hq => ep q (by omega), fun _ _ => by rw [eim]⟩
  have hI : MInv key lab K M1 w lo mid hi l L R M1 :=
    ⟨Same.refl _, data_frame key lab K M M1 h.data hsame (fun _ => by rw [em]),
      by rw [ep 12 (by omega), h.p12], by rw [ep 13 (by omega), h.p13], e14, e15,
      by rw [eim]; exact h.arr, fun _ _ _ => rfl,
      ⟨0, 0, [], Nat.zero_le _, Nat.zero_le _, rfl, e16, e17, e18, by simp,
        fun t ht => absurd ht (Nat.not_lt_zero _)⟩⟩
  refine tri_seq' (T1 := 50 * (hi - lo) + 1) (T2 := 1)
    (P := fun M2 => MInv key lab K M1 w lo mid hi l L R M2 ∧ M2.p 18 = hi) ?_ ?_
    (by clear * - ; omega)
  swap
  · rintro M2 ⟨h2, e2⟩
    obtain ⟨i, j, out, hi1, hj1, hlen, f16, f17, f18, hmerge, hout⟩ := h2.ex
    have hk : lo + i + j = hi := by rw [f18] at e2; exact_mod_cast e2
    have hii : i = L.length := by clear * - hk hi1 hj1 hmid hhi; omega
    have hjj : j = R.length := by clear * - hk hi1 hj1 hmid hhi; omega
    rw [List.drop_of_length_le (le_of_eq hii.symm), List.drop_of_length_le (le_of_eq hjj.symm),
      List.nil_merge, List.append_nil] at hmerge
    refine tri_blk' (by simp [straight]) (by simp) ?_
    set M3 := execL f [.core (.pcopy 13 15)] M2 with hM3
    have g13 : M3.p 13 = hi := by simp [hM3, execL, exec, h2.p15]
    have gp : ∀ q, q ≠ 13 → M3.p q = M2.p q := fun q hq => by
      simp [hM3, execL, exec, Function.update_apply, hq]
    have h12 : Same M0 M2 := (h.same.trans hsame).trans h2.same
    refine ⟨hi, done ++ out, ?_, hlohi, by clear * - hlohi hin; omega⟩
    have h03 : Same M0 M3 := ⟨h12.hm, h12.hw, h12.hq, h12.hr0, h12.hr1,
      fun q hq => by rw [gp q (by omega), h12.hp q hq], h12.him⟩
    have outlen : out.length = hi - lo := by clear * - hlen hk hii hjj; omega
    refine ⟨h03, ?_, by rw [gp 12 (by omega), h2.p12], g13, hin, h2.arr, ?_, ?_, ?_⟩
    · refine ⟨h2.data.consts.congr (fun q hq => gp q (by omega)), h2.data.keys, h2.data.labs⟩
    · intro t ht
      show M2.im _ = _
      by_cases htd : t < done.length
      · rw [List.getElem_append_left htd]
        have := h.len
        have hdl := h.len
        rw [h2.done _ (by clear * - ; omega) (by clear * - htd hdl; omega), eim]
        exact h.out t htd
      · have hdl := h.len
        have hle : done.length ≤ t := Nat.le_of_not_lt htd
        rw [List.getElem_append_right hle]
        simp only [List.length_append] at ht
        have := hout (t - done.length) (by clear * - ht hle; omega)
        rw [← this]
        congr 1
        clear * - hle hdl; omega
    · rw [List.length_append, h.len, outlen]; clear * - hlohi; omega
    · have e : passList (leB key lab) w (l.drop (lo + 2 * w)) =
          passList (leB key lab) w (l.drop hi) := by
        by_cases hc : lo + 2 * w ≤ n
        · rw [hfull hc]
        · have : hi = n := hshort hc
          rw [List.drop_of_length_le (show l.length ≤ lo + 2 * w by clear * - hc hl; omega),
            List.drop_of_length_le (show l.length ≤ hi by clear * - this hl; omega)]
      rw [h.eq, passList_step _ w hw (l.drop lo), List.drop_drop, List.drop_drop, e, ← hLdef,
        ← hRdef, hmerge, List.append_assoc]
  refine tri_mono (tri_whl (I := MInv key lab K M1 w lo mid hi l L R)
    (V := fun M => 50 * (hi - (M.p 18).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · intro M2 h2 hx
    refine ⟨h2, ?_⟩
    obtain ⟨i, j, out, hi1, hj1, hlen, f16, f17, f18, hmerge, hout⟩ := h2.ex
    rw [f18, h2.p15] at hx
    rw [f18]; congr 1; clear * - hx hi1 hj1 hmid hhi; omega
  · intro M2 h2 hx
    have h2' : MInv key lab K M1 w lo mid hi l L R M2 := h2
    refine ⟨40, tri_mono (merge_body key lab K M1 w lo mid hi l L R hl hmid hhi hin hL hR M2
      h2' hx) le_rfl ?_⟩
    rintro M3 ⟨h3, e3⟩
    refine ⟨h3, ?_⟩
    rw [h2.p15] at hx
    obtain ⟨i, j, out, _, _, _, _, _, f18, _, _⟩ := h2'.ex
    rw [e3, f18]; rw [f18] at hx
    have e1 : (((lo + i + j : ℕ) : ℤ) + 1).toNat = lo + i + j + 1 := by clear * - ; omega
    have e2 : lo + i + j < hi := by exact_mod_cast hx
    simp only [e1, Int.toNat_natCast]
    clear * - e2; omega
  · exact hI
  · rw [e18, Int.toNat_natCast]

theorem copy_spec (K : ℕ) (M0 M : Mem n) (hC : Consts K M) (out : List (Fin n))
    (hlen : out.length = n) (hout : Arr M.im (2 * (n : ℤ) + 2) out) (hs : Same M0 M) :
    Tri f copyStmt M (10 * n + 2) (fun M' => Same M0 M' ∧ Arr M'.im ((n : ℤ) + 2) out ∧
      M'.m = M.m ∧ M'.p 12 = M.p 12 ∧ (∀ z : ℤ, z < 2 → M'.im z = M.im z) ∧
      (∀ z : ℤ, 2 ≤ z → z < n + 2 → M'.im z = M.im z)) := by
  unfold copyStmt
  refine tri_bs (T2 := 10 * n + 1) (by simp [straight]) ?_ (by simp; omega)
  set M1 := execL f [.core (.pset 16 0)] M with hM1
  have a16 : M1.p 16 = 0 := by simp [hM1, execL, exec]
  have a1 : ∀ q, q ≠ 16 → M1.p q = M.p q := fun q hq => by
    simp [hM1, execL, exec, Function.update_apply, hq]
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ n ∧ M'.p 16 = t ∧
    (∀ q, q < 16 → M'.p q = M.p q) ∧ M'.m = M.m ∧ M'.w = M.w ∧ M'.q = M.q ∧ M'.r = M.r ∧
    (∀ s (h : s < out.length), s < t → M'.im ((n : ℤ) + 2 + s) = (out[s].val : ℕ)) ∧
    (∀ z : ℤ, (z < n + 2 ∨ 2 * n + 2 ≤ z) → M'.im z = M.im z))
    (V := fun M' => 10 * (n - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, ep, em, ew, eq, er, ea, ei⟩ hx
    rw [e16, ep 2 (by omega), hC.c2] at hx
    have htn : t = n := by omega
    refine ⟨?_, fun s hs' => ea s hs' (by omega), em, ep 12 (by omega),
      fun z hz => ei z (Or.inl (by omega)), fun z _ hz => ei z (Or.inl hz)⟩
    refine ⟨fun z hz => by rw [em, hs.hm z hz], ew.trans hs.hw, eq.trans hs.hq,
      by rw [er, hs.hr0], by rw [er, hs.hr1], fun q hq => by rw [ep q (by omega), hs.hp q hq],
      fun z hz => by rw [ei z (by omega), hs.him z hz]⟩
  · rintro M' ⟨t, ht, e16, ep, em, ew, eq, er, ea, ei⟩ hx
    rw [e16, ep 2 (by omega), hC.c2] at hx
    have htn : t < n := by omega
    refine ⟨5, tri_blk' (by simp [straight]) (by simp) ?_⟩
    set M2 := execL f [.padd 22 6 16, .iload 23 22, .padd 22 5 16, .istore 22 23,
      .core (.pinc 16)] M' with hM2
    have e6 : M'.p 6 = 2 * n + 2 := by rw [ep 6 (by omega), hC.c6]
    have e5 : M'.p 5 = n + 2 := by rw [ep 5 (by omega), hC.c5]
    have hv : M'.im (2 * (n : ℤ) + 2 + t) = (out[t].val : ℕ) := by
      rw [ei _ (Or.inr (by omega))]; exact hout t (by omega)
    have g16 : M2.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM2, execL, exec, Function.update_apply, e16]
    have gim : M2.im = Function.update M'.im ((n : ℤ) + 2 + t) (out[t].val : ℕ) := by
      simp [hM2, execL, exec, Function.update_apply, e5, e6, e16, hv]
    have gp : ∀ q, q < 16 → M2.p q = M.p q := fun q hq => by
      rw [← ep q hq]
      simp [hM2, execL, exec, Function.update_apply, show q ≠ 16 by omega,
        show q ≠ 22 by omega, show q ≠ 23 by omega]
    refine ⟨⟨t + 1, htn, g16, gp, em, ew, eq, er, ?_, ?_⟩, ?_⟩
    · intro s hs' hst
      rw [gim, Function.update_apply]
      split
      · next h => 
        have : s = t := by omega
        subst this; rfl
      · exact ea s hs' (by omega)
    · intro z hz
      rw [gim, Function.update_of_ne (by omega), ei z hz]
    · simp only [g16, e16, Int.toNat_natCast]; omega
  · exact ⟨0, by omega, by simpa using a16, fun q hq => a1 q (by omega), rfl, rfl, rfl, rfl,
      fun s _ h => by omega, fun _ _ => rfl⟩
  · simp only [a16, Int.toNat_zero]; omega

def npass (n w : ℕ) : ℕ := if _h : w < n ∧ 0 < w then npass n (2 * w) + 1 else 0
termination_by n - w

theorem npass_le (t : ℕ) : npass n (2 ^ t) + t ≤ max t (Nat.log 2 (n + 1) + 1) := by
  induction hm : n - 2 ^ t using Nat.strong_induction_on generalizing t with
  | _ m ih =>
    rw [npass]
    split
    · next h =>
      have h2 : 2 ^ t ≤ n + 1 := by omega
      have h3 : t ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le one_lt_two h2
      have e : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ]; ring
      rw [e]
      have := ih (n - 2 ^ (t + 1)) (by rw [← e]; omega) (t + 1) rfl
      omega
    · omega

theorem sort_spec (K : ℕ) (M : Mem n) (hd : CmpData key lab K M)
    (ha : Arr M.im ((n : ℤ) + 2) (List.finRange n)) :
    Tri f sortStmt M (200 * (n + 1) * (Nat.log 2 (n + 1) + 2)) (fun M' => Same M M' ∧
      CmpData key lab K M' ∧ Arr M'.im ((n : ℤ) + 2) (sorted key lab)) := by
  unfold sortStmt
  refine tri_bs (T2 := npass n 1 * (110 * n + 10) + 1) (by simp [straight]) ?_ ?_
  swap
  · have h1 := npass_le (n := n) 0
    rw [pow_zero] at h1
    have h2 : npass n 1 ≤ Nat.log 2 (n + 1) + 1 := by omega
    have h3 := Nat.mul_le_mul_right (110 * n + 10) h2
    simp only [List.length_cons, List.length_nil]
    nlinarith
  set M1 := execL f [.core (.pcopy 12 1)] M with hM1
  have a12 : M1.p 12 = ((1 : ℕ) : ℤ) := by simp [hM1, execL, exec, hd.consts.c1]
  have a1 : ∀ q, q ≠ 12 → M1.p q = M.p q := fun q hq => by
    simp [hM1, execL, exec, Function.update_apply, hq]
  have s1 : Same M M1 := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun q hq => a1 q (by omega),
    fun _ _ => rfl⟩
  have d1 : CmpData key lab K M1 := data_frame key lab K M M1 hd s1 (fun _ => rfl)
  refine tri_mono (tri_whl (I := fun M' => Same M M' ∧ CmpData key lab K M' ∧
      ∃ (w : ℕ) (l : List (Fin n)), 0 < w ∧ M'.p 12 = w ∧ Arr M'.im ((n : ℤ) + 2) l ∧
      l.Perm (List.finRange n) ∧ Blocks (leB key lab) w l ∧
      sortList (leB key lab) n w l = sorted key lab)
    (V := fun M' => npass n (M'.p 12).toNat * (110 * n + 10)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨hs, hd', w, l, hw, e12, harr, hperm, hbl, hsort⟩ hx
    refine ⟨hs, hd', ?_⟩
    rw [e12, hd'.consts.c2] at hx
    rw [sortList, dif_neg (by omega)] at hsort
    rwa [hsort] at harr
  · rintro M' ⟨hs, hd', w, l, hw, e12, harr, hperm, hbl, hsort⟩ hx
    rw [e12, hd'.consts.c2] at hx
    have hwn : w < n := by omega
    have hl : l.length = n := by simpa using hperm.length_eq
    refine ⟨110 * n + 5, ?_⟩
    refine tri_seq' (T1 := 100 * n + 2) (T2 := 10 * n + 3)
      (P := fun M2 => Same M' M2 ∧ CmpData key lab K M2 ∧ M2.p 12 = w ∧
        Arr M2.im ((n : ℤ) + 2) l ∧ Arr M2.im (2 * (n : ℤ) + 2) (passList (leB key lab) w l))
      ?_ ?_ (by omega)
    · refine tri_bs (T2 := 100 * n + 1) (by simp [straight]) ?_ (by simp; omega)
      set M2 := execL f [.core (.pset 13 0)] M' with hM2
      have b13 : M2.p 13 = 0 := by simp [hM2, execL, exec]
      have b1 : ∀ q, q ≠ 13 → M2.p q = M'.p q := fun q hq => by
        simp [hM2, execL, exec, Function.update_apply, hq]
      have s2 : Same M' M2 := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun q hq => b1 q (by omega),
        fun _ _ => rfl⟩
      have d2 : CmpData key lab K M2 := data_frame key lab K M' M2 hd' s2 (fun _ => rfl)
      refine tri_mono (tri_whl (I := fun M3 => ∃ lo done, PInv key lab K M' w lo l done M3)
        (V := fun M3 => 100 * (n - (M3.p 13).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
      · rintro M3 ⟨lo, done, h⟩ hx
        rw [h.p13, h.data.consts.c2] at hx
        have : lo = n := by have := h.lo_le; omega
        refine ⟨h.same, h.data, h.p12, h.arr, ?_⟩
        have e := h.eq
        rw [this, List.drop_of_length_le (le_of_eq hl), passList_nil, List.append_nil] at e
        rw [e]; exact h.out
      · rintro M3 ⟨lo, done, h⟩ hx
        rw [h.p13, h.data.consts.c2] at hx
        obtain ⟨T, hT⟩ := pair_spec key lab K M' w lo hw l done hl M3 h (f := f) (by omega)
        refine ⟨T, tri_mono hT le_rfl ?_⟩
        rintro M4 ⟨lo', done', h', hlt, hc⟩
        refine ⟨⟨lo', done', h'⟩, ?_⟩
        simp only [h'.p13, h.p13, Int.toNat_natCast]; omega
      · exact ⟨0, [], s2, d2, by rw [b1 12 (by omega), e12], by simpa using b13, by omega, harr,
          fun t ht => by simp at ht, rfl, by simp⟩
      · simp only [b13, Int.toNat_zero]; omega
    · rintro M2 ⟨s2, d2, e12', harr2, hout⟩
      refine tri_seq' (T1 := 10 * n + 2) (T2 := 1)
        (copy_spec K M2 M2 d2.consts (passList (leB key lab) w l)
          (by rw [passList_length _ w hw, hl]) hout (Same.refl _)) ?_ (by omega)
      rintro M3 ⟨s3, harr3, m3, p3, _, _⟩
      refine tri_blk' (by simp [straight]) (by simp) ?_
      set M4 := execL f [.padd 12 12 12] M3 with hM4
      have c12 : M4.p 12 = ((2 * w : ℕ) : ℤ) := by
        simp [hM4, execL, exec, p3, e12']; ring
      have c1 : ∀ q, q ≠ 12 → M4.p q = M3.p q := fun q hq => by
        simp [hM4, execL, exec, Function.update_apply, hq]
      have s4 : Same M3 M4 := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun q hq => c1 q (by omega),
        fun _ _ => rfl⟩
      have s14 : Same M' M4 := (s2.trans s3).trans s4
      have d4 : CmpData key lab K M4 :=
        data_frame key lab K M2 M4 d2 (s3.trans s4) (fun _ => by
          rw [show M4.m = M3.m from rfl, m3])
      refine ⟨⟨hs.trans s14, d4, 2 * w, passList (leB key lab) w l, by omega, c12, harr3,
        (passList_perm _ w hw l).trans hperm,
        blocks_pass _ (leB_trans key lab) (leB_total key lab) w hw l hbl, ?_⟩, ?_⟩
      · rw [← hsort]
        conv_rhs => rw [sortList]
        rw [dif_pos ⟨hwn, hw⟩]
      · simp only [c12, e12, Int.toNat_natCast]
        have : npass n w = npass n (2 * w) + 1 := by
          conv_lhs => rw [npass]
          rw [dif_pos ⟨hwn, hw⟩]
        rw [this, Nat.add_mul]; omega
  · exact ⟨s1, d1, 1, List.finRange n, one_pos, a12, ha, List.Perm.refl _, blocks_one _ _, rfl⟩
  · simp only [a12, Int.toNat_natCast]; omega

end ARGFContract.Dev.RAM
end

section
/-! Exchange arguments for prefix sets. -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

variable {n : ℕ} (lab : Fin n → ℕ)

def part (S : Finset (Fin n)) (a : ℕ) : Finset (Fin n) := S.filter (fun i => lab i = a)

theorem card_part_swap (A : Finset (Fin n)) (i j : Fin n) (hi : i ∈ A) (hj : j ∉ A)
    (hl : lab i = lab j) (a : ℕ) :
    (part lab (insert j (A.erase i)) a).card = (part lab A a).card := by
  unfold part
  rw [filter_insert, filter_erase]
  by_cases h : lab j = a
  · rw [if_pos h, card_insert_of_notMem (by simp [hj]),
      card_erase_add_one (by simp [hi, hl, h])]
  · rw [if_neg h, Finset.erase_eq_of_notMem (by simp [hl, h])]

/-- If `A` and `B` have the same block counts and `i ∈ A \ B`, some `j ∈ B \ A` is in the same
block. -/
theorem exists_partner (A B : Finset (Fin n)) (h : ∀ a, (part lab A a).card = (part lab B a).card)
    (i : Fin n) (hi : i ∈ A \ B) : ∃ j ∈ B \ A, lab i = lab j := by
  rw [mem_sdiff] at hi
  by_contra hc
  push Not at hc
  have hsub : part lab B (lab i) ⊆ (part lab A (lab i)).erase i := by
    intro j hj
    simp only [part, mem_filter] at hj
    rw [mem_erase]
    refine ⟨fun e => hi.2 (e ▸ hj.1), ?_⟩
    simp only [part, mem_filter]
    refine ⟨?_, hj.2⟩
    by_contra hjA
    exact hc j (mem_sdiff.mpr ⟨hj.1, hjA⟩) hj.2.symm
  have := card_le_card hsub
  rw [card_erase_of_mem (by simp [part, hi.1]), ← h] at this
  have : 0 < (part lab A (lab i)).card := card_pos.mpr ⟨i, by simp [part, hi.1]⟩
  omega

/-- Exchange induction. -/
theorem exchange (g : Finset (Fin n) → ℝ) (ε : ℝ) (B : Finset (Fin n)) (A : Finset (Fin n))
    (h : ∀ a, (part lab A a).card = (part lab B a).card)
    (hstep : ∀ (S : Finset (Fin n)) (i j : Fin n), i ∈ A \ B → j ∈ B \ A → lab i = lab j →
      i ∈ S → j ∉ S → g (insert j (S.erase i)) ≤ g S + ε) :
    g B ≤ g A + ε * (A \ B).card := by
  induction hk : (A \ B).card generalizing A with
  | zero =>
    have h1 : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)
    have hcard : B.card ≤ A.card := by
      have h2 : B \ A = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro j hj
        obtain ⟨i, hi, _⟩ := exists_partner lab B A (fun a => (h a).symm) j hj
        exact (mem_sdiff.mp hi).2 (h1 (mem_sdiff.mp hi).1)
      exact card_le_card (sdiff_eq_empty_iff_subset.mp h2)
    rw [eq_of_subset_of_card_le h1 hcard]
    simp
  | succ k ih =>
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (A \ B).card by omega)
    obtain ⟨j, hj, hl⟩ := exists_partner lab A B h i hi
    have hi' := mem_sdiff.mp hi
    have hj' := mem_sdiff.mp hj
    set A' := insert j (A.erase i) with hA'
    have hsd : A' \ B = (A \ B).erase i := by
      ext z
      simp only [hA', mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, h3⟩
        · exact absurd hj'.1 h3
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    have hsd2 : B \ A' ⊆ B \ A := by
      intro z hz
      simp only [hA', mem_sdiff, mem_insert, mem_erase, not_or, not_and] at hz ⊢
      refine ⟨hz.1, fun hzA => ?_⟩
      have : z ≠ i := fun e => hi'.2 (e ▸ hz.1)
      exact hz.2.2 this hzA
    have hk' : (A' \ B).card = k := by rw [hsd, card_erase_of_mem hi]; omega
    have := ih A' (fun a => by rw [hA', card_part_swap lab A i j hi'.1 hj'.2 hl, h])
      (fun S i' j' hi'' hj'' hl' hiS hjS => by
        rw [hsd] at hi''
        exact hstep S i' j' (mem_of_mem_erase hi'') (hsd2 hj'') hl' hiS hjS) hk'
    have h1 := hstep A i j hi hj hl hi'.1 hj'.2
    rw [← hA'] at h1
    push_cast
    linarith

/-- Competency exchange. -/
theorem f_le_of_competent (p : Fin n → ℝ) (f : Finset (Fin n) → ℝ)
    (hf : ARGFContract.Hardness.IsARGF p f) (A B : Finset (Fin n))
    (h : ∀ a, (part lab A a).card = (part lab B a).card)
    (hp : ∀ i ∈ A \ B, ∀ j ∈ B \ A, lab i = lab j → p i ≤ p j) : f A ≤ f B := by
  have := exchange lab (fun S => -f S) 0 B A h (fun S i j hi hj hl hiS hjS => by
    have h1 := hf.2.2.2 j i (S.erase i) (fun h => hjS (mem_of_mem_erase h))
      (notMem_erase i S) (hp i hi j hj hl)
    rw [insert_erase hiS] at h1
    linarith)
  linarith

/-- Cost exchange. -/
theorem cost_le_of (c : Fin n → ℝ) (ε : ℝ) (A B : Finset (Fin n))
    (h : ∀ a, (part lab A a).card = (part lab B a).card)
    (hc : ∀ i ∈ A \ B, ∀ j ∈ B \ A, lab i = lab j → c j ≤ c i + ε) :
    ∑ i ∈ B, c i ≤ ∑ i ∈ A, c i + ε * (A \ B).card := by
  refine exchange lab (fun S => ∑ i ∈ S, c i) ε B A h (fun S i j hi hj hl hiS hjS => ?_)
  rw [sum_insert (fun h => hjS (mem_of_mem_erase h))]
  have := sum_erase_add S c hiS
  have := hc i hi j hj hl
  linarith

variable (key : Fin n → ℝ)

theorem prefSet_key_le (x : ℕ → ℕ) (i j : Fin n) (hj : j ∈ prefSet key lab x)
    (hi : i ∉ prefSet key lab x) (hl : lab i = lab j) : key j ≤ key i := by
  classical
  simp only [prefSet, mem_filter, mem_univ, true_and, not_lt] at hj hi
  by_contra hc
  have hij : precedes key i j := Or.inl (not_le.mp hc)
  have : rank key lab i < rank key lab j := by
    unfold rank
    refine card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hz ⊢
      refine ⟨hz.1.trans hl, ?_⟩
      rcases hz.2 with h1 | ⟨h1, h2⟩
      · exact Or.inl (lt_trans h1 (not_le.mp hc))
      · exact Or.inl (h1 ▸ not_le.mp hc)
    · have := hsub (show i ∈ univ.filter (fun z => lab z = lab j ∧ precedes key z j) by
        simp [hl, hij])
      rw [mem_filter] at this
      rcases this.2.2 with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  rw [← hl] at hj
  omega

theorem card_part_prefSet (x : ℕ → ℕ) (a : ℕ) (hx : x a ≤ cnt lab a) :
    (part lab (prefSet key lab x) a).card = x a := by
  classical
  have e : part lab (prefSet key lab x) a =
      (univ.filter (fun i => lab i = a)).filter (fun i => rank key lab i < x a) := by
    ext i
    simp only [part, prefSet, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm ▸ h2, h1⟩
  have himg : (part lab (prefSet key lab x) a).image (rank key lab) = range (x a) := by
    ext y
    rw [e]
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, ⟨_, h2⟩, rfl⟩; exact h2
    · intro hy
      obtain ⟨i, h1, h2⟩ := exists_rank key lab a y (by omega)
      exact ⟨i, ⟨h1, h2 ▸ hy⟩, h2⟩
  have := congrArg card himg
  rw [card_range, card_image_of_injOn] at this
  · exact this
  · intro i hi j hj h
    rw [e] at hi hj
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact rank_inj key lab i j (hi.1.trans hj.1.symm) h

end ARGFContract.Dev.RAM
end

section
/-! Pieces shared by the final programs. -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

variable {n : ℕ} {f : Finset (Fin n) → ℝ}

theorem encodeReals_cost (c p : Fin n → ℝ) (i : Fin n) : encodeReals c p (i.val : ℤ) = c i := by
  unfold encodeReals
  rw [dif_pos ⟨by omega, by simp⟩]
  simp

theorem encodeReals_comp (c p : Fin n → ℝ) (i : Fin n) :
    encodeReals c p ((n : ℤ) + i.val) = p i := by
  have e : ((n : ℤ) + i.val - n).toNat = i.val := by omega
  unfold encodeReals
  rw [dif_neg (by have := i.isLt; omega), dif_pos ⟨by omega, by rw [e]; exact i.isLt⟩]
  simp

theorem encodeInts_zero (m : ℕ) (lab : Fin n → ℕ) : encodeInts m lab 0 = n := by
  simp [encodeInts]

theorem encodeInts_one (m : ℕ) (lab : Fin n → ℕ) : encodeInts m lab 1 = m := by
  simp [encodeInts]

theorem encodeInts_lab (m : ℕ) (lab : Fin n → ℕ) (i : Fin n) :
    encodeInts m lab (2 + (i.val : ℤ)) = lab i := by
  have e : (2 + (i.val : ℤ) - 2).toNat = i.val := by omega
  unfold encodeInts
  rw [if_neg (by omega), if_neg (by omega), dif_pos ⟨by omega, by rw [e]; exact i.isLt⟩]
  simp

theorem logb (n : ℕ) : Nat.log 2 (n + 1) ≤ n := by
  have := Nat.log_lt_of_lt_pow (b := 2) (y := n + 1) (x := n + 1) (by omega) Nat.lt_two_pow_self
  omega

theorem encodeInts_high (m : ℕ) (lab : Fin n → ℕ) (z : ℤ) (hz : (n : ℤ) + 2 ≤ z) :
    encodeInts m lab z = 0 := by
  unfold encodeInts
  rw [if_neg (by clear * - hz; omega), if_neg (by clear * - hz; omega),
    dif_neg (by clear * - hz; omega)]

theorem agentAt_val (i : Fin n) : agentAt n (i.val : ℤ) = some i := by
  unfold agentAt
  rw [dif_pos ⟨by omega, by simp⟩]
  simp

theorem agentAt_nat (t : ℕ) (h : t < n) : agentAt n (t : ℤ) = some ⟨t, h⟩ :=
  agentAt_val ⟨t, h⟩

def eraseAll : Stmt :=
  .seq (.blk [.core (.pset 16 0)]) (.whl 16 2 (.blk [.eraseAgent 16, .core (.pinc 16)]))

theorem eraseAll_spec (M : Mem n) (h2 : M.p 2 = n) :
    Tri f eraseAll M (4 * n + 2) (fun M' => M'.w = ∅ ∧ M'.r = M.r ∧ M'.m = M.m ∧
      M'.im = M.im ∧ M'.q = M.q ∧ ∀ q, q ≠ 16 → M'.p q = M.p q) := by
  unfold eraseAll
  refine tri_bs (T2 := 4 * n + 1) (by simp [straight]) ?_ (by simp; omega)
  set M1 := execL f [.core (.pset 16 0)] M with hM1
  have a16 : M1.p 16 = 0 := by simp [hM1, execL, exec]
  have a1 : ∀ q, q ≠ 16 → M1.p q = M.p q := fun q hq => by
    simp [hM1, execL, exec, Function.update_apply, hq]
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ n ∧ M'.p 16 = t ∧
    (∀ q, q ≠ 16 → M'.p q = M.p q) ∧ M'.r = M.r ∧ M'.m = M.m ∧ M'.im = M.im ∧ M'.q = M.q ∧
    (∀ j ∈ M'.w, t ≤ j.val))
    (V := fun M' => 4 * (n - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, ep, er, em, ei, eq, ew⟩ hx
    rw [e16, ep 2 (by omega), h2] at hx
    refine ⟨?_, er, em, ei, eq, ep⟩
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    have := ew j hj
    have := j.isLt
    omega
  · rintro M' ⟨t, ht, e16, ep, er, em, ei, eq, ew⟩ hx
    rw [e16, ep 2 (by omega), h2] at hx
    have htn : t < n := by omega
    refine ⟨2, tri_blk' (by simp [straight]) (by simp) ?_⟩
    set M2 := execL f [.eraseAgent 16, .core (.pinc 16)] M' with hM2
    have ha : agentAt n (M'.p 16) = some ⟨t, htn⟩ := by rw [e16]; exact agentAt_nat t htn
    have ha' : agentAt n (t : ℤ) = some ⟨t, htn⟩ := agentAt_nat t htn
    have g16 : M2.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM2, execL, exec, ha', e16]
    have gw : M2.w = M'.w.erase ⟨t, htn⟩ := by simp [hM2, execL, exec, ha', e16]
    have gp : ∀ q, q ≠ 16 → M2.p q = M.p q := fun q hq => by
      rw [← ep q hq]; simp [hM2, execL, exec, ha', e16, Function.update_apply, hq]
    refine ⟨⟨t + 1, htn, g16, gp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [← er]; simp [hM2, execL, exec, ha', e16]
    · rw [← em]; simp [hM2, execL, exec, ha', e16]
    · rw [← ei]; simp [hM2, execL, exec, ha', e16]
    · rw [← eq]; simp [hM2, execL, exec, ha', e16]
    · intro j hj
      rw [gw, mem_erase] at hj
      have := ew j hj.2
      have : j.val ≠ t := fun e => hj.1 (Fin.ext e)
      omega
    · simp only [g16, e16, Int.toNat_natCast]; omega
  · exact ⟨0, by omega, by simpa using a16, a1, rfl, rfl, rfl, rfl, fun _ _ => Nat.zero_le _⟩
  · simp only [a16, Int.toNat_zero]; omega

end ARGFContract.Dev.RAM
end

section
/-! The enumeration program (Algorithm 7): sort, then walk through all profiles like an
odometer, querying each prefix set once. -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

variable {n : ℕ} {f : Finset (Fin n) → ℝ}

/-- Pointer 29 := the agent at position `ptr[j]` of block `ptr[a]`. -/
def locate (a j : ℕ) : List OracleInstr :=
  [.padd 26 7 a, .iload 27 26, .padd 27 27 j, .padd 28 5 27, .iload 29 28]

def countStmt : Stmt :=
  .seq (.blk [.core (.pset 16 0)])
    (.whl 16 2 (.blk [.padd 22 4 16, .iload 23 22, .padd 24 9 23, .iload 25 24, .padd 25 25 1,
      .istore 24 25, .core (.pinc 16)]))

def startStmt : Stmt :=
  .seq (.blk [.core (.pset 16 0), .core (.pset 20 0)])
    (.whl 16 3 (.blk [.padd 22 7 16, .istore 22 20, .padd 23 9 16, .iload 24 23, .padd 20 20 24,
      .core (.pinc 16)]))

def saveStmt : Stmt :=
  .seq (.blk [.core (.pset 16 0), .core (.add 14 12 1)])
    (.whl 16 3 (.blk [.padd 22 10 16, .iload 23 22, .padd 24 11 16, .istore 24 23,
      .core (.pinc 16)]))

def evalStmt : Stmt :=
  .seq (.blk [.query 11, .core (.sub 12 11 9), .core (.sub 13 12 14)])
    (.ifr 13 (.blk []) saveStmt)

def dropBody : Stmt :=
  .blk ([.psub 23 23 1] ++ locate 18 23 ++
    [.eraseAgent 29, .core (.load 10 29), .core (.sub 9 9 10)])

def digitBody : Stmt :=
  .seq (.blk [.padd 22 10 18, .iload 23 22, .padd 24 9 18, .iload 25 24])
    (.ifp 25 23
      (.seq (.whl 0 23 dropBody) (.blk [.istore 22 23, .core (.pinc 18)]))
      (.blk (locate 18 23 ++ [.insertAgent 29, .core (.load 10 29), .core (.add 9 9 10),
        .padd 23 23 1, .istore 22 23, .core (.pset 17 1), .core (.pcopy 18 3)])))

def incStmt : Stmt :=
  .seq (.blk [.core (.pset 17 0), .core (.pset 18 0)]) (.whl 18 3 digitBody)

def iterStmt : Stmt :=
  .seq incStmt (.seq (.blk [.core (.pcopy 19 17)]) (.ifp 17 0 (.blk []) evalStmt))

def buildInner : Stmt :=
  .blk (locate 16 31 ++ [.insertAgent 29, .core (.pinc 31)])

def buildOuter : Stmt :=
  .seq (.blk [.padd 22 11 16, .iload 23 22, .core (.pset 31 0)])
    (.seq (.whl 31 23 buildInner) (.blk [.core (.pinc 16)]))

def enumStmt (kc : List OracleInstr) : Stmt :=
  .seq (initStmt kc) (.seq sortStmt (.seq countStmt (.seq startStmt
  (.seq (.blk [.core (.add 9 1 1), .query 11, .core (.sub 14 11 9), .core (.pset 19 1)])
  (.seq (.whl 0 19 iterStmt) (.seq eraseAll
  (.seq (.blk [.core (.pset 16 0)]) (.whl 16 3 buildOuter))))))))

variable (c key : Fin n → ℝ) (lab : Fin n → ℕ) (K : ℕ)

/-! ### Counting -/

theorem sum_cnt (h : ∀ i, lab i < K) : ∑ a ∈ range K, cnt lab a = n := by
  have : ∀ m, ∑ a ∈ range m, cnt lab a = start lab m := by
    intro m
    induction m with
    | zero => simp [start_zero]
    | succ m ih => rw [sum_range_succ, ih, start_succ]
  rw [this]
  unfold start
  rw [filter_true_of_mem (fun i _ => h i)]
  simp

theorem count_spec (M : Mem n) (hC : Consts K M) (hlab : ∀ i, lab i < K)
    (hl : ∀ i : Fin n, M.im (2 + (i.val : ℤ)) = lab i)
    (h0 : ∀ z : ℤ, 3 * (n : ℤ) + 2 + K ≤ z → M.im z = 0) :
    Tri f countStmt M (10 * n + 2) (fun M' =>
      (∀ a, a < K → M'.im (3 * (n : ℤ) + 2 + K + a) = cnt lab a) ∧
      (∀ z : ℤ, (z < 3 * n + 2 + K ∨ 3 * n + 2 + 2 * K ≤ z) → M'.im z = M.im z) ∧
      M'.m = M.m ∧ M'.w = M.w ∧ M'.q = M.q ∧ M'.r = M.r ∧ (∀ q, q < 12 → M'.p q = M.p q)) := by
  unfold countStmt
  refine tri_bs (T2 := 10 * n + 1) (by simp [straight]) ?_
    (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
  set M1 := execL f [.core (.pset 16 0)] M with hM1
  have a16 : M1.p 16 = 0 := by simp [hM1, execL, exec]
  have a1 : ∀ q, q ≠ 16 → M1.p q = M.p q := fun q hq => by
    simp [hM1, execL, exec, Function.update_apply, hq]
  let cn : ℕ → ℕ → ℕ := fun t a => (univ.filter (fun i : Fin n => i.val < t ∧ lab i = a)).card
  have cn_succ : ∀ (t : ℕ) (ht : t < n) (a : ℕ),
      cn (t + 1) a = cn t a + (if lab ⟨t, ht⟩ = a then 1 else 0) := by
    intro t ht a
    have hsplit : univ.filter (fun i : Fin n => i.val < t + 1 ∧ lab i = a) =
        univ.filter (fun i : Fin n => i.val < t ∧ lab i = a) ∪
          (if lab ⟨t, ht⟩ = a then {⟨t, ht⟩} else ∅) := by
      ext i
      have key : i.val = t → i = ⟨t, ht⟩ := fun h => Fin.ext h
      by_cases h : lab ⟨t, ht⟩ = a
      · simp only [h, if_true, mem_union, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases e : i.val = t
          · exact Or.inr (key e)
          · exact Or.inl ⟨by clear * - h1 e; omega, h2⟩
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
          · exact ⟨Nat.lt_succ_self _, h⟩
      · simp only [h, if_false, union_empty, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_cases e : i.val = t
          · exact absurd (key e ▸ h2) h
          · clear * - h1 e; omega
        · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    show (univ.filter _).card = (univ.filter _).card + _
    rw [hsplit, card_union_of_disjoint]
    · split <;> simp
    · split
      · rw [disjoint_singleton_right, mem_filter]
        intro h; exact lt_irrefl _ h.2.1
      · exact disjoint_empty_right _
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ n ∧ M'.p 16 = t ∧
    (∀ q, q < 12 → M'.p q = M.p q) ∧ M'.m = M.m ∧ M'.w = M.w ∧ M'.q = M.q ∧ M'.r = M.r ∧
    (∀ a, a < K → M'.im (3 * (n : ℤ) + 2 + K + a) = cn t a) ∧
    (∀ z : ℤ, (z < 3 * n + 2 + K ∨ 3 * n + 2 + 2 * K ≤ z) → M'.im z = M.im z))
    (V := fun M' => 10 * (n - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, ep, em, ew, eq, er, ea, ei⟩ hx
    rw [e16, ep 2 (by clear * - ; omega), hC.c2] at hx
    have htn : t = n := by clear * - hx ht; omega
    refine ⟨fun a ha => ?_, ei, em, ew, eq, er, ep⟩
    rw [ea a ha, htn]
    congr 1
    exact congrArg card (filter_congr (fun i _ => by simp [i.isLt]))
  · rintro M' ⟨t, ht, e16, ep, em, ew, eq, er, ea, ei⟩ hx
    rw [e16, ep 2 (by clear * - ; omega), hC.c2] at hx
    have htn : t < n := by clear * - hx; omega
    refine ⟨7, tri_blk' (by simp [straight]) (by simp) ?_⟩
    set M2 := execL f [.padd 22 4 16, .iload 23 22, .padd 24 9 23, .iload 25 24, .padd 25 25 1,
      .istore 24 25, .core (.pinc 16)] M' with hM2
    obtain ⟨a, ha⟩ : ∃ a, a = lab ⟨t, htn⟩ := ⟨_, rfl⟩
    have haK : a < K := ha ▸ hlab _
    have e4 : M'.p 4 = 2 := by rw [ep 4 (by clear * - ; omega), hC.c4]
    have e9 : M'.p 9 = 3 * n + 2 + K := by rw [ep 9 (by clear * - ; omega), hC.c9]
    have e1 : M'.p 1 = 1 := by rw [ep 1 (by clear * - ; omega), hC.c1]
    have hv : M'.im (2 + (t : ℤ)) = (a : ℤ) := by
      rw [ei _ (Or.inl (by clear * - htn; omega)), ha]; exact hl ⟨t, htn⟩
    have hc' : M'.im (3 * (n : ℤ) + 2 + K + a) = cn t a := ea a haK
    have g16 : M2.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM2, execL, exec, Function.update_apply, e16]
    have gim : M2.im = Function.update M'.im (3 * (n : ℤ) + 2 + K + a) ((cn t a : ℤ) + 1) := by
      simp [hM2, execL, exec, Function.update_apply, e4, e9, e1, e16, hv, hc']
    have gp : ∀ q, q < 12 → M2.p q = M.p q := fun q hq => by
      rw [← ep q hq]
      simp [hM2, execL, exec, Function.update_apply, show q ≠ 16 by clear * - hq; omega,
        show q ≠ 22 by clear * - hq; omega, show q ≠ 23 by clear * - hq; omega,
        show q ≠ 24 by clear * - hq; omega, show q ≠ 25 by clear * - hq; omega]
    refine ⟨⟨t + 1, htn, g16, gp, em, ew, eq, er, ?_, ?_⟩, ?_⟩
    · intro b hb
      rw [gim, Function.update_apply, cn_succ t htn b, ← ha]
      by_cases h : a = b
      · rw [if_pos (by rw [h]), if_pos h, h]; push_cast; rfl
      · rw [if_neg (by clear * - h; omega), if_neg h, Nat.add_zero]; exact ea b hb
    · intro z hz
      rw [gim, Function.update_of_ne (by clear * - hz haK; omega), ei z hz]
    · simp only [g16, e16, Int.toNat_natCast]; clear * - htn; omega
  · refine ⟨0, Nat.zero_le _, by simpa using a16, fun q hq => a1 q (by clear * - hq; omega),
      rfl, rfl, rfl, rfl, fun a ha => ?_, fun _ _ => rfl⟩
    have : cn 0 a = 0 := by simp [cn]
    rw [this]
    exact h0 _ (by clear * - ; omega)
  · simp only [a16, Int.toNat_zero]; clear * - ; omega

theorem start_spec (M : Mem n) (hC : Consts K M)
    (hc : ∀ a, a < K → M.im (3 * (n : ℤ) + 2 + K + a) = cnt lab a) :
    Tri f startStmt M (10 * K + 3) (fun M' =>
      (∀ a, a < K → M'.im (3 * (n : ℤ) + 2 + a) = start lab a) ∧
      (∀ z : ℤ, (z < 3 * n + 2 ∨ 3 * n + 2 + K ≤ z) → M'.im z = M.im z) ∧
      M'.m = M.m ∧ M'.w = M.w ∧ M'.q = M.q ∧ M'.r = M.r ∧ (∀ q, q < 12 → M'.p q = M.p q)) := by
  unfold startStmt
  refine tri_bs (T2 := 10 * K + 1) (by simp [straight]) ?_
    (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
  set M1 := execL f [.core (.pset 16 0), .core (.pset 20 0)] M with hM1
  have a16 : M1.p 16 = 0 := by simp [hM1, execL, exec]
  have a20 : M1.p 20 = 0 := by simp [hM1, execL, exec]
  have a1 : ∀ q, q ≠ 16 → q ≠ 20 → M1.p q = M.p q := fun q hq hq' => by
    simp [hM1, execL, exec, Function.update_apply, hq, hq']
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ K ∧ M'.p 16 = t ∧ M'.p 20 = start lab t ∧
    (∀ q, q < 12 → M'.p q = M.p q) ∧ M'.m = M.m ∧ M'.w = M.w ∧ M'.q = M.q ∧ M'.r = M.r ∧
    (∀ a, a < t → M'.im (3 * (n : ℤ) + 2 + a) = start lab a) ∧
    (∀ z : ℤ, (z < 3 * n + 2 ∨ 3 * n + 2 + K ≤ z) → M'.im z = M.im z))
    (V := fun M' => 10 * (K - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, e20, ep, em, ew, eq, er, ea, ei⟩ hx
    rw [e16, ep 3 (by clear * - ; omega), hC.c3] at hx
    exact ⟨fun a ha => ea a (by clear * - ha hx ht; omega), ei, em, ew, eq, er, ep⟩
  · rintro M' ⟨t, ht, e16, e20, ep, em, ew, eq, er, ea, ei⟩ hx
    rw [e16, ep 3 (by clear * - ; omega), hC.c3] at hx
    have htn : t < K := by clear * - hx; omega
    refine ⟨6, tri_blk' (by simp [straight]) (by simp) ?_⟩
    set M2 := execL f [.padd 22 7 16, .istore 22 20, .padd 23 9 16, .iload 24 23, .padd 20 20 24,
      .core (.pinc 16)] M' with hM2
    have e7 : M'.p 7 = 3 * n + 2 := by rw [ep 7 (by clear * - ; omega), hC.c7]
    have e9 : M'.p 9 = 3 * n + 2 + K := by rw [ep 9 (by clear * - ; omega), hC.c9]
    have hv : M'.im (3 * (n : ℤ) + 2 + K + t) = cnt lab t := by
      rw [ei _ (Or.inr (by clear * - ; omega))]; exact hc t htn
    have hne : (3 * (n : ℤ) + 2 + K + t) ≠ 3 * n + 2 + t := by clear * - htn; omega
    have g16 : M2.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM2, execL, exec, Function.update_apply, e16]
    have g20 : M2.p 20 = start lab (t + 1) := by
      rw [start_succ]
      simp [hM2, execL, exec, Function.update_apply, e7, e9, e16, e20, hv, hne]
    have gim : M2.im = Function.update M'.im (3 * (n : ℤ) + 2 + t) (start lab t : ℤ) := by
      simp [hM2, execL, exec, Function.update_apply, e7, e16, e20]
    have gp : ∀ q, q < 12 → M2.p q = M.p q := fun q hq => by
      rw [← ep q hq]
      simp [hM2, execL, exec, Function.update_apply, show q ≠ 16 by clear * - hq; omega,
        show q ≠ 20 by clear * - hq; omega, show q ≠ 22 by clear * - hq; omega,
        show q ≠ 23 by clear * - hq; omega, show q ≠ 24 by clear * - hq; omega]
    refine ⟨⟨t + 1, htn, g16, g20, gp, em, ew, eq, er, ?_, ?_⟩, ?_⟩
    · intro a ha
      rw [gim, Function.update_apply]
      split
      · next h =>
        have : a = t := by clear * - h; omega
        rw [this]
      · next h => exact ea a (by clear * - h ha; omega)
    · intro z hz
      rw [gim, Function.update_of_ne (by clear * - hz htn; omega), ei z hz]
    · simp only [g16, e16, Int.toNat_natCast]; clear * - htn; omega
  · exact ⟨0, Nat.zero_le _, by simpa using a16, by simpa [start_zero] using a20,
      fun q hq => a1 q (by clear * - hq; omega) (by clear * - hq; omega),
      rfl, rfl, rfl, rfl, fun a ha => absurd ha (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · simp only [a16, Int.toNat_zero]; clear * - ; omega

/-! ### The data during the enumeration -/

structure EData (M : Mem n) : Prop where
  consts : Consts K M
  cost : ∀ i : Fin n, M.m (i.val : ℤ) = c i
  arr : Arr M.im ((n : ℤ) + 2) (sorted key lab)
  cntA : ∀ a, a < K → M.im (3 * (n : ℤ) + 2 + K + a) = cnt lab a
  stA : ∀ a, a < K → M.im (3 * (n : ℤ) + 2 + a) = start lab a
  r1 : M.r 1 = 0

theorem EData.congr {M M' : Mem n} (h : EData c key lab K M)
    (hp : ∀ q, q < 12 → M'.p q = M.p q) (hm : M'.m = M.m)
    (hi : ∀ z : ℤ, z < 3 * n + 2 + 2 * K → M'.im z = M.im z)
    (hr : M'.r 1 = M.r 1) : EData c key lab K M' := by
  refine ⟨h.consts.congr hp, by rw [hm]; exact h.cost, fun t ht => ?_, fun a ha => ?_,
    fun a ha => ?_, hr.trans h.r1⟩
  · rw [hi _ (by rw [sorted_length] at ht; clear * - ht; omega)]; exact h.arr t ht
  · rw [hi _ (by clear * - ha; omega)]; exact h.cntA a ha
  · rw [hi _ (by clear * - ha; omega)]; exact h.stA a ha

/-- The digits of `x` are stored from address `base` on. -/
def Dig (im : ℤ → ℤ) (base : ℤ) (x : ℕ → ℕ) : Prop := ∀ a, a < K → im (base + a) = x a

theorem locate_spec (M : Mem n) (h : EData c key lab K M) (ra rj a j : ℕ)
    (hra : ra = 16 ∨ ra = 18) (hrj : rj = 23 ∨ rj = 31)
    (ha : M.p ra = a) (hj : M.p rj = j) (haK : a < K) (hjc : j < cnt lab a) :
    ∃ e : Fin n, lab e = a ∧ rank key lab e = j ∧
      (execL f (locate ra rj) M).p 29 = (e.val : ℤ) ∧
      (∀ q, q ≠ 26 → q ≠ 27 → q ≠ 28 → q ≠ 29 → (execL f (locate ra rj) M).p q = M.p q) ∧
      (execL f (locate ra rj) M).r = M.r ∧ (execL f (locate ra rj) M).m = M.m ∧
      (execL f (locate ra rj) M).im = M.im ∧ (execL f (locate ra rj) M).w = M.w ∧
      (execL f (locate ra rj) M).q = M.q := by
  obtain ⟨hlt, hl, hr⟩ := sorted_block key lab a j hjc
  refine ⟨_, hl, hr, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · have v1 : M.im (3 * (n : ℤ) + 2 + a) = start lab a := h.stA a haK
    have v2 : M.im ((n : ℤ) + 2 + ((start lab a : ℤ) + j)) =
        (((sorted key lab)[start lab a + j]).val : ℤ) := by
      have := h.arr _ hlt
      push_cast at this ⊢
      exact this
    have e7 := h.consts.c7
    have e5 := h.consts.c5
    rcases hra with rfl | rfl <;> rcases hrj with rfl | rfl <;>
      simp [locate, execL, exec, Function.update_apply, e7, e5, ha, hj, v1, v2]
  · intro q h1 h2 h3 h4
    simp [locate, execL, exec, Function.update_apply, h1, h2, h3, h4]

theorem execL_append (l l' : List OracleInstr) (M : Mem n) :
    execL f (l ++ l') M = execL f l' (execL f l M) := List.foldl_append

/-- Cost of the committee. -/
noncomputable def costOf (S : Finset (Fin n)) : ℝ := ∑ i ∈ S, c i

/-! ### Incrementing the profile -/

def Phi (x : ℕ → ℕ) : ℕ := ∑ a ∈ range K, x a

theorem Phi_update (x y : ℕ → ℕ) (a d : ℕ) (ha : a < K) (hy : y a + d = x a)
    (ho : ∀ b, b ≠ a → y b = x b) : Phi K y + d = Phi K x := by
  unfold Phi
  have h1 := add_sum_erase (range K) y (mem_range.mpr ha)
  have h2 := add_sum_erase (range K) x (mem_range.mpr ha)
  have e : ∑ b ∈ (range K).erase a, y b = ∑ b ∈ (range K).erase a, x b :=
    sum_congr rfl (fun b hb => ho b (ne_of_mem_erase hb))
  rw [← h1, ← h2, e, ← hy]
  ring

/-- What incrementing leaves unchanged. -/
structure Keep (M M' : Mem n) : Prop where
  hp : ∀ q, q < 12 → M'.p q = M.p q
  hm : M'.m = M.m
  hq : M'.q = M.q
  hr1 : M'.r 1 = M.r 1
  hr14 : M'.r 14 = M.r 14
  him : ∀ z : ℤ, (z < 3 * n + 2 + 2 * K ∨ 3 * n + 2 + 3 * K ≤ z) → M'.im z = M.im z
  hp19 : M'.p 19 = M.p 19

theorem Keep.refl (M : Mem n) : Keep K M M :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩

theorem Keep.trans {A B C : Mem n} (h : Keep K A B) (h' : Keep K B C) : Keep K A C :=
  ⟨fun q hq => (h'.hp q hq).trans (h.hp q hq), h'.hm.trans h.hm, h'.hq.trans h.hq,
    h'.hr1.trans h.hr1, h'.hr14.trans h.hr14, fun z hz => (h'.him z hz).trans (h.him z hz),
    h'.hp19.trans h.hp19⟩

theorem EData.keep {M M' : Mem n} (h : EData c key lab K M) (k : Keep K M M') :
    EData c key lab K M' :=
  h.congr c key lab K k.hp k.hm (fun z hz => k.him z (Or.inl hz)) k.hr1

/-- Committee, running cost and stored digits all describe the profile `x`. -/
structure Cur (x : ℕ → ℕ) (M : Mem n) : Prop where
  hw : M.w = prefSet key lab x
  h9 : M.r 9 = costOf c (prefSet key lab x)
  dig : Dig K M.im (3 * (n : ℤ) + 2 + 2 * K) x

theorem drop_spec (M : Mem n) (hd : EData c key lab K M) (x : ℕ → ℕ) (a : ℕ) (haK : a < K)
    (hx : x a ≤ cnt lab a) (h18 : M.p 18 = a) (h23 : M.p 23 = x a)
    (hw : M.w = prefSet key lab x) (h9 : M.r 9 = costOf c (prefSet key lab x)) :
    Tri f (.whl 0 23 dropBody) M (12 * x a + 1) (fun M' =>
      M'.p 23 = 0 ∧ M'.w = prefSet key lab (Function.update x a 0) ∧
      M'.r 9 = costOf c (prefSet key lab (Function.update x a 0)) ∧ Keep K M M' ∧
      M'.im = M.im ∧ M'.p 18 = M.p 18 ∧ M'.p 22 = M.p 22 ∧ M'.p 17 = M.p 17) := by
  refine tri_mono (tri_whl (I := fun M' => ∃ j : ℕ, j ≤ x a ∧ M'.p 23 = j ∧
    M'.w = prefSet key lab (Function.update x a j) ∧
    M'.r 9 = costOf c (prefSet key lab (Function.update x a j)) ∧ Keep K M M' ∧
    M'.im = M.im ∧ M'.p 18 = M.p 18 ∧ M'.p 22 = M.p 22 ∧ M'.p 17 = M.p 17)
    (V := fun M' => 12 * (M'.p 23).toNat) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨j, hj, e23, ew, e9, ek, ei, e18, e22, e17⟩ hx'
    have hd' := hd.keep c key lab K ek
    rw [hd'.consts.c0, e23] at hx'
    have : j = 0 := by clear * - hx'; omega
    subst this
    exact ⟨by simpa using e23, ew, e9, ek, ei, e18, e22, e17⟩
  · rintro M' ⟨j, hj, e23, ew, e9, ek, ei, e18, e22, e17⟩ hx'
    have hd' := hd.keep c key lab K ek
    rw [hd'.consts.c0, e23] at hx'
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by clear * - hx'; omega⟩
    refine ⟨9, ?_⟩
    unfold dropBody
    refine tri_blk' (by simp [straight, locate]) (by simp [locate]) ?_
    rw [execL_append, execL_append]
    set M1 := execL f [.psub 23 23 1] M' with hM1
    have a23 : M1.p 23 = (i : ℤ) := by
      simp [hM1, execL, exec, e23, hd'.consts.c1]
    have a1 : ∀ q, q ≠ 23 → M1.p q = M'.p q := fun q hq => by
      simp [hM1, execL, exec, Function.update_apply, hq]
    have hd1 : EData c key lab K M1 :=
      hd'.congr c key lab K (fun q hq => a1 q (by clear * - hq; omega)) rfl (fun _ _ => rfl) rfl
    have hic : i < cnt lab a := by clear * - hj hx; omega
    obtain ⟨e, hl, hr, b29, bp, br, bm, bim, bw, bq⟩ := locate_spec (f := f) c key lab K M1 hd1
      18 23 a i (Or.inr rfl) (Or.inl rfl) (by rw [a1 18 (by clear * - ; omega), e18, h18]) a23
      haK hic
    set M2 := execL f (locate 18 23) M1 with hM2
    set M3 := execL f [.eraseAgent 29, .core (.load 10 29), .core (.sub 9 9 10)] M2 with hM3
    obtain ⟨hins, hnot⟩ := prefSet_step key lab (Function.update x a i)
      (Function.update x a (i + 1)) a e hl (by rw [hr, Function.update_self])
      (by simp) (fun b hb => by simp [Function.update_of_ne hb])
    have mc : M2.m (e.val : ℤ) = c e := by rw [bm]; exact hd1.cost e
    have w3 : M3.w = prefSet key lab (Function.update x a i) := by
      have : M3.w = M2.w.erase e := by simp [hM3, execL, exec, b29, agentAt_val]
      rw [this, bw]
      show M'.w.erase e = _
      rw [ew, hins, erase_insert hnot]
    have r9 : M3.r 9 = costOf c (prefSet key lab (Function.update x a i)) := by
      have : M3.r 9 = M2.r 9 - M2.m (e.val : ℤ) := by
        simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply]
      rw [this, mc, br]
      show M'.r 9 - c e = _
      rw [e9, hins]
      unfold costOf
      rw [sum_insert hnot]; ring
    have p3 : M3.p = M2.p := by simp [hM3, execL, exec, b29, agentAt_val]
    have i3 : M3.im = M'.im := by
      have : M3.im = M2.im := by simp [hM3, execL, exec, b29, agentAt_val]
      rw [this, bim]; rfl
    have pk : ∀ q, q ≠ 23 → q ≠ 26 → q ≠ 27 → q ≠ 28 → q ≠ 29 → M3.p q = M'.p q := by
      intro q h1 h2 h3 h4 h5
      rw [p3, bp q h2 h3 h4 h5, a1 q h1]
    have k3 : Keep K M' M3 := by
      refine ⟨fun q hq => pk q (by clear * - hq; omega) (by clear * - hq; omega)
        (by clear * - hq; omega) (by clear * - hq; omega) (by clear * - hq; omega), ?_, ?_, ?_, ?_,
        fun z _ => by rw [i3], pk 19 (by clear * - ; omega) (by clear * - ; omega)
          (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)⟩
      · have : M3.m = M2.m := by simp [hM3, execL, exec, b29, agentAt_val]
        rw [this, bm]; rfl
      · have : M3.q = M2.q := by simp [hM3, execL, exec, b29, agentAt_val]
        rw [this, bq]; rfl
      · have : M3.r 1 = M2.r 1 := by
          simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply]
        rw [this, br]; rfl
      · have : M3.r 14 = M2.r 14 := by
          simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply]
        rw [this, br]; rfl
    have f23 : M3.p 23 = (i : ℤ) := by
      rw [p3, bp 23 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega), a23]
    refine ⟨⟨i, by clear * - hj; omega, f23, w3, r9, ek.trans K k3, i3.trans ei, ?_, ?_, ?_⟩, ?_⟩
    · rw [pk 18 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega) (by clear * - ; omega), e18]
    · rw [pk 22 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega) (by clear * - ; omega), e22]
    · rw [pk 17 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega) (by clear * - ; omega), e17]
    · simp only [f23, e23, Int.toNat_natCast]; clear * - ; omega
  · refine ⟨x a, le_rfl, h23, ?_, ?_, Keep.refl K M, rfl, rfl, rfl, rfl⟩
    · rw [Function.update_eq_self]; exact hw
    · rw [Function.update_eq_self]; exact h9
  · simp only [h23, Int.toNat_natCast]; exact le_rfl

theorem resetBelow_succ (a : ℕ) (x : ℕ → ℕ) :
    resetBelow (a + 1) x = Function.update (resetBelow a x) a 0 := by
  funext b
  by_cases h : b = a
  · subst h; simp [resetBelow]
  · rw [Function.update_of_ne h]
    simp only [resetBelow]
    by_cases h' : b < a
    · rw [if_pos h', if_pos (Nat.lt_succ_of_lt h')]
    · rw [if_neg h', if_neg (by clear * - h h'; omega)]

theorem resetBelow_self (a : ℕ) (x : ℕ → ℕ) : resetBelow a x a = x a := by
  simp [resetBelow]

theorem Phi_reset_succ (a : ℕ) (x : ℕ → ℕ) (ha : a < K) :
    Phi K (resetBelow (a + 1) x) + x a = Phi K (resetBelow a x) := by
  refine Phi_update K _ _ a _ ha ?_ (fun b hb => ?_)
  · rw [resetBelow_succ, Function.update_self, resetBelow_self, Nat.zero_add]
  · rw [resetBelow_succ, Function.update_of_ne hb]

theorem Phi_reset_anti (a b : ℕ) (x : ℕ → ℕ) (h : a ≤ b) :
    Phi K (resetBelow b x) ≤ Phi K (resetBelow a x) := by
  refine sum_le_sum (fun c _ => ?_)
  simp only [resetBelow]
  by_cases h1 : c < b
  · rw [if_pos h1]; exact Nat.zero_le _
  · rw [if_neg h1, if_neg (by clear * - h h1; omega)]

theorem Phi_bump (a : ℕ) (x : ℕ → ℕ) (ha : a < K) :
    Phi K (bump a x) = Phi K (resetBelow a x) + 1 := by
  have h1 : resetBelow a x a + 1 = bump a x a := by rw [resetBelow_self]; simp [bump]
  have h2 : ∀ b, b ≠ a → resetBelow a x b = bump a x b := fun b hb => by simp [bump, hb]
  have := Phi_update K (bump a x) (resetBelow a x) a 1 ha h1 h2
  exact this.symm

theorem bump_eq_update (a : ℕ) (x : ℕ → ℕ) :
    bump a x = Function.update (resetBelow a x) a (x a + 1) := by
  funext b
  by_cases h : b = a
  · subst h; simp [bump]
  · rw [Function.update_of_ne h]; simp [bump, h]

/-- The digits read back from memory. -/
def dg (M : Mem n) : ℕ → ℕ :=
  fun a => if a < K then (M.im (3 * (n : ℤ) + 2 + 2 * K + a)).toNat else 0

theorem Phi_dg (M : Mem n) (x : ℕ → ℕ) (h : Dig K M.im (3 * (n : ℤ) + 2 + 2 * K) x) :
    Phi K (dg K M) = Phi K x := by
  refine sum_congr rfl (fun a ha => ?_)
  have ha' := mem_range.mp ha
  rw [dg, if_pos ha', h a ha', Int.toNat_natCast]

theorem Rk_dg (ν : ℕ → ℕ) (M : Mem n) (x : ℕ → ℕ) (h : Dig K M.im (3 * (n : ℤ) + 2 + 2 * K) x) :
    Rk ν K (dg K M) = Rk ν K x := by
  refine sum_congr rfl (fun a ha => ?_)
  have ha' := mem_range.mp ha
  rw [dg, if_pos ha', h a ha', Int.toNat_natCast]

/-- State of the digit loop. -/
def DInv (M0 : Mem n) (x : ℕ → ℕ) (M : Mem n) : Prop :=
  Keep K M0 M ∧
  ((M.p 17 = 0 ∧ ∃ a ≤ K, M.p 18 = (a : ℕ) ∧ (∀ b < a, x b = cnt lab b) ∧
      Cur c key lab K (resetBelow a x) M) ∨
   (∃ a0 < K, x a0 < cnt lab a0 ∧ (∀ b < a0, x b = cnt lab b) ∧ M.p 17 = 1 ∧ M.p 18 = (K : ℕ) ∧
      Cur c key lab K (bump a0 x) M))

theorem digit_body (M0 : Mem n) (hd0 : EData c key lab K M0) (x : ℕ → ℕ)
    (hx : ∀ a, a < K → x a ≤ cnt lab a) (M : Mem n) (hk : Keep K M0 M) (a : ℕ) (haK : a < K)
    (h17 : M.p 17 = 0) (h18 : M.p 18 = a) (hfull : ∀ b < a, x b = cnt lab b)
    (hcur : Cur c key lab K (resetBelow a x) M) :
    (cnt lab a ≤ x a ∧ Tri f digitBody M (12 * x a + 11) (fun M' => Keep K M0 M' ∧
        M'.p 17 = 0 ∧ M'.p 18 = ((a + 1 : ℕ) : ℤ) ∧
        Cur c key lab K (resetBelow (a + 1) x) M')) ∨
    (x a < cnt lab a ∧ Tri f digitBody M 18 (fun M' => Keep K M0 M' ∧
        M'.p 17 = 1 ∧ M'.p 18 = (K : ℕ) ∧ Cur c key lab K (bump a x) M')) := by
  have hd := hd0.keep c key lab K hk
  set y := resetBelow a x with hy
  have hya : y a = x a := resetBelow_self a x
  have e10 := hd.consts.c10
  have e9 := hd.consts.c9
  have hv : M.im (3 * (n : ℤ) + 2 + 2 * K + a) = x a := by rw [hcur.dig a haK, hya]
  have hc : M.im (3 * (n : ℤ) + 2 + K + a) = cnt lab a := hd.cntA a haK
  set M1 := execL f [.padd 22 10 18, .iload 23 22, .padd 24 9 18, .iload 25 24] M with hM1
  have a22 : M1.p 22 = 3 * (n : ℤ) + 2 + 2 * K + a := by
    simp [hM1, execL, exec, Function.update_apply, e10, h18]
  have a23 : M1.p 23 = x a := by
    simp [hM1, execL, exec, Function.update_apply, e10, h18, hv]
  have a25 : M1.p 25 = cnt lab a := by
    simp [hM1, execL, exec, Function.update_apply, e9, h18, hc]
  have a1 : ∀ q, q ≠ 22 → q ≠ 23 → q ≠ 24 → q ≠ 25 → M1.p q = M.p q := fun q h1 h2 h3 h4 => by
    simp [hM1, execL, exec, Function.update_apply, h1, h2, h3, h4]
  have k1 : Keep K M M1 := ⟨fun q hq => a1 q (by clear * - hq; omega) (by clear * - hq; omega)
      (by clear * - hq; omega) (by clear * - hq; omega), rfl, rfl, rfl, rfl, fun _ _ => rfl,
    a1 19 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
      (by clear * - ; omega)⟩
  have hd1 := hd.keep c key lab K k1
  have a18 : M1.p 18 = a := by
    rw [a1 18 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
      (by clear * - ; omega), h18]
  have a17 : M1.p 17 = 0 := by
    rw [a1 17 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
      (by clear * - ; omega), h17]
  have hw1 : M1.w = prefSet key lab y := hcur.hw
  have h91 : M1.r 9 = costOf c (prefSet key lab y) := hcur.h9
  by_cases hf : cnt lab a ≤ x a
  · refine Or.inl ⟨hf, ?_⟩
    unfold digitBody
    refine tri_bs (T2 := 12 * x a + 5) (by simp [straight]) ?_
      (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
    rw [← hM1]
    refine tri_mono (tri_ifp (T := 12 * x a + 3) ?_ ?_) (le_refl _) (fun _ h => h)
    swap
    · intro h
      rw [a25, a23] at h
      exact absurd (Int.ofNat_le.mpr hf) h
    intro _
    refine tri_seq' (T1 := 12 * x a + 1) (T2 := 2)
      (hya ▸ drop_spec c key lab K M1 hd1 y a haK (hya.symm ▸ hx a haK) a18 (hya.symm ▸ a23)
        hw1 h91) ?_ (by clear * - ; omega)
    rintro M2 ⟨b23, bw, b9, bk, bim, b18, b22, b17⟩
    refine tri_blk' (by simp [straight]) (by simp) ?_
    set M3 := execL f [.istore 22 23, .core (.pinc 18)] M2 with hM3
    have g22 : M2.p 22 = 3 * (n : ℤ) + 2 + 2 * K + a := b22.trans a22
    have gim : M3.im = Function.update M2.im (3 * (n : ℤ) + 2 + 2 * K + a) 0 := by
      simp [hM3, execL, exec, g22, b23]
    have g18 : M3.p 18 = ((a + 1 : ℕ) : ℤ) := by
      simp [hM3, execL, exec, b18, a18]
    have gp : ∀ q, q ≠ 18 → M3.p q = M2.p q := fun q hq => by
      simp [hM3, execL, exec, Function.update_apply, hq]
    have k3 : Keep K M2 M3 := by
      refine ⟨fun q hq => gp q (by clear * - hq; omega), rfl, rfl, rfl, rfl, fun z hz => ?_,
        gp 19 (by clear * - ; omega)⟩
      rw [gim, Function.update_of_ne (by clear * - hz haK; omega)]
    refine ⟨((hk.trans K k1).trans K bk).trans K k3, ?_, g18, ?_, ?_, ?_⟩
    · rw [gp 17 (by clear * - ; omega), b17, a17]
    · show M2.w = _
      rw [resetBelow_succ, ← hy]; exact bw
    · show M2.r 9 = _
      rw [resetBelow_succ, ← hy]; exact b9
    · intro b hb
      rw [gim, resetBelow_succ, ← hy, Function.update_apply, Function.update_apply]
      by_cases h : b = a
      · rw [if_pos (by rw [h]), if_pos h]; rfl
      · rw [if_neg (by clear * - h; omega), if_neg h, bim]
        exact hcur.dig b hb
  · have hlt : x a < cnt lab a := Nat.lt_of_not_le hf
    refine Or.inr ⟨hlt, ?_⟩
    unfold digitBody
    refine tri_bs (T2 := 14) (by simp [straight]) ?_
      (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
    rw [← hM1]
    refine tri_mono (tri_ifp (T := 12) ?_ ?_) (le_refl _) (fun _ h => h)
    · intro h
      rw [a25, a23] at h
      exact absurd (Int.ofNat_le.mp h) hf
    intro _
    refine tri_blk' (by simp [straight, locate]) (by simp [locate]) ?_
    rw [execL_append]
    obtain ⟨e, hl, hr, b29, bp, br, bm, bim, bw, bq⟩ := locate_spec (f := f) c key lab K M1 hd1
      18 23 a (x a) (Or.inr rfl) (Or.inl rfl) a18 a23 haK hlt
    set M2 := execL f (locate 18 23) M1 with hM2
    set M3 := execL f [.insertAgent 29, .core (.load 10 29), .core (.add 9 9 10),
      .padd 23 23 1, .istore 22 23, .core (.pset 17 1), .core (.pcopy 18 3)] M2 with hM3
    obtain ⟨hins, hnot⟩ := prefSet_step key lab y (bump a x) a e hl (by rw [hr, hya])
      (by rw [hya]; simp [bump]) (fun b hb => by simp [bump, hb, hy])
    have mc : M2.m (e.val : ℤ) = c e := by rw [bm]; exact hd1.cost e
    have m22 : M2.p 22 = 3 * (n : ℤ) + 2 + 2 * K + a := by
      rw [bp 22 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega), a22]
    have m23 : M2.p 23 = x a := by
      rw [bp 23 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega), a23]
    have m1 : M2.p 1 = 1 := by
      rw [bp 1 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega), hd1.consts.c1]
    have m3 : M2.p 3 = K := by
      rw [bp 3 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega), hd1.consts.c3]
    have w3 : M3.w = prefSet key lab (bump a x) := by
      have : M3.w = insert e M2.w := by
        simp [hM3, execL, exec, b29, agentAt_val]
      rw [this, bw, hw1, hins]
    have r9 : M3.r 9 = costOf c (prefSet key lab (bump a x)) := by
      have : M3.r 9 = M2.r 9 + M2.m (e.val : ℤ) := by
        simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply]
      rw [this, mc, br, h91, hins]
      unfold costOf
      rw [sum_insert hnot]; ring
    have gim : M3.im = Function.update M2.im (3 * (n : ℤ) + 2 + 2 * K + a) ((x a : ℤ) + 1) := by
      simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply, m22, m23, m1]
    have g17 : M3.p 17 = 1 := by
      simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply]
    have g18 : M3.p 18 = (K : ℕ) := by
      simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply, m3]
    have gp : ∀ q, q ≠ 17 → q ≠ 18 → q ≠ 23 → M3.p q = M2.p q := fun q h1 h2 h3 => by
      simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply, h1, h2, h3]
    have k3 : Keep K M1 M3 := by
      refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, fun z hz => ?_, ?_⟩
      · rw [gp q (by clear * - hq; omega) (by clear * - hq; omega) (by clear * - hq; omega),
          bp q (by clear * - hq; omega) (by clear * - hq; omega) (by clear * - hq; omega)
            (by clear * - hq; omega)]
      · have : M3.m = M2.m := by simp [hM3, execL, exec, b29, agentAt_val]
        rw [this, bm]
      · have : M3.q = M2.q := by simp [hM3, execL, exec, b29, agentAt_val]
        rw [this, bq]
      · have : M3.r 1 = M2.r 1 := by
          simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply]
        rw [this, br]
      · have : M3.r 14 = M2.r 14 := by
          simp [hM3, execL, exec, b29, agentAt_val, Function.update_apply]
        rw [this, br]
      · rw [gim, Function.update_of_ne (by clear * - hz haK; omega), bim]
      · rw [gp 19 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega),
          bp 19 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
            (by clear * - ; omega)]
    refine ⟨(hk.trans K k1).trans K k3, g17, g18, w3, r9, fun b hb => ?_⟩
    rw [gim, bump_eq_update, Function.update_apply, Function.update_apply, bim]
    by_cases h : b = a
    · rw [if_pos (by rw [h]), if_pos h]; push_cast; rfl
    · rw [if_neg (by clear * - h; omega), if_neg h, ← hy]
      exact hcur.dig b hb

/-- The digit loop, with `W` the potential left over at the end. -/
theorem digit_loop (M0 : Mem n) (hd0 : EData c key lab K M0) (x : ℕ → ℕ)
    (hx : ∀ a, a < K → x a ≤ cnt lab a) (M : Mem n) (h17 : M.p 17 = 0) (h18 : M.p 18 = 0)
    (hk : Keep K M0 M) (hcur : Cur c key lab K x M) (W : ℕ)
    (hW : ∀ a0, a0 < K → x a0 < cnt lab a0 → (∀ b < a0, x b = cnt lab b) →
      W = 12 * Phi K (bump a0 x))
    (hW0 : (∀ a, a < K → x a = cnt lab a) → W = 0) :
    Tri f (.whl 18 3 digitBody) M (40 * K + 12 * Phi K x + 1 - W) (fun M' => Keep K M0 M' ∧
      ((M'.p 17 = 0 ∧ ∀ a, a < K → x a = cnt lab a) ∨
       (∃ a0 < K, x a0 < cnt lab a0 ∧ (∀ b < a0, x b = cnt lab b) ∧ M'.p 17 = 1 ∧
          Cur c key lab K (bump a0 x) M'))) := by
  have r0 : resetBelow 0 x = x := by funext b; simp [resetBelow]
  have hWle : ∀ a ≤ K, (∀ b < a, x b = cnt lab b) →
      W ≤ 40 * (K - a) + 12 * Phi K (resetBelow a x) := by
    intro a ha hfull
    by_cases hall : ∀ b, b < K → x b = cnt lab b
    · rw [hW0 hall]; exact Nat.zero_le _
    · have hex : ∃ b, b < K ∧ x b ≠ cnt lab b := by
        by_contra hc
        exact hall (fun b hb => by_contra (fun h => hc ⟨b, hb, h⟩))
      set a0 := Nat.find hex with ha0
      obtain ⟨h1, h2⟩ := Nat.find_spec hex
      have h3 : ∀ b < a0, x b = cnt lab b := fun b hb => by
        by_contra h
        exact Nat.find_min hex hb ⟨lt_trans hb h1, h⟩
      have h4 : a ≤ a0 := by
        by_contra hc
        exact h2 (hfull _ (Nat.lt_of_not_le hc))
      rw [hW a0 h1 (lt_of_le_of_ne (hx a0 h1) h2) h3, Phi_bump K a0 x h1]
      have := Phi_reset_anti K a a0 x h4
      clear * - this h4 h1
      omega
  have hV : ∀ M' : Mem n, ∀ a : ℕ, ∀ y : ℕ → ℕ, M'.p 18 = (a : ℕ) → Cur c key lab K y M' →
      40 * (K - (M'.p 18).toNat) + 12 * Phi K (dg K M') = 40 * (K - a) + 12 * Phi K y := by
    intro M' a y e h
    rw [e, Int.toNat_natCast, Phi_dg K M' y h.dig]
  refine tri_mono (tri_whl (I := fun M' => DInv c key lab K M0 x M' ∧
      W ≤ 40 * (K - (M'.p 18).toNat) + 12 * Phi K (dg K M'))
    (V := fun M' => 40 * (K - (M'.p 18).toNat) + 12 * Phi K (dg K M') - W) ?_ ?_ ?_) ?_
    (fun _ h => h)
  · rintro M' ⟨⟨hk', h⟩, _⟩ hexit
    have hd := hd0.keep c key lab K hk'
    rw [hd.consts.c3] at hexit
    refine ⟨hk', ?_⟩
    rcases h with ⟨e17, a, ha, e18, hfull, _⟩ | ⟨a0, h1, h2, h3, e17, _, hcur'⟩
    · rw [e18] at hexit
      have : a = K := by clear * - hexit ha; omega
      exact Or.inl ⟨e17, this ▸ hfull⟩
    · exact Or.inr ⟨a0, h1, h2, h3, e17, hcur'⟩
  · rintro M' ⟨⟨hk', h⟩, hle⟩ hcont
    have hd := hd0.keep c key lab K hk'
    rw [hd.consts.c3] at hcont
    rcases h with ⟨e17, a, ha, e18, hfull, hcur'⟩ | ⟨a0, h1, h2, h3, e17, e18, hcur'⟩
    swap
    · rw [e18] at hcont
      exact absurd hcont (lt_irrefl _)
    rw [e18] at hcont
    have haK : a < K := by exact_mod_cast hcont
    have hV0 := hV M' a _ e18 hcur'
    rcases digit_body (f := f) c key lab K M0 hd0 x hx M' hk' a haK e17 e18 hfull hcur' with
      ⟨hf, ht⟩ | ⟨hf, ht⟩
    · have heq : x a = cnt lab a := le_antisymm (hx a haK) hf
      have hfull' : ∀ b < a + 1, x b = cnt lab b := fun b hb => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | h
        · exact hfull b h
        · rw [h]; exact heq
      refine ⟨12 * x a + 11, tri_mono ht le_rfl ?_⟩
      rintro M2 ⟨k2, f17, f18, fcur⟩
      have hV2 := hV M2 (a + 1) _ f18 fcur
      have hP := Phi_reset_succ K a x haK
      have hW2 := hWle (a + 1) haK hfull'
      refine ⟨⟨⟨k2, Or.inl ⟨f17, a + 1, haK, f18, hfull', fcur⟩⟩, by rw [hV2]; exact hW2⟩, ?_⟩
      rw [hV2, hV0]
      clear * - hP hW2 haK
      omega
    · refine ⟨18, tri_mono ht le_rfl ?_⟩
      rintro M2 ⟨k2, f17, f18, fcur⟩
      have hV2 := hV M2 K _ f18 fcur
      have hP := Phi_bump K a x haK
      have hWa := hW a haK hf hfull
      refine ⟨⟨⟨k2, Or.inr ⟨a, haK, hf, hfull, f17, f18, fcur⟩⟩, by
        rw [hV2, hWa]; exact Nat.le_add_left _ _⟩, ?_⟩
      rw [hV2, hV0]
      clear * - hP hWa haK
      omega
  · have e18 : M.p 18 = ((0 : ℕ) : ℤ) := h18
    refine ⟨⟨hk, Or.inl ⟨h17, 0, Nat.zero_le _, e18, fun b hb => absurd hb (Nat.not_lt_zero _),
      r0.symm ▸ hcur⟩⟩, ?_⟩
    rw [hV M 0 x e18 hcur]
    have := hWle 0 (Nat.zero_le _) (fun b hb => absurd hb (Nat.not_lt_zero _))
    rwa [r0] at this
  · have e18 : M.p 18 = ((0 : ℕ) : ℤ) := h18
    simp only [hV M 0 x e18 hcur]
    have := hWle 0 (Nat.zero_le _) (fun b hb => absurd hb (Nat.not_lt_zero _))
    rw [r0] at this
    clear * - this
    omega

end ARGFContract.Dev.RAM
end

section
/-! The outer loop over all profiles, the rebuild phase, and the specification of the whole
enumeration program. -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

variable {n : ℕ} {f : Finset (Fin n) → ℝ}
variable (c key : Fin n → ℝ) (lab : Fin n → ℕ) (K : ℕ)

/-- Net utility of the prefix set of the profile `x`. -/
noncomputable def val (f : Finset (Fin n) → ℝ) (x : ℕ → ℕ) : ℝ :=
  f (prefSet key lab x) - costOf c (prefSet key lab x)

/-- The incumbent: its digits and its value are stored. -/
structure Best (f : Finset (Fin n) → ℝ) (y : ℕ → ℕ) (M : Mem n) : Prop where
  valid : Valid (cnt lab) K y
  dig : Dig K M.im (3 * (n : ℤ) + 2 + 3 * K) y
  v : M.r 14 = val c key lab f y

theorem save_spec (M : Mem n) (hd : EData c key lab K M) (x : ℕ → ℕ)
    (hdig : Dig K M.im (3 * (n : ℤ) + 2 + 2 * K) x) :
    Tri f saveStmt M (7 * K + 3) (fun M' => Dig K M'.im (3 * (n : ℤ) + 2 + 3 * K) x ∧
      M'.r 14 = M.r 12 + M.r 1 ∧ M'.r 9 = M.r 9 ∧ M'.r 1 = M.r 1 ∧ M'.w = M.w ∧ M'.q = M.q ∧
      M'.m = M.m ∧ (∀ q, q < 12 → M'.p q = M.p q) ∧ M'.p 19 = M.p 19 ∧
      (∀ z : ℤ, (z < 3 * n + 2 + 3 * K ∨ 3 * n + 2 + 4 * K ≤ z) → M'.im z = M.im z)) := by
  unfold saveStmt
  refine tri_bs (T2 := 7 * K + 1) (by simp [straight]) ?_
    (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
  set M1 := execL f [.core (.pset 16 0), .core (.add 14 12 1)] M with hM1
  have a16 : M1.p 16 = 0 := by simp [hM1, execL, exec]
  have a1 : ∀ q, q ≠ 16 → M1.p q = M.p q := fun q hq => by
    simp [hM1, execL, exec, Function.update_apply, hq]
  have r14 : M1.r 14 = M.r 12 + M.r 1 := by simp [hM1, execL, exec]
  have r9 : M1.r 9 = M.r 9 := by simp [hM1, execL, exec]
  have r1 : M1.r 1 = M.r 1 := by simp [hM1, execL, exec]
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ K ∧ M'.p 16 = t ∧
    (∀ q, q < 12 → M'.p q = M.p q) ∧ M'.p 19 = M.p 19 ∧ M'.r = M1.r ∧ M'.w = M.w ∧ M'.q = M.q ∧
    M'.m = M.m ∧ (∀ a, a < t → M'.im (3 * (n : ℤ) + 2 + 3 * K + a) = x a) ∧
    (∀ z : ℤ, (z < 3 * n + 2 + 3 * K ∨ 3 * n + 2 + 4 * K ≤ z) → M'.im z = M.im z))
    (V := fun M' => 7 * (K - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, ep, e19, er, ew, eq, em, ea, ei⟩ hx
    rw [e16, ep 3 (by clear * - ; omega), hd.consts.c3] at hx
    refine ⟨fun a ha => ea a (by clear * - ha hx ht; omega), by rw [er, r14], by rw [er, r9],
      by rw [er, r1], ew, eq, em, ep, e19, ei⟩
  · rintro M' ⟨t, ht, e16, ep, e19, er, ew, eq, em, ea, ei⟩ hx
    rw [e16, ep 3 (by clear * - ; omega), hd.consts.c3] at hx
    have htn : t < K := by clear * - hx; omega
    refine ⟨5, tri_blk' (by simp [straight]) (by simp) ?_⟩
    set M2 := execL f [.padd 22 10 16, .iload 23 22, .padd 24 11 16, .istore 24 23,
      .core (.pinc 16)] M' with hM2
    have e10 : M'.p 10 = 3 * n + 2 + 2 * K := by rw [ep 10 (by clear * - ; omega), hd.consts.c10]
    have e11 : M'.p 11 = 3 * n + 2 + 3 * K := by rw [ep 11 (by clear * - ; omega), hd.consts.c11]
    have hv : M'.im (3 * (n : ℤ) + 2 + 2 * K + t) = x t := by
      rw [ei _ (Or.inl (by clear * - htn; omega))]; exact hdig t htn
    have g16 : M2.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM2, execL, exec, Function.update_apply, e16]
    have gim : M2.im = Function.update M'.im (3 * (n : ℤ) + 2 + 3 * K + t) (x t : ℤ) := by
      simp [hM2, execL, exec, Function.update_apply, e10, e11, e16, hv]
    have gp : ∀ q, q ≠ 16 → q ≠ 22 → q ≠ 23 → q ≠ 24 → M2.p q = M'.p q := fun q h1 h2 h3 h4 => by
      simp [hM2, execL, exec, Function.update_apply, h1, h2, h3, h4]
    refine ⟨⟨t + 1, htn, g16, fun q hq => ?_, ?_, er, ew, eq, em, ?_, ?_⟩, ?_⟩
    · rw [gp q (by clear * - hq; omega) (by clear * - hq; omega) (by clear * - hq; omega)
        (by clear * - hq; omega), ep q hq]
    · rw [gp 19 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
        (by clear * - ; omega), e19]
    · intro a ha
      rw [gim, Function.update_apply]
      split
      · next h =>
        have : a = t := by clear * - h; omega
        rw [this]
      · next h => exact ea a (by clear * - h ha; omega)
    · intro z hz
      rw [gim, Function.update_of_ne (by clear * - hz htn; omega), ei z hz]
    · simp only [g16, e16, Int.toNat_natCast]; clear * - htn; omega
  · exact ⟨0, Nat.zero_le _, by simpa using a16,
      fun q hq => a1 q (by clear * - hq; omega), a1 19 (by clear * - ; omega), rfl, rfl, rfl, rfl,
      fun a ha => absurd ha (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · simp only [a16, Int.toNat_zero]; clear * - ; omega

theorem eval_spec (M : Mem n) (hd : EData c key lab K M) (x y : ℕ → ℕ)
    (hx : Valid (cnt lab) K x) (hcur : Cur c key lab K x M) (hb : Best c key lab K f y M) :
    Tri f evalStmt M (7 * K + 8) (fun M' => EData c key lab K M' ∧ Cur c key lab K x M' ∧
      (∃ y', Best c key lab K f y' M' ∧ val c key lab f y ≤ val c key lab f y' ∧
        val c key lab f x ≤ val c key lab f y') ∧
      M'.q = M.q ++ [prefSet key lab x] ∧ M'.p 19 = M.p 19) := by
  unfold evalStmt
  refine tri_bs (T2 := 7 * K + 5) (by simp [straight]) ?_
    (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
  set M1 := execL f [.query 11, .core (.sub 12 11 9), .core (.sub 13 12 14)] M with hM1
  have p1 : M1.p = M.p := rfl
  have i1 : M1.im = M.im := rfl
  have m1 : M1.m = M.m := rfl
  have w1 : M1.w = M.w := rfl
  have q1 : M1.q = M.q ++ [prefSet key lab x] := by
    rw [← hcur.hw]; rfl
  have r9 : M1.r 9 = M.r 9 := by simp [hM1, execL, exec, Function.update_apply]
  have r1 : M1.r 1 = M.r 1 := by simp [hM1, execL, exec, Function.update_apply]
  have r14 : M1.r 14 = M.r 14 := by simp [hM1, execL, exec, Function.update_apply]
  have r12 : M1.r 12 = val c key lab f x := by
    have : M1.r 12 = f M.w - M.r 9 := by
      simp [hM1, execL, exec, Function.update_apply]
    rw [this, hcur.hw, hcur.h9]; rfl
  have r13 : M1.r 13 = val c key lab f x - val c key lab f y := by
    have : M1.r 13 = M1.r 12 - M.r 14 := by
      simp [hM1, execL, exec, Function.update_apply]
    rw [this, r12, hb.v]
  have hd1 : EData c key lab K M1 :=
    hd.congr c key lab K (fun _ _ => rfl) rfl (fun _ _ => rfl) r1
  have cur1 : Cur c key lab K x M1 := ⟨hcur.hw, r9.trans hcur.h9, hcur.dig⟩
  refine tri_mono (tri_ifr (T := 7 * K + 3) ?_ ?_) (le_refl _) (fun _ h => h)
  · intro h
    rw [r13] at h
    refine tri_blk' (by simp) (by simp) ?_
    exact ⟨hd1, cur1, ⟨y, ⟨hb.valid, hb.dig, r14.trans hb.v⟩, le_rfl,
      by clear * - h; linarith only [h]⟩, q1, rfl⟩
  · intro h
    rw [r13] at h
    refine tri_mono (save_spec c key lab K M1 hd1 x hcur.dig) le_rfl ?_
    rintro M2 ⟨sd, s14, s9, s1, sw, sq, sm, sp, s19, si⟩
    refine ⟨hd1.congr c key lab K sp sm (fun z hz => si z (Or.inl (by clear * - hz; omega))) s1,
      ⟨sw.trans cur1.hw, s9.trans cur1.h9, fun a ha => ?_⟩,
      ⟨x, ⟨hx, sd, ?_⟩, by clear * - h; linarith only [h], le_rfl⟩, sq.trans q1, s19⟩
    · rw [si _ (Or.inl (by clear * - ha; omega))]; exact cur1.dig a ha
    · rw [s14, r12, hd1.r1, add_zero]

/-- What holds when the enumeration has visited everything. -/
def Final (f : Finset (Fin n) → ℝ) (M : Mem n) : Prop :=
  EData c key lab K M ∧
  (∃ y, Best c key lab K f y M ∧
    ∀ z, Valid (cnt lab) K z → val c key lab f z ≤ val c key lab f y) ∧
  M.q.length = Pr (cnt lab) K ∧
  (∀ S, S ∈ M.q ↔ ∃ z, Valid (cnt lab) K z ∧ S = prefSet key lab z)

/-- The invariant while the profile `x` is current and all earlier ones are done. -/
structure Mid (f : Finset (Fin n) → ℝ) (x y : ℕ → ℕ) (M : Mem n) : Prop where
  data : EData c key lab K M
  valid : Valid (cnt lab) K x
  cur : Cur c key lab K x M
  best : Best c key lab K f y M
  opt : ∀ z, Valid (cnt lab) K z → Rk (cnt lab) K z ≤ Rk (cnt lab) K x →
    val c key lab f z ≤ val c key lab f y
  len : M.q.length = Rk (cnt lab) K x + 1
  mem : ∀ S, S ∈ M.q ↔ ∃ z, Valid (cnt lab) K z ∧ Rk (cnt lab) K z ≤ Rk (cnt lab) K x ∧
    S = prefSet key lab z

theorem iter_spec (M : Mem n) (x y : ℕ → ℕ) (h : Mid c key lab K f x y M) (h19 : M.p 19 = 1) :
    (∃ x' T, Tri f iterStmt M T (fun M' => (∃ y', Mid c key lab K f x' y' M') ∧ M'.p 19 = 1) ∧
      Rk (cnt lab) K x' = Rk (cnt lab) K x + 1 ∧
      Rk (cnt lab) K x' < Pr (cnt lab) K ∧
      T + 12 * Phi K x' ≤ 12 * Phi K x + 47 * K + 15) ∨
    (∃ T, Tri f iterStmt M T (fun M' => Final c key lab K f M' ∧ M'.p 19 = 0 ∧ M'.p 0 = 0) ∧
      T ≤ 12 * Phi K x + 47 * K + 15) := by
  have hinc : ∀ (W : ℕ),
      (∀ a0, a0 < K → x a0 < cnt lab a0 → (∀ b < a0, x b = cnt lab b) →
        W = 12 * Phi K (bump a0 x)) →
      ((∀ a, a < K → x a = cnt lab a) → W = 0) →
      Tri f incStmt M (40 * K + 12 * Phi K x + 3 - W) (fun M' => ∃ M1, Keep K M M1 ∧
        Keep K M1 M' ∧
        ((M'.p 17 = 0 ∧ ∀ a, a < K → x a = cnt lab a) ∨
         (∃ a0 < K, x a0 < cnt lab a0 ∧ (∀ b < a0, x b = cnt lab b) ∧ M'.p 17 = 1 ∧
            Cur c key lab K (bump a0 x) M'))) := by
    intro W hW hW0
    unfold incStmt
    set M1 := execL f [.core (.pset 17 0), .core (.pset 18 0)] M with hM1
    have a17 : M1.p 17 = 0 := by simp [hM1, execL, exec, Function.update_apply]
    have a18 : M1.p 18 = 0 := by simp [hM1, execL, exec]
    have a1 : ∀ q, q ≠ 17 → q ≠ 18 → M1.p q = M.p q := fun q hq hq' => by
      simp [hM1, execL, exec, Function.update_apply, hq, hq']
    have k1 : Keep K M M1 := ⟨fun q hq => a1 q (by clear * - hq; omega) (by clear * - hq; omega),
      rfl, rfl, rfl, rfl, fun _ _ => rfl, a1 19 (by clear * - ; omega) (by clear * - ; omega)⟩
    have hd1 := h.data.keep c key lab K k1
    have cur1 : Cur c key lab K x M1 := ⟨h.cur.hw, h.cur.h9, h.cur.dig⟩
    have hWle : W ≤ 40 * K + 12 * Phi K x := by
      by_cases hall : ∀ b, b < K → x b = cnt lab b
      · rw [hW0 hall]; exact Nat.zero_le _
      · have hex : ∃ b, b < K ∧ x b ≠ cnt lab b := by
          by_contra hc
          exact hall (fun b hb => by_contra (fun h => hc ⟨b, hb, h⟩))
        obtain ⟨h1, h2⟩ := Nat.find_spec hex
        have h3 : ∀ b < Nat.find hex, x b = cnt lab b := fun b hb => by
          by_contra h'
          exact Nat.find_min hex hb ⟨lt_trans hb h1, h'⟩
        rw [hW _ h1 (lt_of_le_of_ne (h.valid.1 _ h1) h2) h3, Phi_bump K _ x h1]
        have := Phi_reset_anti K 0 (Nat.find hex) x (Nat.zero_le _)
        have r0 : resetBelow 0 x = x := by funext b; simp [resetBelow]
        rw [r0] at this
        clear * - this h1
        omega
    refine tri_bs (T2 := 40 * K + 12 * Phi K x + 1 - W) (by simp [straight]) ?_
      (by simp only [List.length_cons, List.length_nil]; clear * - hWle; omega)
    rw [← hM1]
    refine tri_mono (digit_loop c key lab K M1 hd1 x h.valid.1 M1 a17 a18 (Keep.refl K M1) cur1
      W hW hW0) le_rfl ?_
    rintro M2 ⟨k2, h2⟩
    exact ⟨M1, k1, k2, h2⟩
  have after : ∀ M2, ∀ M1, Keep K M M1 → Keep K M1 M2 →
      EData c key lab K M2 ∧ Best c key lab K f y M2 ∧ M2.q = M.q ∧ M2.p 0 = 0 := by
    intro M2 M1 k1 k2
    have k := k1.trans K k2
    have hd2 := h.data.keep c key lab K k
    refine ⟨hd2, ⟨h.best.valid, fun a ha => ?_, k.hr14.trans h.best.v⟩, k.hq, hd2.consts.c0⟩
    rw [k.him _ (Or.inr (by clear * - ; omega))]; exact h.best.dig a ha
  unfold iterStmt
  by_cases hall : ∀ a, a < K → x a = cnt lab a
  · right
    refine ⟨40 * K + 12 * Phi K x + 3 + 3, ?_, by clear * - ; omega⟩
    refine tri_seq' (T1 := 40 * K + 12 * Phi K x + 3) (T2 := 3)
      (by
        refine tri_mono (hinc 0 (fun a0 h1 h2 _ => ?_) (fun _ => rfl)) (Nat.sub_le _ _)
          (fun _ h => h)
        rw [hall a0 h1] at h2
        exact absurd h2 (lt_irrefl _)) ?_ le_rfl
    rintro M2 ⟨M1, k1, k2, hres⟩
    obtain ⟨hd2, hb2, hq2, h02⟩ := after M2 M1 k1 k2
    have e17 : M2.p 17 = 0 := by
      rcases hres with ⟨e, _⟩ | ⟨a0, h1, h2, _⟩
      · exact e
      · rw [hall a0 h1] at h2
        exact absurd h2 (lt_irrefl _)
    refine tri_bs (T2 := 2) (by simp [straight]) ?_ (by simp)
    set M3 := execL f [.core (.pcopy 19 17)] M2 with hM3
    have g19 : M3.p 19 = 0 := by simp [hM3, execL, exec, e17]
    have gp : ∀ q, q ≠ 19 → M3.p q = M2.p q := fun q hq => by
      simp [hM3, execL, exec, Function.update_apply, hq]
    refine tri_mono (tri_ifp (T := 0) ?_ ?_) (le_refl _) (fun _ h => h)
    swap
    · intro hc
      rw [gp 17 (by clear * - ; omega), gp 0 (by clear * - ; omega), e17, h02] at hc
      exact absurd le_rfl hc
    intro _
    refine tri_blk' (by simp) (by simp) ⟨?_, g19, show M3.p 0 = 0 by
      rw [gp 0 (by clear * - ; omega), h02]⟩
    have hfull := fun z (hz : Valid (cnt lab) K z) => Rk_le_of_full (cnt lab) K x z hall hz
    have hd3 : EData c key lab K M3 :=
      hd2.congr c key lab K (fun q hq => gp q (by clear * - hq; omega)) rfl (fun _ _ => rfl) rfl
    refine ⟨hd3, ⟨y, ⟨hb2.valid, hb2.dig, hb2.v⟩, fun z hz => h.opt z hz (hfull z hz).1⟩, ?_, ?_⟩
    · show M2.q.length = _
      rw [hq2, h.len, (hfull x h.valid).2]
    · intro S
      show S ∈ M2.q ↔ _
      rw [hq2, h.mem]
      constructor
      · rintro ⟨z, hz, _, e⟩; exact ⟨z, hz, e⟩
      · rintro ⟨z, hz, e⟩; exact ⟨z, hz, (hfull z hz).1, e⟩
  · left
    have hex : ∃ b, b < K ∧ x b ≠ cnt lab b := by
      by_contra hc
      exact hall (fun b hb => by_contra (fun h' => hc ⟨b, hb, h'⟩))
    obtain ⟨a0, ha0⟩ : ∃ a, a = Nat.find hex := ⟨_, rfl⟩
    have h1 : a0 < K := ha0 ▸ (Nat.find_spec hex).1
    have h2 : x a0 < cnt lab a0 :=
      lt_of_le_of_ne (h.valid.1 _ h1) (ha0 ▸ (Nat.find_spec hex).2)
    have h3 : ∀ b < a0, x b = cnt lab b := fun b hb => by
      by_contra h'
      exact Nat.find_min hex (ha0 ▸ hb) ⟨lt_trans hb h1, h'⟩
    have uniq : ∀ a1, a1 < K → x a1 < cnt lab a1 → (∀ b < a1, x b = cnt lab b) → a1 = a0 := by
      intro a1 g1 g2 g3
      rcases lt_trichotomy a1 a0 with hl | he | hl
      · rw [h3 a1 hl] at g2; exact absurd g2 (lt_irrefl _)
      · exact he
      · rw [g3 a0 hl] at h2; exact absurd h2 (lt_irrefl _)
    obtain ⟨x', hx'⟩ : ∃ x', x' = bump a0 x := ⟨_, rfl⟩
    have vx' : Valid (cnt lab) K x' := hx' ▸ Valid_bump (cnt lab) K a0 x h.valid h1 h2
    have rx' : Rk (cnt lab) K x' = Rk (cnt lab) K x + 1 := hx' ▸ Rk_bump (cnt lab) K a0 x h1 h3
    have hW : 12 * Phi K x' ≤ 40 * K + 12 * Phi K x + 3 := by
      rw [hx', Phi_bump K a0 x h1]
      have := Phi_reset_anti K 0 a0 x (Nat.zero_le _)
      have r0 : resetBelow 0 x = x := by funext b; simp [resetBelow]
      rw [r0] at this
      clear * - this h1
      omega
    -- the new set was not queried before and is queried now
    have step : ∀ z, Valid (cnt lab) K z →
        (Rk (cnt lab) K z ≤ Rk (cnt lab) K x' ↔ Rk (cnt lab) K z ≤ Rk (cnt lab) K x ∨ z = x') := by
      intro z hz
      rw [rx']
      constructor
      · intro hle
        rcases Nat.of_le_succ hle with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Valid_inj (cnt lab) K z x' hz vx' (h'.trans rx'.symm))
      · rintro (h' | h')
        · exact Nat.le_succ_of_le h'
        · rw [h', rx']
    refine ⟨x', ?_⟩
    have main : Tri f (.seq incStmt (.seq (.blk [.core (.pcopy 19 17)])
        (.ifp 17 0 (.blk []) evalStmt))) M
        (40 * K + 12 * Phi K x + 3 - 12 * Phi K x' + (7 * K + 11))
        (fun M' => (∃ y', Mid c key lab K f x' y' M') ∧ M'.p 19 = 1) := by
      refine tri_seq' (T1 := 40 * K + 12 * Phi K x + 3 - 12 * Phi K x') (T2 := 7 * K + 11)
        (hinc (12 * Phi K x') (fun a1 g1 g2 g3 => by rw [uniq a1 g1 g2 g3, hx'])
          (fun hc => absurd hc hall)) ?_ le_rfl
      rintro M2 ⟨M1, k1, k2, hres⟩
      obtain ⟨hd2, hb2, hq2, h02⟩ := after M2 M1 k1 k2
      have hres' : M2.p 17 = 1 ∧ Cur c key lab K x' M2 := by
        rcases hres with ⟨_, hc⟩ | ⟨a1, g1, g2, g3, e17, cur⟩
        · exact absurd hc hall
        · exact ⟨e17, by rw [hx', ← uniq a1 g1 g2 g3]; exact cur⟩
      obtain ⟨e17, cur2⟩ := hres'
      refine tri_bs (T2 := 7 * K + 10) (by simp [straight]) ?_
        (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
      set M3 := execL f [.core (.pcopy 19 17)] M2 with hM3
      have g19 : M3.p 19 = 1 := by simp [hM3, execL, exec, e17]
      have gp : ∀ q, q ≠ 19 → M3.p q = M2.p q := fun q hq => by
        simp [hM3, execL, exec, Function.update_apply, hq]
      have hd3 : EData c key lab K M3 :=
        hd2.congr c key lab K (fun q hq => gp q (by clear * - hq; omega)) rfl (fun _ _ => rfl) rfl
      have cur3 : Cur c key lab K x' M3 := ⟨cur2.hw, cur2.h9, cur2.dig⟩
      have hb3 : Best c key lab K f y M3 := ⟨hb2.valid, hb2.dig, hb2.v⟩
      refine tri_mono (tri_ifp (T := 7 * K + 8) ?_ ?_) (le_refl _) (fun _ h => h)
      · intro hc
        rw [gp 17 (by clear * - ; omega), gp 0 (by clear * - ; omega), e17, h02] at hc
        exact absurd hc (by decide)
      intro _
      refine tri_mono (eval_spec c key lab K M3 hd3 x' y vx' cur3 hb3) le_rfl ?_
      rintro M4 ⟨hd4, cur4, ⟨y4, hb4, le1, le2⟩, q4, e19⟩
      have q4' : M4.q = M.q ++ [prefSet key lab x'] := by
        rw [q4]; show M2.q ++ _ = _; rw [hq2]
      refine ⟨⟨y4, ?_⟩, e19.trans g19⟩
      have opt4 : ∀ z, Valid (cnt lab) K z → Rk (cnt lab) K z ≤ Rk (cnt lab) K x' →
          val c key lab f z ≤ val c key lab f y4 := by
        intro z hz hle
        rcases (step z hz).mp hle with h' | h'
        · exact le_trans (h.opt z hz h') le1
        · rw [h']; exact le2
      refine ⟨hd4, vx', cur4, hb4, opt4, ?_, fun S => ?_⟩
      · rw [q4', List.length_append, h.len, rx']; rfl
      · rw [q4', List.mem_append, h.mem, List.mem_singleton]
        constructor
        · rintro (⟨z, hz, hle, e⟩ | e)
          · exact ⟨z, hz, (step z hz).mpr (Or.inl hle), e⟩
          · exact ⟨x', vx', le_rfl, e⟩
        · rintro ⟨z, hz, hle, e⟩
          rcases (step z hz).mp hle with h' | h'
          · exact Or.inl ⟨z, hz, h', e⟩
          · exact Or.inr (h' ▸ e)
    refine ⟨_, main, rx', Rk_lt (cnt lab) K x' vx'.1, ?_⟩
    clear * - hW
    omega

theorem outer_spec (M : Mem n) (h : Mid c key lab K f (fun _ => 0) (fun _ => 0) M)
    (h19 : M.p 19 = 1) :
    Tri f (.whl 0 19 iterStmt) M ((Pr (cnt lab) K + 1) * (50 * K + 100) + 1)
      (Final c key lab K f) := by
  have hdg : ∀ (M' : Mem n) (x : ℕ → ℕ), Valid (cnt lab) K x →
      Dig K M'.im (3 * (n : ℤ) + 2 + 2 * K) x → M'.p 19 = 1 →
      (if M'.p 19 = 1 then
        (Pr (cnt lab) K - Rk (cnt lab) K (dg K M')) * (50 * K + 100) + 12 * Phi K (dg K M')
        else 0) =
      (Pr (cnt lab) K - Rk (cnt lab) K x) * (50 * K + 100) + 12 * Phi K x := by
    intro M' x _ hd e
    rw [if_pos e, Rk_dg K _ M' x hd, Phi_dg K M' x hd]
  have h0 : Phi K (fun _ => 0) = 0 := by simp [Phi]
  have hV0 : (if M.p 19 = 1 then
      (Pr (cnt lab) K - Rk (cnt lab) K (dg K M)) * (50 * K + 100) + 12 * Phi K (dg K M)
      else 0) = Pr (cnt lab) K * (50 * K + 100) := by
    rw [hdg M _ (Valid_zero _ _) h.cur.dig h19, h0, Rk_zero, Nat.sub_zero, Nat.mul_zero,
      Nat.add_zero]
  refine tri_mono (tri_whl (I := fun M' =>
      (M'.p 19 = 1 ∧ ∃ x y, Mid c key lab K f x y M') ∨
       (M'.p 19 = 0 ∧ M'.p 0 = 0 ∧ Final c key lab K f M'))
    (V := fun M' => if M'.p 19 = 1 then
        (Pr (cnt lab) K - Rk (cnt lab) K (dg K M')) * (50 * K + 100) + 12 * Phi K (dg K M')
        else 0)
    ?_ ?_ (Or.inl ⟨h19, _, _, h⟩)) ?_ (fun _ h => h)
  · rintro M' (h' | h') hexit
    · obtain ⟨e19, x, y, hm⟩ := h'
      rw [hm.data.consts.c0, e19] at hexit
      exact absurd (by decide) hexit
    · exact h'.2.2
  · rintro M' (h' | h') hcont
    swap
    · rw [h'.2.1, h'.1] at hcont
      exact absurd hcont (by decide)
    obtain ⟨e19, x, y, hm⟩ := h'
    have hlt := Rk_lt (cnt lab) K x hm.valid.1
    have hV := hdg M' x hm.valid hm.cur.dig e19
    rcases iter_spec c key lab K M' x y hm e19 with
      ⟨x', T, ht, hr, hr', hT⟩ | ⟨T, ht, hT⟩
    · refine ⟨T, tri_mono ht le_rfl ?_⟩
      rintro M2 ⟨⟨y', hm'⟩, e19'⟩
      refine ⟨Or.inl ⟨e19', x', y', hm'⟩, ?_⟩
      rw [hdg M2 x' hm'.valid hm'.cur.dig e19', hV]
      have e : Pr (cnt lab) K - Rk (cnt lab) K x = (Pr (cnt lab) K - Rk (cnt lab) K x') + 1 := by
        clear * - hr hr'; omega
      rw [e, Nat.add_mul, Nat.one_mul]
      clear * - hT
      omega
    · refine ⟨T, tri_mono ht le_rfl ?_⟩
      rintro M2 ⟨hf, e19', e0⟩
      refine ⟨Or.inr ⟨e19', e0, hf⟩, ?_⟩
      rw [if_neg (by rw [e19']; decide), hV]
      have : 50 * K + 100 ≤ (Pr (cnt lab) K - Rk (cnt lab) K x) * (50 * K + 100) :=
        Nat.le_mul_of_pos_left _ (by clear * - hlt; omega)
      clear * - this hT
      omega
  · rw [hV0, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) 1

/-! ### Rebuilding the best set -/

def below (a : ℕ) (y : ℕ → ℕ) : ℕ → ℕ := fun b => if b < a then y b else 0

theorem below_succ (a : ℕ) (y : ℕ → ℕ) :
    below (a + 1) y = Function.update (below a y) a (y a) := by
  funext b
  by_cases h : b = a
  · subst h; simp [below]
  · rw [Function.update_of_ne h]
    simp only [below]
    by_cases h' : b < a
    · rw [if_pos h', if_pos (Nat.lt_succ_of_lt h')]
    · rw [if_neg h', if_neg (by clear * - h h'; omega)]

theorem build_spec (M : Mem n) (hd : EData c key lab K M) (y : ℕ → ℕ)
    (hy : Valid (cnt lab) K y) (hdig : Dig K M.im (3 * (n : ℤ) + 2 + 3 * K) y)
    (hw : M.w = ∅) (h16 : M.p 16 = 0) :
    Tri f (.whl 16 3 buildOuter) M (9 * Phi K y + 8 * K + 1) (fun M' =>
      M'.w = prefSet key lab y ∧ M'.q = M.q) := by
  have b0 : below 0 y = fun _ => 0 := by funext b; simp [below]
  have bK : below K y = y := by
    funext b
    simp only [below]
    split
    · rfl
    · next h => rw [hy.2 b (Nat.le_of_not_lt h)]
  let V : ℕ → ℕ := fun a => ∑ b ∈ Ico a K, (9 * y b + 8)
  have hVs : ∀ a, a < K → V a = (9 * y a + 8) + V (a + 1) := fun a ha =>
    sum_eq_sum_Ico_succ_bot ha _
  have hV0 : V 0 = 9 * Phi K y + 8 * K := by
    show ∑ b ∈ Ico 0 K, (9 * y b + 8) = _
    rw [← range_eq_Ico, sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul,
      Nat.mul_comm K]
    rfl
  refine tri_mono (tri_whl (I := fun M' => ∃ a ≤ K, M'.p 16 = (a : ℕ) ∧ EData c key lab K M' ∧
      Dig K M'.im (3 * (n : ℤ) + 2 + 3 * K) y ∧ M'.w = prefSet key lab (below a y) ∧ M'.q = M.q)
    (V := fun M' => V (M'.p 16).toNat) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨a, ha, e16, hd', _, hw', hq'⟩ hexit
    rw [e16, hd'.consts.c3] at hexit
    have : a = K := by clear * - hexit ha; omega
    rw [this, bK] at hw'
    exact ⟨hw', hq'⟩
  · rintro M' ⟨a, ha, e16, hd', hdig', hw', hq'⟩ hcont
    rw [e16, hd'.consts.c3] at hcont
    have haK : a < K := by exact_mod_cast hcont
    have hya : y a ≤ cnt lab a := hy.1 a haK
    refine ⟨9 * y a + 5, ?_⟩
    unfold buildOuter
    refine tri_bs (T2 := 9 * y a + 2) (by simp [straight]) ?_
      (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
    set M1 := execL f [.padd 22 11 16, .iload 23 22, .core (.pset 31 0)] M' with hM1
    have a23 : M1.p 23 = y a := by
      simp [hM1, execL, exec, Function.update_apply, hd'.consts.c11, e16, hdig' a haK]
    have a31 : M1.p 31 = 0 := by simp [hM1, execL, exec]
    have a1 : ∀ q, q ≠ 22 → q ≠ 23 → q ≠ 31 → M1.p q = M'.p q := fun q g1 g2 g3 => by
      simp [hM1, execL, exec, Function.update_apply, g1, g2, g3]
    have hd1 : EData c key lab K M1 :=
      hd'.congr c key lab K (fun q hq => a1 q (by clear * - hq; omega) (by clear * - hq; omega)
        (by clear * - hq; omega)) rfl (fun _ _ => rfl) rfl
    refine tri_seq' (T1 := 9 * y a + 1) (T2 := 1)
      (P := fun M2 => EData c key lab K M2 ∧ M2.p 16 = (a : ℕ) ∧ M2.im = M'.im ∧
        M2.w = prefSet key lab (below (a + 1) y) ∧ M2.q = M.q) ?_ ?_ (by clear * - ; omega)
    · refine tri_mono (tri_whl (I := fun M2 => ∃ j ≤ y a, M2.p 31 = (j : ℕ) ∧ M2.p 23 = y a ∧
          EData c key lab K M2 ∧ M2.p 16 = (a : ℕ) ∧ M2.im = M'.im ∧
          M2.w = prefSet key lab (Function.update (below a y) a j) ∧ M2.q = M.q)
        (V := fun M2 => 9 * (y a - (M2.p 31).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
      · rintro M2 ⟨j, hj, e31, e23, hd2, f16, im2, w2, q2⟩ hexit
        rw [e31, e23] at hexit
        have : j = y a := by clear * - hexit hj; omega
        rw [this, ← below_succ] at w2
        exact ⟨hd2, f16, im2, w2, q2⟩
      · rintro M2 ⟨j, hj, e31, e23, hd2, f16, im2, w2, q2⟩ hcont2
        rw [e31, e23] at hcont2
        have hjy : j < y a := by exact_mod_cast hcont2
        have hjc : j < cnt lab a := lt_of_lt_of_le hjy hya
        refine ⟨7, ?_⟩
        unfold buildInner
        refine tri_blk' (by simp [straight, locate]) (by simp [locate]) ?_
        rw [execL_append]
        obtain ⟨e, hl, hr, b29, bp, br, bm, bim, bw, bq⟩ := locate_spec (f := f) c key lab K M2
          hd2 16 31 a j (Or.inl rfl) (Or.inr rfl) f16 e31 haK hjc
        set M3 := execL f (locate 16 31) M2 with hM3
        set M4 := execL f [.insertAgent 29, .core (.pinc 31)] M3 with hM4
        have c0 : below a y a = 0 := by simp [below]
        obtain ⟨hins, _⟩ := prefSet_step key lab (Function.update (below a y) a j)
          (Function.update (below a y) a (j + 1)) a e hl (by rw [hr, Function.update_self])
          (by simp) (fun b hb => by simp [Function.update_of_ne hb])
        have w4 : M4.w = prefSet key lab (Function.update (below a y) a (j + 1)) := by
          have : M4.w = insert e M3.w := by simp [hM4, execL, exec, b29, agentAt_val]
          rw [this, bw, w2, hins]
        have g31 : M4.p 31 = ((j + 1 : ℕ) : ℤ) := by
          have : M4.p 31 = M3.p 31 + 1 := by
            simp [hM4, execL, exec, b29, agentAt_val]
          rw [this, bp 31 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
            (by clear * - ; omega), e31]
          rfl
        have gp : ∀ q, q ≠ 26 → q ≠ 27 → q ≠ 28 → q ≠ 29 → q ≠ 31 → M4.p q = M2.p q := by
          intro q g1 g2 g3 g4 g5
          have : M4.p q = M3.p q := by
            simp [hM4, execL, exec, b29, agentAt_val, Function.update_apply, g5]
          rw [this, bp q g1 g2 g3 g4]
        have gr : M4.r = M2.r := by
          have : M4.r = M3.r := by simp [hM4, execL, exec, b29, agentAt_val]
          rw [this, br]
        have gm : M4.m = M2.m := by
          have : M4.m = M3.m := by simp [hM4, execL, exec, b29, agentAt_val]
          rw [this, bm]
        have gim : M4.im = M2.im := by
          have : M4.im = M3.im := by simp [hM4, execL, exec, b29, agentAt_val]
          rw [this, bim]
        have gq : M4.q = M2.q := by
          have : M4.q = M3.q := by simp [hM4, execL, exec, b29, agentAt_val]
          rw [this, bq]
        have hd4 : EData c key lab K M4 :=
          hd2.congr c key lab K (fun q hq => gp q (by clear * - hq; omega)
            (by clear * - hq; omega) (by clear * - hq; omega) (by clear * - hq; omega)
            (by clear * - hq; omega)) gm (fun _ _ => by rw [gim]) (by rw [gr])
        refine ⟨⟨j + 1, hjy, g31, ?_, hd4, ?_, gim.trans im2, w4, gq.trans q2⟩, ?_⟩
        · rw [gp 23 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
            (by clear * - ; omega) (by clear * - ; omega), e23]
        · rw [gp 16 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega)
            (by clear * - ; omega) (by clear * - ; omega), f16]
        · simp only [g31, e31, Int.toNat_natCast]; clear * - hjy; omega
      · refine ⟨0, Nat.zero_le _, a31, a23, hd1, ?_, rfl, ?_, hq'⟩
        · rw [a1 16 (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega), e16]
        · show M'.w = _
          have : Function.update (below a y) a 0 = below a y := by
            conv_rhs => rw [← Function.update_eq_self a (below a y)]
            simp [below]
          rw [this]; exact hw'
      · simp only [a31, Int.toNat_zero, Nat.sub_zero]; exact le_rfl
    · rintro M2 ⟨hd2, f16, im2, w2, q2⟩
      refine tri_blk' (by simp [straight]) (by simp) ?_
      set M3 := execL f [.core (.pinc 16)] M2 with hM3
      have g16 : M3.p 16 = ((a + 1 : ℕ) : ℤ) := by simp [hM3, execL, exec, f16]
      have gp : ∀ q, q ≠ 16 → M3.p q = M2.p q := fun q hq => by
        simp [hM3, execL, exec, Function.update_apply, hq]
      refine ⟨⟨a + 1, haK, g16, hd2.congr c key lab K (fun q hq => gp q (by clear * - hq; omega))
        rfl (fun _ _ => rfl) rfl, ?_, w2, q2⟩, ?_⟩
      · show Dig K M2.im _ y
        rw [im2]; exact hdig'
      · simp only [g16, e16, Int.toNat_natCast]
        rw [hVs a haK]
        clear * -
        omega
  · refine ⟨0, Nat.zero_le _, h16, hd, hdig, ?_, rfl⟩
    rw [hw, b0, prefSet_zero]
  · simp only [h16, Int.toNat_zero, hV0]; exact le_rfl

/-- Running time of the whole enumeration program. -/
def enumTime (n K P : ℕ) : ℕ :=
  300 * (n + 1) * (Nat.log 2 (n + 1) + 2) + 200 * (K + 1) * (P + 1) + 100 * (n + 1)

theorem enum_spec (kc : List OracleInstr) (M0 : Mem n) (hk : KeySpec (f := f) kc key M0)
    (hlab : ∀ i, lab i < K) (hcost : ∀ i : Fin n, M0.m (i.val : ℤ) = c i)
    (h0 : M0.im 0 = n) (h1 : M0.im 1 = K) (hl : ∀ i : Fin n, M0.im (2 + (i.val : ℤ)) = lab i)
    (hz : ∀ z : ℤ, (n : ℤ) + 2 ≤ z → M0.im z = 0)
    (hr1 : M0.r 1 = 0) (hw : M0.w = ∅) (hq : M0.q = []) :
    Tri f (enumStmt kc) M0 (enumTime n K (Pr (cnt lab) K)) (fun M =>
      (∃ y, Valid (cnt lab) K y ∧ M.w = prefSet key lab y ∧
        ∀ z, Valid (cnt lab) K z → val c key lab f z ≤ val c key lab f y) ∧
      M.q.length = Pr (cnt lab) K ∧
      (∀ S, S ∈ M.q ↔ ∃ z, Valid (cnt lab) K z ∧ S = prefSet key lab z)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = Pr (cnt lab) K := ⟨_, rfl⟩
  rw [← hP]
  have hsum : ∑ a ∈ range K, cnt lab a = n := sum_cnt lab K hlab
  have hPhi : ∀ y, Valid (cnt lab) K y → Phi K y ≤ n := fun y hy => by
    rw [← hsum]; exact sum_le_sum (fun a ha => hy.1 a (mem_range.mp ha))
  obtain ⟨S, hS⟩ : ∃ S, S = (n + 1) * (Nat.log 2 (n + 1) + 2) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (K + 1) * (P + 1) := ⟨_, rfl⟩
  have hQK : K + 1 ≤ Q := by
    rw [hQ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have houter : (P + 1) * (50 * K + 100) ≤ 100 * Q := by
    rw [hQ]
    have := Nat.mul_le_mul_left (P + 1) (show 50 * K + 100 ≤ 100 * (K + 1) by clear * - ; omega)
    refine this.trans (le_of_eq ?_)
    ring
  have hsort : 200 * (n + 1) * (Nat.log 2 (n + 1) + 2) = 200 * S := by rw [hS]; ring
  have htime : enumTime n K P = 300 * S + 200 * Q + 100 * (n + 1) := by
    unfold enumTime; rw [hS, hQ]; ring
  have hnS : n + 1 ≤ S := by
    rw [hS]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [htime]
  unfold enumStmt
  refine tri_seq' (T1 := 20 * n + 20) (T2 := 300 * S + 200 * Q + 80 * (n + 1))
    (init_spec K kc key M0 hk h0 h1 hr1) ?_ (by clear * - hnS; omega)
  rintro M1 ⟨hL1, m1, w1, q1, r01, r11, im1⟩
  have cd1 : CmpData key lab K M1 := ⟨hL1.consts, hL1.keys, fun i => by
    rw [im1 _ (Or.inl (by have := i.isLt; clear * - this; omega)), hl]⟩
  refine tri_seq' (T1 := 200 * S) (T2 := 100 * S + 200 * Q + 80 * (n + 1))
    (hsort ▸ sort_spec key lab K M1 cd1 hL1.arr) ?_ (by clear * - ; omega)
  rintro M2 ⟨s2, cd2, arr2⟩
  have lab2 : ∀ i : Fin n, M2.im (2 + (i.val : ℤ)) = lab i := cd2.labs
  have z2 : ∀ z : ℤ, 3 * (n : ℤ) + 2 ≤ z → M2.im z = 0 := fun z hz' => by
    rw [s2.him _ (Or.inr hz'), im1 _ (Or.inr hz'), hz _ (by clear * - hz'; omega)]
  have cost2 : ∀ i : Fin n, M2.m (i.val : ℤ) = c i := fun i => by
    have := i.isLt
    rw [s2.hm _ (by clear * - this; omega), m1 _ (by clear * - this; omega), hcost]
  have r12 : M2.r 1 = 0 := by rw [s2.hr1, r11]
  have w2 : M2.w = ∅ := by rw [s2.hw, w1, hw]
  have q2 : M2.q = [] := by rw [s2.hq, q1, hq]
  refine tri_seq' (T1 := 10 * n + 2) (T2 := 100 * S + 200 * Q + 70 * (n + 1))
    (count_spec lab K M2 cd2.consts hlab lab2
      (fun z hz' => z2 z (by clear * - hz'; omega))) ?_ (by clear * - ; omega)
  rintro M3 ⟨cnt3, im3, m3, w3, q3, r3, p3⟩
  have C3 : Consts K M3 := cd2.consts.congr p3
  refine tri_seq' (T1 := 10 * K + 3) (T2 := 100 * S + 190 * Q + 70 * (n + 1))
    (start_spec lab K M3 C3 cnt3) ?_ (by clear * - hQK; omega)
  rintro M4 ⟨st4, im4, m4, w4, q4, r4, p4⟩
  have C4 : Consts K M4 := C3.congr p4
  have hd4 : EData c key lab K M4 := by
    refine ⟨C4, fun i => by rw [m4, m3, cost2], fun t ht => ?_, fun a ha => ?_, st4,
      by rw [r4, r3, r12]⟩
    · have : t < n := by rwa [sorted_length] at ht
      rw [im4 _ (Or.inl (by clear * - this; omega)), im3 _ (Or.inl (by clear * - this; omega))]
      exact arr2 t ht
    · rw [im4 _ (Or.inr (by clear * - ; omega))]; exact cnt3 a ha
  have z4 : ∀ z : ℤ, 3 * (n : ℤ) + 2 + 2 * K ≤ z → M4.im z = 0 := fun z hz' => by
    rw [im4 _ (Or.inr (by clear * - hz'; omega)), im3 _ (Or.inr hz'),
      z2 _ (by clear * - hz'; omega)]
  have w4' : M4.w = ∅ := by rw [w4, w3, w2]
  have q4' : M4.q = [] := by rw [q4, q3, q2]
  refine tri_bs (T2 := 100 * S + 180 * Q + 70 * (n + 1)) (by simp [straight]) ?_
    (by simp only [List.length_cons, List.length_nil]; clear * - hQK; omega)
  set M5 := execL f [.core (.add 9 1 1), .query 11, .core (.sub 14 11 9), .core (.pset 19 1)] M4
    with hM5
  have g19 : M5.p 19 = 1 := by simp [hM5, execL, exec]
  have gp : ∀ q, q ≠ 19 → M5.p q = M4.p q := fun q hq' => by
    simp [hM5, execL, exec, Function.update_apply, hq']
  have g9 : M5.r 9 = 0 := by simp [hM5, execL, exec, Function.update_apply, hd4.r1]
  have g1 : M5.r 1 = M4.r 1 := by simp [hM5, execL, exec, Function.update_apply]
  have g14 : M5.r 14 = f ∅ := by
    have : M5.r 14 = f M4.w - (M4.r 1 + M4.r 1) := by
      simp [hM5, execL, exec, Function.update_apply]
    rw [this, w4', hd4.r1]; simp
  have gq : M5.q = [∅] := by
    have : M5.q = M4.q ++ [M4.w] := rfl
    rw [this, q4', w4']; rfl
  have hd5 : EData c key lab K M5 :=
    hd4.congr c key lab K (fun q hq' => gp q (by clear * - hq'; omega)) rfl (fun _ _ => rfl) g1
  have zero_set : prefSet key lab (fun _ => 0) = ∅ := prefSet_zero key lab
  have zero_cost : costOf c (∅ : Finset (Fin n)) = 0 := by simp [costOf]
  have vzero : val c key lab f (fun _ => 0) = f ∅ := by
    unfold val; rw [zero_set, zero_cost, sub_zero]
  have mid : Mid c key lab K f (fun _ => 0) (fun _ => 0) M5 := by
    have only : ∀ z, Valid (cnt lab) K z → Rk (cnt lab) K z ≤ Rk (cnt lab) K (fun _ => 0) →
        z = fun _ => 0 := fun z hz' hle => by
      rw [Rk_zero] at hle
      exact Valid_inj (cnt lab) K z _ hz' (Valid_zero _ _)
        (by rw [Rk_zero]; exact Nat.le_zero.mp hle)
    refine ⟨hd5, Valid_zero _ _, ⟨?_, ?_, fun a ha => ?_⟩, ⟨Valid_zero _ _, fun a ha => ?_, ?_⟩,
      fun z hz' hle => ?_, ?_, fun T => ?_⟩
    · show M4.w = _
      rw [w4', zero_set]
    · rw [g9, zero_set, zero_cost]
    · exact z4 _ (by clear * - ; omega)
    · exact z4 _ (by clear * - ; omega)
    · rw [g14, vzero]
    · rw [only z hz' hle]
    · rw [gq, Rk_zero]; rfl
    · rw [gq, List.mem_singleton]
      constructor
      · intro e
        exact ⟨_, Valid_zero _ _, le_rfl, by rw [e, zero_set]⟩
      · rintro ⟨z, hz', hle, e⟩
        rw [e, only z hz' hle, zero_set]
  refine tri_seq' (T1 := 100 * Q + 1) (T2 := 100 * S + 79 * Q + 70 * (n + 1))
    (tri_mono (outer_spec c key lab K M5 mid g19) (by
      rw [← hP]; clear * - houter; omega) (fun _ h => h)) ?_ (by clear * - hQK; omega)
  rintro M6 ⟨hd6, ⟨y, hb, hopt⟩, hlen, hmem⟩
  refine tri_seq' (T1 := 4 * n + 2) (T2 := 100 * S + 79 * Q + 66 * (n + 1))
    (eraseAll_spec M6 hd6.consts.c2) ?_ (by clear * - ; omega)
  rintro M7 ⟨w7, r7, m7, im7, q7, p7⟩
  have hd7 : EData c key lab K M7 :=
    hd6.congr c key lab K (fun q hq' => p7 q (by clear * - hq'; omega)) m7 (fun _ _ => by rw [im7])
      (by rw [r7])
  refine tri_bs (T2 := 9 * Phi K y + 8 * K + 1) (by simp [straight]) ?_ (by
    have := hPhi y hb.valid
    simp only [List.length_cons, List.length_nil]
    clear * - this hQK; omega)
  set M8 := execL f [.core (.pset 16 0)] M7 with hM8
  have g16 : M8.p 16 = 0 := by simp [hM8, execL, exec]
  have gp8 : ∀ q, q ≠ 16 → M8.p q = M7.p q := fun q hq' => by
    simp [hM8, execL, exec, Function.update_apply, hq']
  have hd8 : EData c key lab K M8 :=
    hd7.congr c key lab K (fun q hq' => gp8 q (by clear * - hq'; omega)) rfl (fun _ _ => rfl) rfl
  have dig8 : Dig K M8.im (3 * (n : ℤ) + 2 + 3 * K) y := fun a ha => by
    show M7.im _ = _
    rw [im7]; exact hb.dig a ha
  refine tri_mono (build_spec c key lab K M8 hd8 y hb.valid dig8 w7 g16) le_rfl ?_
  rintro M9 ⟨w9, q9⟩
  have q9' : M9.q = M6.q := q9.trans q7
  refine ⟨⟨y, hb.valid, w9, hopt⟩, ?_, fun T => ?_⟩
  · rw [q9', hlen, hP]
  · rw [q9', hmem]

end ARGFContract.Dev.RAM
end

section
/-! The enumeration program on the encoded input, in the language of the statements. -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

variable {n : ℕ}

theorem adm_enum (kc : List OracleInstr) (h : Admissible kc) : (enumStmt kc).Adm := by
  have h' : (Stmt.blk kc).Adm := h
  simp only [enumStmt, initStmt, keyBody, Stmt.Adm]
  simp [setupCode, sortStmt, pairStmt, boundsStmt, mergeBody, takeFrom, cmpStmt, copyStmt,
    countStmt, startStmt, iterStmt, incStmt, digitBody, dropBody, locate, evalStmt, saveStmt,
    eraseAll, buildOuter, buildInner, Stmt.Adm, Admissible, h]
  exact h

theorem adm_compKey : Admissible compKey := by simp [compKey, Admissible]

theorem Pr_block {m : ℕ} (cls : Fin n → Fin m) :
    Pr (cnt (fun j => (cls j : ℕ))) m = ∏ a, ((block cls a).card + 1) := by
  unfold Pr
  rw [← Fin.prod_univ_eq_prod_range (fun b => cnt (fun j => (cls j : ℕ)) b + 1)]
  exact prod_congr rfl (fun a _ => by rw [cnt_block])

theorem Pr_le {m : ℕ} (cls : Fin n → Fin m) :
    ∏ a, ((block cls a).card + 1) ≤ (n + 1) ^ m := by
  refine le_trans (prod_le_prod (g := fun _ => n + 1) (fun _ _ => Nat.zero_le _) (fun a _ => ?_))
    (by simp)
  have : (block cls a).card ≤ n := by simpa using card_le_univ (block cls a)
  exact Nat.succ_le_succ this

theorem valid_ext0 {m : ℕ} (cls : Fin n → Fin m) (y : Fin m → ℕ) (hy : y ∈ profiles cls) :
    Valid (cnt (fun j => (cls j : ℕ))) m (ext0 y) := by
  unfold profiles at hy
  rw [Fintype.mem_piFinset] at hy
  constructor
  · intro a ha
    have := mem_range.mp (hy ⟨a, ha⟩)
    have e : cnt (fun j => (cls j : ℕ)) a = (block cls ⟨a, ha⟩).card := cnt_block cls ⟨a, ha⟩
    rw [ext0, dif_pos ha, e]
    exact Nat.lt_succ_iff.mp this
  · intro a ha
    rw [ext0, dif_neg (Nat.not_lt.mpr ha)]

theorem exists_profile {m : ℕ} (cls : Fin n → Fin m) (z : ℕ → ℕ)
    (hz : Valid (cnt (fun j => (cls j : ℕ))) m z) :
    ∃ y ∈ profiles cls, ext0 y = z := by
  refine ⟨fun a => z a, ?_, ?_⟩
  · unfold profiles
    rw [Fintype.mem_piFinset]
    intro a
    have := hz.1 a a.isLt
    rw [cnt_block] at this
    exact mem_range.mpr (Nat.lt_succ_of_le this)
  · funext a
    unfold ext0
    split
    · rfl
    · next h => rw [hz.2 a (Nat.le_of_not_lt h)]

/-- Specification of the program on the encoded input, for the key `key`. -/
theorem enum_main {m : ℕ} (kc : List OracleInstr) (p c key : Fin n → ℝ)
    (f : Finset (Fin n) → ℝ) (cls : Fin n → Fin m) (M0 : Mem n)
    (hk : KeySpec (f := f) kc key M0) (hm : M0.m = encodeReals c p)
    (him : M0.im = encodeInts m (fun i => (cls i : ℕ))) (hr1 : M0.r 1 = 0) (hw : M0.w = ∅)
    (hq : M0.q = []) :
    Tri f (enumStmt kc) M0 (enumTime n m (∏ a, ((block cls a).card + 1))) (fun M =>
      (∃ x ∈ profiles cls,
        M.w = univ.biUnion (fun a => keyPrefix key (block cls a) (x a)) ∧
        ∀ y ∈ profiles cls,
          netUtilityReal f c (univ.biUnion (fun a => keyPrefix key (block cls a) (y a))) ≤
            netUtilityReal f c M.w) ∧
      M.q.length = ∏ a, ((block cls a).card + 1) ∧
      M.q.toFinset = (profiles cls).image
        (fun y => univ.biUnion (fun a => keyPrefix key (block cls a) (y a)))) := by
  have h := enum_spec c key (fun j => (cls j : ℕ)) m kc M0 hk (fun i => (cls i).isLt)
    (fun i => by rw [hm, encodeReals_cost]) (by rw [him, encodeInts_zero])
    (by rw [him, encodeInts_one]) (fun i => by rw [him, encodeInts_lab])
    (fun z hz => by rw [him, encodeInts_high _ _ _ hz]) hr1 hw hq
  rw [Pr_block] at h
  refine tri_mono h le_rfl ?_
  rintro M ⟨⟨y, hy, hwy, hopt⟩, hlen, hmem⟩
  have key' : ∀ x : Fin m → ℕ, univ.biUnion (fun a => keyPrefix key (block cls a) (x a)) =
      prefSet key (fun j => (cls j : ℕ)) (ext0 x) := fun x => biUnion_keyPrefix key cls x
  obtain ⟨x, hx, ex⟩ := exists_profile cls y hy
  refine ⟨⟨x, hx, by rw [key', ex]; exact hwy, fun z hz => ?_⟩, hlen, ?_⟩
  · rw [key', hwy]
    exact hopt _ (valid_ext0 cls z hz)
  · ext S
    rw [List.mem_toFinset, hmem, mem_image]
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨x', hx', ex'⟩ := exists_profile cls z hz
      exact ⟨x', hx', by rw [key', ex', e]⟩
    · rintro ⟨x', hx', e⟩
      exact ⟨_, valid_ext0 cls x' hx', by rw [← e, key']⟩

/-- A prefix set with the block profile of `S`. -/
theorem prefix_of_set {m : ℕ} (key : Fin n → ℝ) (cls : Fin n → Fin m) (S : Finset (Fin n)) :
    let x := blockProfile cls S
    let T := univ.biUnion (fun a => keyPrefix key (block cls a) (x a))
    x ∈ profiles cls ∧
    (∀ a : ℕ, (part (fun j => (cls j : ℕ)) S a).card =
      (part (fun j => (cls j : ℕ)) T a).card) ∧
    (∀ a, (S ∩ block cls a).card = (T ∩ block cls a).card) ∧
    (∀ i ∈ S \ T, ∀ j ∈ T \ S, (cls i : ℕ) = (cls j : ℕ) → key j ≤ key i) := by
  intro x T
  have hx : x ∈ profiles cls := by
    unfold profiles
    rw [Fintype.mem_piFinset]
    intro a
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_right))
  have hT : T = prefSet key (fun j => (cls j : ℕ)) (ext0 x) := biUnion_keyPrefix key cls x
  have hpartS : ∀ a : Fin m, part (fun j => (cls j : ℕ)) S a = S ∩ block cls a := by
    intro a
    ext i
    simp [part, block, Fin.val_inj]
  have hpartT : ∀ (U : Finset (Fin n)) (a : Fin m),
      part (fun j => (cls j : ℕ)) U a = U ∩ block cls a := by
    intro U a
    ext i
    simp [part, block, Fin.val_inj]
  have hcount : ∀ a : ℕ, (part (fun j => (cls j : ℕ)) S a).card =
      (part (fun j => (cls j : ℕ)) T a).card := by
    intro a
    by_cases ha : a < m
    · have hv := (valid_ext0 cls x hx).1 a ha
      rw [hT, card_part_prefSet _ _ _ _ hv, ext0, dif_pos ha]
      show _ = (S ∩ block cls ⟨a, ha⟩).card
      rw [← hpartS ⟨a, ha⟩]
    · have : ∀ U : Finset (Fin n), part (fun j => (cls j : ℕ)) U a = ∅ := by
        intro U
        unfold part
        rw [filter_eq_empty_iff]
        intro i _ h
        exact ha (h ▸ (cls i).isLt)
      rw [this, this]
  refine ⟨hx, hcount, fun a => ?_, fun i hi j hj hl => ?_⟩
  · rw [← hpartT S a, ← hpartT T a]; exact hcount a
  · have h1 := (mem_sdiff.mp hj).1
    have h2 := (mem_sdiff.mp hi).2
    rw [hT] at h1 h2
    exact prefSet_key_le _ key _ i j h1 h2 hl

end ARGFContract.Dev.RAM
end

section
namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

theorem sep_card (δ : ℝ) (s : Finset ℝ) (h : ∀ a ∈ s, ∀ b ∈ s, a < b → a + δ ≤ b)
    (hs : s.Nonempty) : ∃ a ∈ s, ∃ b ∈ s, δ * ((s.card : ℝ) - 1) ≤ b - a := by
  induction s using Finset.induction_on_max with
  | empty => exact absurd hs (by simp)
  | insert m s hm ih =>
    have hmem : m ∉ s := fun h => lt_irrefl _ (hm m h)
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨m, by simp, m, by simp, by simp⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := ih (fun a ha b hb =>
        h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)) hne
      refine ⟨a, mem_insert_of_mem ha, m, mem_insert_self _ _, ?_⟩
      have := h b (mem_insert_of_mem hb) m (mem_insert_self _ _) (hm b hb)
      rw [card_insert_of_notMem hmem]
      push_cast
      linear_combination hab + this

theorem bucket_bound {n ℓ : ℕ} (c : Fin n → ℝ) (B : Fin n → Fin ℓ) (δ : ℝ) (hδ : 0 < δ)
    (hB : Function.Surjective B) (hsep : IsSeparated c B δ) (hspan : ∀ i j, c i - c j ≤ 1) :
    (ℓ : ℝ) ≤ 1 + 1 / δ := by
  rcases Nat.eq_zero_or_pos ℓ with h | h
  · rw [h, Nat.cast_zero]; positivity
  choose r hr using hB
  have hd : ∀ s t, s ≠ t → δ ≤ |c (r s) - c (r t)| := fun s t hst =>
    hsep _ _ (by rw [hr, hr]; exact hst)
  have hinj : Function.Injective (fun t => c (r t)) := by
    intro s t e
    by_contra hst
    have := hd s t hst
    rw [show c (r s) = c (r t) from e, sub_self, abs_zero] at this
    exact absurd hδ (not_lt.mpr this)
  have hcard : (univ.image (fun t => c (r t))).card = ℓ := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hne : (univ.image (fun t => c (r t))).Nonempty := card_pos.mp (by rw [hcard]; exact h)
  obtain ⟨a, ha, b, hb, hab⟩ := sep_card δ _ (fun a ha b hb hlt => by
    obtain ⟨s, _, rfl⟩ := mem_image.mp ha
    obtain ⟨t, _, rfl⟩ := mem_image.mp hb
    have := hd t s (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt)
    rw [abs_of_pos (sub_pos.mpr hlt)] at this
    linarith only [this]) hne
  obtain ⟨s, _, rfl⟩ := mem_image.mp ha
  obtain ⟨t, _, rfl⟩ := mem_image.mp hb
  rw [hcard] at hab
  have h1 := le_trans hab (hspan (r t) (r s))
  have h2 : (ℓ : ℝ) - 1 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]; linarith only [h1]
  linarith only [h2]

theorem thm3_arith (n ℓ k Kf Dτ P : ℕ) (hl : ℓ ≤ n) (hk : ℓ + 2 ≤ k)
    (hP : P ≤ (n + 1) ^ ℓ) :
    enumTime n ℓ P + P * (Dτ * (n + 1) ^ Kf) ≤ (800 + Dτ) * (n + 2) ^ (k + Kf) := by
  have hpos : 0 < n + 2 := Nat.succ_pos _
  have hmono : ∀ a b, a ≤ b → (n + 2) ^ a ≤ (n + 2) ^ b := fun a b h => Nat.pow_le_pow_right hpos h
  have hP2 : P ≤ (n + 2) ^ ℓ := le_trans hP (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have t1 : (n + 2) ^ 2 ≤ (n + 2) ^ (k + Kf) := hmono _ _ (by omega)
  have t2 : (n + 2) ^ (ℓ + 1) ≤ (n + 2) ^ (k + Kf) := hmono _ _ (by omega)
  have t3 : (n + 2) ^ (ℓ + Kf) ≤ (n + 2) ^ (k + Kf) := hmono _ _ (by omega)
  have hlog := logb n
  have e1 : 300 * (n + 1) * (Nat.log 2 (n + 1) + 2) ≤ 300 * (n + 2) ^ 2 := by
    have := Nat.mul_le_mul (show n + 1 ≤ n + 2 by omega)
      (show Nat.log 2 (n + 1) + 2 ≤ n + 2 by omega)
    rw [Nat.mul_assoc, sq]
    exact Nat.mul_le_mul_left _ this
  have e2 : 100 * (n + 1) ≤ 100 * (n + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (le_trans (Nat.le_succ _) (Nat.le_self_pow two_ne_zero _))
  have e3 : 200 * (ℓ + 1) * (P + 1) ≤ 400 * (n + 2) ^ (ℓ + 1) := by
    have h1 : 1 ≤ (n + 2) ^ ℓ := Nat.one_le_pow _ _ hpos
    have := Nat.mul_le_mul (show ℓ + 1 ≤ n + 2 by omega)
      (show P + 1 ≤ 2 * (n + 2) ^ ℓ by omega)
    have := Nat.mul_le_mul_left 200 this
    rw [Nat.mul_assoc]
    refine this.trans (le_of_eq ?_)
    rw [pow_succ]; ring
  have e4 : P * (Dτ * (n + 1) ^ Kf) ≤ Dτ * (n + 2) ^ (ℓ + Kf) := by
    have := Nat.mul_le_mul hP2 (Nat.mul_le_mul_left Dτ
      (Nat.pow_le_pow_left (show n + 1 ≤ n + 2 by omega) Kf))
    refine this.trans (le_of_eq ?_)
    rw [pow_add]; ring
  have e5 := Nat.mul_le_mul_left Dτ t3
  unfold enumTime
  rw [Nat.add_mul]
  omega

end ARGFContract.Dev.RAM

namespace ARGFContract.Hardness.Supplement
open ARGFContract.Dev.RAM Finset

set_option maxRecDepth 20000 in
theorem chk_theorem_3 :
    ∃ P : OracleProgram, Admissible P ∧ ∃ A : ℕ, ∀ Kf Dτ : ℕ, ∃ C : ℕ,
      ∀ (n ℓ : ℕ) (p c : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (τ : ℕ → ℕ)
        (B : Fin n → Fin ℓ) (ε δ : ℝ),
        ARGFContract.Hardness.IsARGF p f → (∀ i, 0 ≤ c i) →
        (∀ m, τ m ≤ Dτ * (m + 1) ^ Kf) →
        0 ≤ ε → 0 < δ → Function.Surjective B →
        IsCostBucketPartition c B ε → IsSeparated c B δ →
        (∀ i j, c i - c j ≤ 1) →
        RunsWithin P f τ (initState n (encodeReals c p) (encodeInts ℓ (fun i => (B i : ℕ))))
          (C * (n + 2) ^ (⌈(A : ℝ) * (1 + 1 / δ)⌉₊ + Kf))
          (fun S _ _ =>
            (∃ x ∈ profiles B, S = competencyPrefixSet p B x ∧
              ∀ y ∈ profiles B,
                netUtilityReal f c (competencyPrefixSet p B y) ≤ netUtilityReal f c S) ∧
            ∀ Sopt : Finset (Fin n), IsOptimalSet f c Sopt →
              netUtilityReal f c Sopt - ε * Sopt.card ≤ netUtilityReal f c S ∧
              ∀ β : ℝ, 0 < β → β < 1 →
                ε * Sopt.card ≤ β * netUtilityReal f c Sopt →
                (1 - β) * netUtilityReal f c Sopt ≤ netUtilityReal f c S) := by
  refine ⟨progOf (enumStmt compKey), adm_progOf _ (adm_enum _ adm_compKey), 4,
    fun Kf Dτ => ⟨800 + Dτ, ?_⟩⟩
  intro n ℓ p c f τ B ε δ hf _ hτ hε hδ hB hbuck hsep hspan
  have hln : ℓ ≤ n := by simpa using Fintype.card_le_of_surjective B hB
  have hk : ℓ + 2 ≤ ⌈((4 : ℕ) : ℝ) * (1 + 1 / δ)⌉₊ := by
    have h1 := bucket_bound c B δ hδ hB hsep hspan
    have h2 : (0 : ℝ) ≤ 1 / δ := by positivity
    have h3 := Nat.le_ceil (((4 : ℕ) : ℝ) * (1 + 1 / δ))
    have h4 : ((ℓ + 2 : ℕ) : ℝ) ≤ ((⌈((4 : ℕ) : ℝ) * (1 + 1 / δ)⌉₊ : ℕ) : ℝ) := by
      refine le_trans ?_ h3
      push_cast
      linarith only [h1, h2]
    exact_mod_cast h4
  refine runs_of_tri (enumStmt compKey) τ _ _
    (enumTime n ℓ (∏ a, ((block B a).card + 1))) (Dτ * (n + 1) ^ Kf) _ _ (fun S => ?_) ?_
  · have hS : S.card ≤ n := by simpa using card_le_univ S
    exact le_trans (hτ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hS) _))
  refine tri_mono (enum_main compKey p c (fun i => -p i) f B ⟨fun _ => 0, fun _ => 0,
    encodeReals c p, encodeInts ℓ (fun i => (B i : ℕ)), ∅, []⟩
    (compKey_spec p _ (fun i => encodeReals_comp c p i)) rfl rfl rfl rfl rfl) le_rfl ?_
  rintro M ⟨⟨x, hx, hw, hopt⟩, hlen, _⟩
  refine ⟨⟨⟨x, hx, hw, hopt⟩, fun T _ => ?_⟩, ?_⟩
  · have add : netUtilityReal f c T - ε * T.card ≤ netUtilityReal f c M.w := by
      obtain ⟨hy, hcount, _, hkey⟩ := prefix_of_set (fun i => -p i) B T
      refine le_trans ?_ (hopt _ hy)
      set U := univ.biUnion (fun a => competentPrefix p (block B a) (blockProfile B T a)) with hU
      have hfv : f T ≤ f U := by
        refine f_le_of_competent (fun j => (B j : ℕ)) p f hf T U hcount (fun i hi j hj hl => ?_)
        have : -p j ≤ -p i := hkey i hi j hj hl
        linarith only [this]
      have hcost := cost_le_of (fun j => (B j : ℕ)) c ε T U hcount (fun i _ j _ hl => by
        have := hbuck j i (Fin.val_injective hl).symm
        have := (abs_le.mp this).2
        linarith only [this])
      have hsd : ε * ((T \ U).card : ℝ) ≤ ε * T.card :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sdiff_subset) hε
      show netUtilityReal f c T - ε * T.card ≤ netUtilityReal f c U
      unfold netUtilityReal
      linarith only [hfv, hcost, hsd]
    refine ⟨add, fun β _ _ h => le_trans ?_ add⟩
    linear_combination h
  · rw [hlen]
    exact thm3_arith n ℓ _ Kf Dτ _ hln hk (Pr_le B)

end ARGFContract.Hardness.Supplement
end

theorem solution : type_of% @ARGFContract.Hardness.Supplement.chk_theorem_3 :=
  @ARGFContract.Hardness.Supplement.chk_theorem_3
