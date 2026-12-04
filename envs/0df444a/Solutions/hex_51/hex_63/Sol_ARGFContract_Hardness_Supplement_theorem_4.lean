-- Prove2me | solution 1 for ARGFContract.Hardness.Supplement.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:53:27.66541+00:00
-- url     : https://prove2.me/submissions/8fef3669-62be-4603-9175-f133a797335c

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

end Ranks

section Radix
variable (ν : ℕ → ℕ)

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

/-- Key of agent `p[12]` into `r[2]`: its cost. -/
def costKey : List OracleInstr := [.core (.load 2 12)]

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

theorem costKey_spec (c : Fin n → ℝ) (M0 : Mem n) (h : ∀ i : Fin n, M0.m (i.val : ℤ) = c i) :
    KeySpec (f := f) costKey c M0 := by
  refine ⟨by simp [costKey, straight], by simp [costKey], ?_⟩
  intro M i h12 _ _ hm
  have : M.m (i.val : ℤ) = c i := by rw [hm _ (by have := i.isLt; omega), h]
  simp [costKey, execL, exec, h12, this]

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
/-! Theorem 4: the cheapest-prefix program with the factor `U / D`. -/

namespace ARGFContract.Dev.RAM
open ARGFContract.Hardness.Supplement Finset

variable {n : ℕ} {f : Finset (Fin n) → ℝ}

/-! ### Facts about whole-set prefixes -/

theorem keyPrefix_univ (key : Fin n → ℝ) (k : ℕ) :
    keyPrefix key univ k = prefSet key (fun _ => 0) (fun _ => k) := by
  classical
  ext i
  have : (univ.filter (fun j => precedes key j i)).card = rank key (fun _ => 0) i := by
    unfold rank
    exact congrArg card (filter_congr (fun j _ => by simp))
  simp only [keyPrefix, prefSet, mem_filter, mem_univ, true_and]
  rw [← this]

theorem cnt_zero : cnt (fun _ : Fin n => 0) 0 = n := by simp [cnt]

theorem keyPrefix_zero (key : Fin n → ℝ) : keyPrefix key univ 0 = ∅ := by
  rw [keyPrefix_univ, prefSet_zero]

theorem keyPrefix_succ (key : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    ∃ h : k < (sorted key (fun _ => 0)).length,
      keyPrefix key univ (k + 1) =
        insert (sorted key (fun _ => 0))[k] (keyPrefix key univ k) ∧
      (sorted key (fun _ => 0))[k] ∉ keyPrefix key univ k := by
  obtain ⟨h, _, hr⟩ := sorted_block key (fun _ => 0) 0 k (by rw [cnt_zero]; exact hk)
  simp only [start_zero, Nat.zero_add] at h hr
  refine ⟨h, ?_⟩
  rw [keyPrefix_univ, keyPrefix_univ]
  have e : prefSet key (fun _ : Fin n => 0) (fun _ => k + 1) =
      prefSet key (fun _ : Fin n => 0) (Function.update (fun _ => k) 0 (k + 1)) := by
    simp [prefSet]
  rw [e]
  exact prefSet_step key (fun _ => 0) (fun _ => k) _ 0 _ rfl hr (by simp)
    (fun b hb => Function.update_of_ne hb _ _)

theorem card_keyPrefix (key : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    (keyPrefix key univ k).card = k := by
  rw [keyPrefix_univ]
  have := card_part_prefSet (fun _ => 0) key (fun _ => k) 0 (by rw [cnt_zero]; exact hk)
  simpa [part] using this

theorem keyPrefix_le (key : Fin n → ℝ) (k : ℕ) (i j : Fin n) (hj : j ∈ keyPrefix key univ k)
    (hi : i ∉ keyPrefix key univ k) : key j ≤ key i := by
  rw [keyPrefix_univ] at hi hj
  exact prefSet_key_le (fun _ => 0) key _ i j hj hi rfl

/-- The `k` most competent agents have the largest value among `k`-sets, and the `k` cheapest
the smallest cost. -/
theorem top_bottom (p c : Fin n → ℝ) (f : Finset (Fin n) → ℝ)
    (hf : ARGFContract.Hardness.IsARGF p f) (S : Finset (Fin n)) :
    f S ≤ f (topSet p S.card) ∧ ∑ i ∈ bottomSet c S.card, c i ≤ ∑ i ∈ S, c i := by
  have hS : S.card ≤ n := by simpa using card_le_univ S
  have hpart : ∀ key : Fin n → ℝ, ∀ a,
      (part (fun _ => 0) S a).card = (part (fun _ => 0) (keyPrefix key univ S.card) a).card := by
    intro key a
    unfold part
    by_cases h : (0 : ℕ) = a
    · simp [h, card_keyPrefix key _ hS]
    · simp [h]
  constructor
  · refine f_le_of_competent (fun _ => 0) p f hf S _ (hpart _) (fun i hi j hj _ => ?_)
    have := keyPrefix_le (fun i => -p i) S.card i j (mem_sdiff.mp hj).1 (mem_sdiff.mp hi).2
    change -p j ≤ -p i at this
    linarith
  · have := cost_le_of (fun _ => 0) c 0 S (bottomSet c S.card) (hpart _) (fun i hi j hj _ => by
      have := keyPrefix_le c S.card i j (mem_sdiff.mp hj).1 (mem_sdiff.mp hi).2
      linarith)
    linarith

/-! ### Running maximum -/

def mx (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (mx g k) (g (k + 1))

theorem mx_eq_sup (g : ℕ → ℝ) (m : ℕ) (h : (Icc 1 m).Nonempty)
    (hpos : 0 ≤ (Icc 1 m).sup' h g) : mx g m = (Icc 1 m).sup' h g := by
  have up : ∀ k, 1 ≤ k → k ≤ m → g k ≤ mx g m := by
    intro k hk
    induction m with
    | zero => intro; omega
    | succ m ih =>
      intro hkm
      by_cases e : k = m + 1
      · subst e; exact le_max_right _ _
      · have hm : (Icc 1 m).Nonempty := ⟨k, mem_Icc.mpr ⟨hk, by omega⟩⟩
        refine le_trans ?_ (le_max_left _ _)
        clear ih h hpos
        have : ∀ m, k ≤ m → g k ≤ mx g m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases e : k = m + 1
            · subst e; exact le_max_right _ _
            · exact le_trans (ih (by omega)) (le_max_left _ _)
        exact this m (by omega)
  have lo : ∀ k, k ≤ m → mx g k ≤ (Icc 1 m).sup' h g := by
    intro k
    induction k with
    | zero => intro; exact hpos
    | succ k ih =>
      intro hk
      exact max_le (ih (by omega)) (le_sup' g (mem_Icc.mpr ⟨by omega, hk⟩))
  refine le_antisymm (lo m le_rfl) (sup'_le _ _ (fun k hk => ?_))
  exact up k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2

/-! ### The program -/

def copyS : Stmt :=
  .seq (.blk [.core (.pset 16 0)])
    (.whl 16 2 (.blk [.padd 22 5 16, .iload 23 22, .padd 22 7 16, .istore 22 23,
      .core (.pinc 16)]))

def uBody : Stmt :=
  .seq (.blk [.padd 22 7 16, .iload 23 22, .insertAgent 23, .padd 22 5 16, .iload 24 22,
      .core (.load 10 24), .core (.add 9 9 10), .query 11, .core (.sub 12 11 9),
      .core (.sub 13 12 8)])
  (.seq (.ifr 13 (.blk []) (.blk [.core (.add 8 12 1)])) (.blk [.core (.pinc 16)]))

def dBody : Stmt :=
  .seq (.blk [.padd 22 5 16, .iload 24 22, .insertAgent 24, .core (.load 10 24),
      .core (.add 9 9 10), .query 11, .core (.sub 12 11 9), .core (.sub 13 12 14)])
  (.seq (.ifr 13 (.blk []) (.blk [.core (.add 14 12 1), .padd 19 16 1]))
    (.blk [.core (.pinc 16)]))

def buildBody : Stmt := .blk [.padd 22 5 16, .iload 24 22, .insertAgent 24, .core (.pinc 16)]

def thm4Stmt : Stmt :=
  .seq (initStmt compKey) (.seq sortStmt (.seq copyS (.seq (initStmt costKey) (.seq sortStmt
  (.seq (.blk [.core (.pset 16 0), .core (.add 8 1 1), .core (.add 9 1 1)])
  (.seq (.whl 16 2 uBody) (.seq eraseAll
  (.seq (.blk [.core (.pset 16 0), .core (.add 14 1 1), .core (.add 9 1 1), .core (.pset 19 0)])
  (.seq (.whl 16 2 dBody) (.seq eraseAll
  (.seq (.blk [.core (.pset 16 0)]) (.seq (.whl 16 19 buildBody)
    (.blk [.core (.div 0 8 14)])))))))))))))

theorem copyS_spec (M : Mem n) (hC : Consts 0 M) (l : List (Fin n)) (hl : l.length = n)
    (ha : Arr M.im ((n : ℤ) + 2) l) :
    Tri f copyS M (10 * n + 2) (fun M' => Arr M'.im (3 * (n : ℤ) + 2) l ∧ M'.m = M.m ∧
      M'.w = M.w ∧ M'.q = M.q ∧ M'.r = M.r ∧
      (∀ z : ℤ, (z < 3 * n + 2 ∨ 4 * n + 2 ≤ z) → M'.im z = M.im z)) := by
  unfold copyS
  refine tri_bs (T2 := 10 * n + 1) (by simp [straight]) ?_ (by simp; omega)
  set M1 := execL f [.core (.pset 16 0)] M with hM1
  have a16 : M1.p 16 = 0 := by simp [hM1, execL, exec]
  have a1 : ∀ q, q ≠ 16 → M1.p q = M.p q := fun q hq => by
    simp [hM1, execL, exec, Function.update_apply, hq]
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ n ∧ M'.p 16 = t ∧
    (∀ q, q < 16 → M'.p q = M.p q) ∧ M'.m = M.m ∧ M'.w = M.w ∧ M'.q = M.q ∧ M'.r = M.r ∧
    (∀ s (h : s < l.length), s < t → M'.im (3 * (n : ℤ) + 2 + s) = (l[s].val : ℕ)) ∧
    (∀ z : ℤ, (z < 3 * n + 2 ∨ 4 * n + 2 ≤ z) → M'.im z = M.im z))
    (V := fun M' => 10 * (n - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, ep, em, ew, eq, er, ea, ei⟩ hx
    rw [e16, ep 2 (by omega), hC.c2] at hx
    exact ⟨fun s hs => ea s hs (by omega), em, ew, eq, er, ei⟩
  · rintro M' ⟨t, ht, e16, ep, em, ew, eq, er, ea, ei⟩ hx
    rw [e16, ep 2 (by omega), hC.c2] at hx
    have htn : t < n := by omega
    refine ⟨5, tri_blk' (by simp [straight]) (by simp) ?_⟩
    set M2 := execL f [.padd 22 5 16, .iload 23 22, .padd 22 7 16, .istore 22 23,
      .core (.pinc 16)] M' with hM2
    have e7 : M'.p 7 = 3 * n + 2 := by rw [ep 7 (by omega), hC.c7]
    have e5 : M'.p 5 = n + 2 := by rw [ep 5 (by omega), hC.c5]
    have hv : M'.im ((n : ℤ) + 2 + t) = (l[t].val : ℕ) := by
      rw [ei _ (Or.inl (by omega))]; exact ha t (by omega)
    have g16 : M2.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM2, execL, exec, Function.update_apply, e16]
    have gim : M2.im = Function.update M'.im (3 * (n : ℤ) + 2 + t) (l[t].val : ℕ) := by
      simp [hM2, execL, exec, Function.update_apply, e5, e7, e16, hv]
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

/-- The data used by the three loops. -/
structure Data4 (p c : Fin n → ℝ) (M : Mem n) : Prop where
  consts : Consts 0 M
  cost : ∀ i : Fin n, M.m (i.val : ℤ) = c i
  bot : Arr M.im ((n : ℤ) + 2) (sorted c (fun _ => 0))
  top : Arr M.im (3 * (n : ℤ) + 2) (sorted (fun i => -p i) (fun _ => 0))
  r1 : M.r 1 = 0

theorem Data4.congr {p c : Fin n → ℝ} {M M' : Mem n} (h : Data4 p c M)
    (hp : ∀ q, q < 12 → M'.p q = M.p q) (hm : M'.m = M.m) (hi : M'.im = M.im)
    (hr : M'.r 1 = M.r 1) : Data4 p c M' :=
  ⟨h.consts.congr hp, by rw [hm]; exact h.cost, by rw [hi]; exact h.bot,
    by rw [hi]; exact h.top, hr.trans h.r1⟩

noncomputable def uVal (p c : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (k : ℕ) : ℝ :=
  f (topSet p k) - ∑ i ∈ bottomSet c k, c i

noncomputable def dVal (c : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (k : ℕ) : ℝ :=
  netUtilityReal f c (bottomSet c k)

theorem uLoop (p c : Fin n → ℝ) (M : Mem n) (hd : Data4 p c M) (h16 : M.p 16 = 0)
    (hw : M.w = ∅) (h8 : M.r 8 = 0) (h9 : M.r 9 = 0) :
    Tri f (.whl 16 2 uBody) M (20 * n + 1) (fun M' => Data4 p c M' ∧
      M'.r 8 = mx (uVal p c f) n ∧ M'.q.length = M.q.length + n) := by
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ n ∧ M'.p 16 = t ∧ Data4 p c M' ∧
      M'.w = topSet p t ∧ M'.r 9 = ∑ i ∈ bottomSet c t, c i ∧ M'.r 8 = mx (uVal p c f) t ∧
      M'.q.length = M.q.length + t)
    (V := fun M' => 20 * (n - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, hd', ew, e9, e8, eq⟩ hx
    rw [e16, hd'.consts.c2] at hx
    have : t = n := by omega
    subst this
    exact ⟨hd', e8, eq⟩
  · rintro M' ⟨t, ht, e16, hd', ew, e9, e8, eq⟩ hx
    rw [e16, hd'.consts.c2] at hx
    have htn : t < n := by omega
    obtain ⟨ht1, htop, htop'⟩ := keyPrefix_succ (fun i => -p i) t htn
    obtain ⟨ht2, hbot, hbot'⟩ := keyPrefix_succ c t htn
    obtain ⟨a, ha⟩ : ∃ a, a = (sorted (fun i => -p i) (fun _ => 0))[t] := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (sorted c (fun _ => 0))[t] := ⟨_, rfl⟩
    rw [← ha] at htop htop'
    rw [← hb] at hbot hbot'
    have va : M'.im (3 * (n : ℤ) + 2 + t) = (a.val : ℤ) := by rw [ha]; exact hd'.top t ht1
    have vb : M'.im ((n : ℤ) + 2 + t) = (b.val : ℤ) := by rw [hb]; exact hd'.bot t ht2
    refine ⟨16, ?_⟩
    unfold uBody
    refine tri_bs (T2 := 6) (by simp [straight]) ?_ (by simp)
    set M2 := execL f [.padd 22 7 16, .iload 23 22, .insertAgent 23, .padd 22 5 16,
      .iload 24 22, .core (.load 10 24), .core (.add 9 9 10), .query 11, .core (.sub 12 11 9),
      .core (.sub 13 12 8)] M' with hM2
    have e7 := hd'.consts.c7
    have e5 := hd'.consts.c5
    have gw : M2.w = topSet p (t + 1) := by
      rw [show topSet p (t + 1) = insert a (topSet p t) from htop, ← ew]
      simp [hM2, execL, exec, Function.update_apply, e7, e5, e16, va, vb, agentAt_val]
    have g9 : M2.r 9 = ∑ i ∈ bottomSet c (t + 1), c i := by
      rw [show bottomSet c (t + 1) = insert b (bottomSet c t) from hbot,
        sum_insert (show b ∉ bottomSet c t from hbot'), add_comm, ← e9]
      simp [hM2, execL, exec, Function.update_apply, e7, e5, e16, va, vb, agentAt_val, hd'.cost]
    have g11 : M2.r 11 = f M2.w := by
      simp [hM2, execL, exec, Function.update_apply, e7, e5, e16, va, vb, agentAt_val]
    have g12 : M2.r 12 = uVal p c f (t + 1) := by
      have : M2.r 12 = M2.r 11 - M2.r 9 := by
        simp [hM2, execL, exec, Function.update_apply, e7, e5, e16, va, vb, agentAt_val]
      rw [this, g11, g9, gw]; rfl
    have g13 : M2.r 13 = M2.r 12 - M2.r 8 := by
      simp [hM2, execL, exec, Function.update_apply, e7, e5, e16, va, vb, agentAt_val]
    have g8 : M2.r 8 = mx (uVal p c f) t := by
      rw [← e8]
      simp [hM2, execL, exec, Function.update_apply, e7, e5, e16, va, vb, agentAt_val]
    have g1 : M2.r 1 = M'.r 1 := by
      simp [hM2, execL, exec, Function.update_apply, e7, e5, e16, va, vb, agentAt_val]
    have gq : M2.q.length = M.q.length + (t + 1) := by
      have : M2.q.length = M'.q.length + 1 := by
        simp [hM2, execL, exec, Function.update_apply, e7, e5, e16, va, vb, agentAt_val]
      omega
    have gm : M2.m = M'.m := by
      simp [hM2, execL, exec, e7, e5, e16, va, vb, agentAt_val, Function.update_apply]
    have gim : M2.im = M'.im := by
      simp [hM2, execL, exec, e7, e5, e16, va, vb, agentAt_val, Function.update_apply]
    have gp : ∀ q, q < 22 → M2.p q = M'.p q := fun q hq => by
      simp [hM2, execL, exec, e7, e5, e16, va, vb, agentAt_val, Function.update_apply,
        show q ≠ 22 by omega, show q ≠ 23 by omega, show q ≠ 24 by omega]
    refine tri_seq' (T1 := 3) (T2 := 1) (P := fun M3 => M3.r 8 = mx (uVal p c f) (t + 1) ∧
      M3.r 9 = M2.r 9 ∧ M3.r 1 = M2.r 1 ∧ M3.p = M2.p ∧ M3.m = M2.m ∧ M3.im = M2.im ∧
      M3.w = M2.w ∧ M3.q = M2.q) ?_ ?_ (by omega)
    · refine tri_mono (tri_ifr (T := 1) ?_ ?_) (by omega) (fun _ h => h)
      · intro h
        refine tri_blk' (by simp) (by simp) ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        show M2.r 8 = max (mx (uVal p c f) t) (uVal p c f (t + 1))
        rw [g13, g12, g8] at h
        rw [g8, max_eq_left (by linarith)]
      · intro h
        refine tri_blk' (by simp [straight]) (by simp) ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
        · show _ = max (mx (uVal p c f) t) (uVal p c f (t + 1))
          rw [g13, g12, g8] at h
          rw [max_eq_right (by linarith)]
          simp [execL, exec, g12, g1, hd'.r1]
        · simp [execL, exec]
        · simp [execL, exec]
    rintro M3 ⟨k8, k9, k1, kp, km, kim, kw, kq⟩
    refine tri_blk' (by simp [straight]) (by simp) ?_
    set M4 := execL f [.core (.pinc 16)] M3 with hM4
    have l16 : M4.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM4, execL, exec, kp, gp 16 (by omega), e16]
    have lp : ∀ q, q < 12 → M4.p q = M'.p q := fun q hq => by
      rw [← gp q (by omega), ← kp]
      simp [hM4, execL, exec, Function.update_apply, show q ≠ 16 by omega]
    have hd4 : Data4 p c M4 := hd'.congr lp (km.trans gm) (kim.trans gim) (k1.trans g1)
    refine ⟨⟨t + 1, htn, l16, hd4, kw.trans gw, k9.trans g9, k8, ?_⟩, ?_⟩
    · show M3.q.length = _
      rw [kq, gq]
    · simp only [l16, e16, Int.toNat_natCast]; omega
  · refine ⟨0, by omega, h16, hd, ?_, ?_, h8, rfl⟩
    · rw [hw]; exact (keyPrefix_zero _).symm
    · rw [h9, show bottomSet c 0 = ∅ from keyPrefix_zero c, sum_empty]
  · simp only [h16, Int.toNat_zero]; omega

theorem dLoop (p c : Fin n → ℝ) (M : Mem n) (hd : Data4 p c M) (h16 : M.p 16 = 0)
    (hw : M.w = ∅) (h14 : M.r 14 = 0) (h9 : M.r 9 = 0) (h19 : M.p 19 = 0) :
    Tri f (.whl 16 2 dBody) M (20 * n + 1) (fun M' => Data4 p c M' ∧
      M'.r 14 = mx (dVal c f) n ∧ M'.r 8 = M.r 8 ∧ M'.q.length = M.q.length + n ∧
      ∃ bk : ℕ, bk ≤ n ∧ M'.p 19 = bk ∧
        (bk = 0 ∧ M'.r 14 = 0 ∨ 1 ≤ bk ∧ dVal c f bk = M'.r 14)) := by
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ n ∧ M'.p 16 = t ∧ Data4 p c M' ∧
      M'.w = bottomSet c t ∧ M'.r 9 = ∑ i ∈ bottomSet c t, c i ∧ M'.r 14 = mx (dVal c f) t ∧
      M'.r 8 = M.r 8 ∧ M'.q.length = M.q.length + t ∧
      ∃ bk : ℕ, bk ≤ t ∧ M'.p 19 = bk ∧
        (bk = 0 ∧ M'.r 14 = 0 ∨ 1 ≤ bk ∧ dVal c f bk = M'.r 14))
    (V := fun M' => 20 * (n - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, hd', ew, e9, e14, e8, eq, hbk⟩ hx
    rw [e16, hd'.consts.c2] at hx
    have : t = n := by omega
    subst this
    exact ⟨hd', e14, e8, eq, hbk⟩
  · rintro M' ⟨t, ht, e16, hd', ew, e9, e14, e8, eq, bk, hbk, e19, hb19⟩ hx
    rw [e16, hd'.consts.c2] at hx
    have htn : t < n := by omega
    obtain ⟨ht2, hbot, hbot'⟩ := keyPrefix_succ c t htn
    obtain ⟨b, hb⟩ : ∃ b, b = (sorted c (fun _ => 0))[t] := ⟨_, rfl⟩
    rw [← hb] at hbot hbot'
    have vb : M'.im ((n : ℤ) + 2 + t) = (b.val : ℤ) := by rw [hb]; exact hd'.bot t ht2
    refine ⟨15, ?_⟩
    unfold dBody
    refine tri_bs (T2 := 7) (by simp [straight]) ?_ (by simp)
    set M2 := execL f [.padd 22 5 16, .iload 24 22, .insertAgent 24, .core (.load 10 24),
      .core (.add 9 9 10), .query 11, .core (.sub 12 11 9), .core (.sub 13 12 14)] M' with hM2
    have e5 := hd'.consts.c5
    have gw : M2.w = bottomSet c (t + 1) := by
      rw [show bottomSet c (t + 1) = insert b (bottomSet c t) from hbot, ← ew]
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
    have g9 : M2.r 9 = ∑ i ∈ bottomSet c (t + 1), c i := by
      rw [show bottomSet c (t + 1) = insert b (bottomSet c t) from hbot,
        sum_insert (show b ∉ bottomSet c t from hbot'), add_comm, ← e9]
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val, hd'.cost]
    have g11 : M2.r 11 = f M2.w := by
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
    have g12 : M2.r 12 = dVal c f (t + 1) := by
      have : M2.r 12 = M2.r 11 - M2.r 9 := by
        simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
      rw [this, g11, g9, gw]; rfl
    have g13 : M2.r 13 = M2.r 12 - M2.r 14 := by
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
    have g14 : M2.r 14 = mx (dVal c f) t := by
      rw [← e14]
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
    have g8 : M2.r 8 = M'.r 8 := by
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
    have g1 : M2.r 1 = M'.r 1 := by
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
    have gq : M2.q.length = M.q.length + (t + 1) := by
      have : M2.q.length = M'.q.length + 1 := by
        simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
      omega
    have gm : M2.m = M'.m := by
      simp [hM2, execL, exec, e5, e16, vb, agentAt_val, Function.update_apply]
    have gim : M2.im = M'.im := by
      simp [hM2, execL, exec, e5, e16, vb, agentAt_val, Function.update_apply]
    have gp : ∀ q, q < 22 → M2.p q = M'.p q := fun q hq => by
      simp [hM2, execL, exec, e5, e16, vb, agentAt_val, Function.update_apply,
        show q ≠ 22 by omega, show q ≠ 24 by omega]
    refine tri_seq' (T1 := 4) (T2 := 1) (P := fun M3 => M3.r 14 = mx (dVal c f) (t + 1) ∧
      M3.r 9 = M2.r 9 ∧ M3.r 8 = M2.r 8 ∧ M3.r 1 = M2.r 1 ∧ (∀ q, q ≠ 19 → M3.p q = M2.p q) ∧
      M3.m = M2.m ∧ M3.im = M2.im ∧ M3.w = M2.w ∧ M3.q = M2.q ∧
      ∃ bk : ℕ, bk ≤ t + 1 ∧ M3.p 19 = bk ∧
        (bk = 0 ∧ M3.r 14 = 0 ∨ 1 ≤ bk ∧ dVal c f bk = M3.r 14)) ?_ ?_ (by omega)
    · refine tri_mono (tri_ifr (T := 2) ?_ ?_) (by omega) (fun _ h => h)
      · intro h
        rw [g13, g12, g14] at h
        have hm : M2.r 14 = mx (dVal c f) (t + 1) := by
          show M2.r 14 = max (mx (dVal c f) t) (dVal c f (t + 1))
          rw [g14, max_eq_left (by linarith)]
        refine tri_blk' (by simp) (by simp) ⟨hm, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl,
          bk, by omega, by show M2.p 19 = _; rw [gp 19 (by omega), e19], ?_⟩
        show bk = 0 ∧ M2.r 14 = 0 ∨ 1 ≤ bk ∧ dVal c f bk = M2.r 14
        rw [g14, ← e14]
        exact hb19
      · intro h
        rw [g13, g12, g14] at h
        refine tri_blk' (by simp [straight]) (by simp) ?_
        set M3 := execL f [.core (.add 14 12 1), .padd 19 16 1] M2 with hM3
        have k14 : M3.r 14 = dVal c f (t + 1) := by
          simp [hM3, execL, exec, g12, g1, hd'.r1]
        have k19 : M3.p 19 = ((t + 1 : ℕ) : ℤ) := by
          simp [hM3, execL, exec, gp 16 (by omega), gp 1 (by omega), e16, hd'.consts.c1]
        refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, t + 1, le_rfl, k19,
          Or.inr ⟨by omega, k14.symm⟩⟩
        · show _ = max (mx (dVal c f) t) (dVal c f (t + 1))
          rw [k14, max_eq_right (by linarith)]
        · simp [hM3, execL, exec]
        · simp [hM3, execL, exec]
        · simp [hM3, execL, exec]
        · intro q hq; simp [hM3, execL, exec, Function.update_apply, hq]
    rintro M3 ⟨k14, k9, k8, k1, kp, km, kim, kw, kq, bk', hbk', k19, hb'⟩
    refine tri_blk' (by simp [straight]) (by simp) ?_
    set M4 := execL f [.core (.pinc 16)] M3 with hM4
    have l16 : M4.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM4, execL, exec, kp 16 (by omega), gp 16 (by omega), e16]
    have lp : ∀ q, q ≠ 16 → M4.p q = M3.p q := fun q hq => by
      simp [hM4, execL, exec, Function.update_apply, hq]
    have hd4 : Data4 p c M4 := hd'.congr (fun q hq => by
        rw [lp q (by omega), kp q (by omega), gp q (by omega)])
      (km.trans gm) (kim.trans gim) (k1.trans g1)
    refine ⟨⟨t + 1, htn, l16, hd4, kw.trans gw, k9.trans g9, k14, k8.trans (g8.trans e8), ?_,
      bk', hbk', by rw [lp 19 (by omega), k19], hb'⟩, ?_⟩
    · show M3.q.length = _
      rw [kq, gq]
    · simp only [l16, e16, Int.toNat_natCast]; omega
  · refine ⟨0, by omega, h16, hd, ?_, ?_, h14, rfl, rfl, 0, le_rfl, h19, Or.inl ⟨rfl, h14⟩⟩
    · rw [hw]; exact (keyPrefix_zero _).symm
    · rw [h9, show bottomSet c 0 = ∅ from keyPrefix_zero c, sum_empty]
  · simp only [h16, Int.toNat_zero]; omega

theorem buildLoop (p c : Fin n → ℝ) (M : Mem n) (hd : Data4 p c M) (h16 : M.p 16 = 0)
    (hw : M.w = ∅) (bk : ℕ) (hbk : bk ≤ n) (h19 : M.p 19 = bk) :
    Tri f (.whl 16 19 buildBody) M (10 * n + 1) (fun M' =>
      M'.w = bottomSet c bk ∧ M'.r = M.r ∧ M'.q = M.q) := by
  refine tri_mono (tri_whl (I := fun M' => ∃ t : ℕ, t ≤ bk ∧ M'.p 16 = t ∧ Data4 p c M' ∧
      M'.p 19 = bk ∧ M'.w = bottomSet c t ∧ M'.r = M.r ∧ M'.q = M.q)
    (V := fun M' => 10 * (bk - (M'.p 16).toNat)) ?_ ?_ ?_) ?_ (fun _ h => h)
  · rintro M' ⟨t, ht, e16, hd', e19, ew, er, eq⟩ hx
    rw [e16, e19] at hx
    have : t = bk := by omega
    subst this
    exact ⟨ew, er, eq⟩
  · rintro M' ⟨t, ht, e16, hd', e19, ew, er, eq⟩ hx
    rw [e16, e19] at hx
    have htn : t < n := by omega
    obtain ⟨ht2, hbot, hbot'⟩ := keyPrefix_succ c t htn
    obtain ⟨b, hb⟩ : ∃ b, b = (sorted c (fun _ => 0))[t] := ⟨_, rfl⟩
    rw [← hb] at hbot hbot'
    have vb : M'.im ((n : ℤ) + 2 + t) = (b.val : ℤ) := by rw [hb]; exact hd'.bot t ht2
    refine ⟨4, ?_⟩
    unfold buildBody
    refine tri_blk' (by simp [straight]) (by simp) ?_
    set M2 := execL f [.padd 22 5 16, .iload 24 22, .insertAgent 24, .core (.pinc 16)] M' with hM2
    have e5 := hd'.consts.c5
    have gw : M2.w = bottomSet c (t + 1) := by
      rw [show bottomSet c (t + 1) = insert b (bottomSet c t) from hbot, ← ew]
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
    have g16 : M2.p 16 = ((t + 1 : ℕ) : ℤ) := by
      simp [hM2, execL, exec, Function.update_apply, e5, e16, vb, agentAt_val]
    have gp : ∀ q, q < 22 → q ≠ 16 → M2.p q = M'.p q := fun q hq hq' => by
      simp [hM2, execL, exec, e5, e16, vb, agentAt_val, Function.update_apply, hq',
        show q ≠ 22 by omega, show q ≠ 24 by omega]
    have gr : M2.r = M'.r := by
      simp [hM2, execL, exec, e5, e16, vb, agentAt_val, Function.update_apply]
    have gq : M2.q = M'.q := by
      simp [hM2, execL, exec, e5, e16, vb, agentAt_val, Function.update_apply]
    have gm : M2.m = M'.m := by
      simp [hM2, execL, exec, e5, e16, vb, agentAt_val, Function.update_apply]
    have gim : M2.im = M'.im := by
      simp [hM2, execL, exec, e5, e16, vb, agentAt_val, Function.update_apply]
    refine ⟨⟨t + 1, by omega, g16, hd'.congr (fun q hq => gp q (by omega) (by omega)) gm gim
      (by rw [gr]), by rw [gp 19 (by omega) (by omega), e19], gw, gr.trans er, gq.trans eq⟩, ?_⟩
    simp only [g16, e16, Int.toNat_natCast]; omega
  · refine ⟨0, Nat.zero_le _, h16, hd, h19, ?_, rfl, rfl⟩
    rw [hw]; exact (keyPrefix_zero _).symm
  · simp only [h16, Int.toNat_zero]; omega

end ARGFContract.Dev.RAM
end

section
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

set_option maxRecDepth 20000 in
theorem thm4_tri (p c : Fin n → ℝ) (M : Mem n)
    (hm : M.m = encodeReals c p) (him : M.im = encodeInts (n := n) 0 (fun _ => 0))
    (hr : M.r 1 = 0) (hw : M.w = ∅) (hq : M.q = []) :
    Tri f thm4Stmt M (1000 * (n + 1) * (n + 3)) (fun M' =>
      M'.r 0 = mx (uVal p c f) n / mx (dVal c f) n ∧ M'.q.length = 2 * n ∧
      ∃ bk : ℕ, bk ≤ n ∧ M'.w = bottomSet c bk ∧
        (bk = 0 ∧ mx (dVal c f) n = 0 ∨ 1 ≤ bk ∧ dVal c f bk = mx (dVal c f) n)) := by
  have hlog := logb n
  have hsortT : 200 * (n + 1) * (Nat.log 2 (n + 1) + 2) ≤ 200 * ((n + 1) * (n + 3)) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by clear * - hlog; omega))
  have hX : 3 * n + 3 ≤ (n + 1) * (n + 3) := by
    have := Nat.mul_le_mul_left (n + 1) (show 3 ≤ n + 3 by clear * - ; omega)
    clear * - this; omega
  have e1000 : 1000 * (n + 1) * (n + 3) = 1000 * ((n + 1) * (n + 3)) := Nat.mul_assoc _ _ _
  rw [e1000]
  obtain ⟨X, hXd⟩ : ∃ X, X = (n + 1) * (n + 3) := ⟨_, rfl⟩
  rw [← hXd] at hsortT hX ⊢
  clear hXd e1000 hlog
  set key1 : Fin n → ℝ := fun i => -p i with hkey1
  have hn0 : M.im 0 = n := by rw [him, encodeInts_zero]
  have hK0 : M.im 1 = ((0 : ℕ) : ℤ) := by rw [him, encodeInts_one]
  have hlab0 : ∀ i : Fin n, M.im (2 + (i.val : ℤ)) = 0 := fun i => by
    rw [him, encodeInts_lab]; rfl
  unfold thm4Stmt
  refine tri_seq' (T1 := 20 * n + 20) (T2 := 800 * X)
    (init_spec 0 compKey key1 M
      (compKey_spec p M (fun i => by rw [hm, encodeReals_comp])) hn0 hK0 hr) ?_ (by clear * - hX; omega)
  rintro M1 ⟨hL1, m1, w1, q1, r01, r11, im1⟩
  have cd1 : CmpData key1 (fun _ => 0) 0 M1 := ⟨hL1.consts, hL1.keys, fun i => by
    rw [im1 _ (Or.inl (by have := i.isLt; omega)), hlab0]; rfl⟩
  refine tri_seq' (T1 := 200 * X) (T2 := 500 * X)
    (tri_mono (sort_spec key1 (fun _ => 0) 0 M1 cd1 hL1.arr) hsortT (fun _ h => h)) ?_
    (by clear * - hX; omega)
  rintro M2 ⟨s2, cd2, top2⟩
  refine tri_seq' (T1 := 10 * n + 2) (T2 := 400 * X)
    (copyS_spec M2 cd2.consts (sorted key1 (fun _ => 0)) (sorted_length _ _) top2) ?_
    (by clear * - hX; omega)
  rintro M3 ⟨top3, m3, w3, q3, r3, im3⟩
  have n3 : M3.im 0 = n := by
    rw [im3 _ (Or.inl (by omega)), s2.him _ (Or.inl (by omega)), im1 _ (Or.inl (by omega)), hn0]
  have K3 : M3.im 1 = ((0 : ℕ) : ℤ) := by
    rw [im3 _ (Or.inl (by omega)), s2.him _ (Or.inl (by omega)), im1 _ (Or.inl (by omega)), hK0]
  have r13 : M3.r 1 = 0 := by rw [r3, s2.hr1, r11]
  have mc : ∀ z : ℤ, z < 2 * n → M3.m z = M.m z := fun z hz => by
    rw [m3, s2.hm z hz, m1 z hz]
  have cost3 : ∀ i : Fin n, M3.m (i.val : ℤ) = c i := fun i => by
    rw [mc _ (by have := i.isLt; omega), hm, encodeReals_cost]
  refine tri_seq' (T1 := 20 * n + 20) (T2 := 370 * X)
    (init_spec 0 costKey c M3 (costKey_spec c M3 cost3) n3 K3 r13) ?_ (by clear * - hX; omega)
  rintro M4 ⟨hL4, m4, w4, q4, r04, r14, im4⟩
  have cd4 : CmpData c (fun _ => 0) 0 M4 := ⟨hL4.consts, hL4.keys, fun i => by
    have := i.isLt
    rw [im4 _ (Or.inl (by omega)), im3 _ (Or.inl (by omega)), s2.him _ (Or.inl (by omega)),
      im1 _ (Or.inl (by omega)), hlab0]; rfl⟩
  refine tri_seq' (T1 := 200 * X) (T2 := 150 * X)
    (tri_mono (sort_spec c (fun _ => 0) 0 M4 cd4 hL4.arr) hsortT (fun _ h => h)) ?_
    (by clear * - hX; omega)
  rintro M5 ⟨s5, cd5, bot5⟩
  have hd5 : Data4 p c M5 := by
    refine ⟨cd5.consts, fun i => ?_, bot5, fun t ht => ?_, by rw [s5.hr1, r14]⟩
    · rw [s5.hm _ (by have := i.isLt; omega), m4 _ (by have := i.isLt; omega), cost3]
    · rw [s5.him _ (Or.inr (by omega)), im4 _ (Or.inr (by omega))]
      exact top3 t ht
  have w5 : M5.w = ∅ := by rw [s5.hw, w4, w3, s2.hw, w1, hw]
  have q5 : M5.q = [] := by rw [s5.hq, q4, q3, s2.hq, q1, hq]
  have hmain : 90 * n + 40 ≤ 150 * X := by clear * - hX; omega
  refine tri_mono (T := 90 * n + 40) ?_ hmain (fun _ h => h)
  refine tri_bs (T2 := 90 * n + 37) (by simp [straight]) ?_ (by simp; omega)
  set M6 := execL f [.core (.pset 16 0), .core (.add 8 1 1), .core (.add 9 1 1)] M5 with hM6
  have p6 : ∀ q, q ≠ 16 → M6.p q = M5.p q := fun q hq => by
    simp [hM6, execL, exec, Function.update_apply, hq]
  have hd6 : Data4 p c M6 := hd5.congr (fun q hq => p6 q (by omega)) rfl rfl
    (by simp [hM6, execL, exec])
  have w6 : M6.w = ∅ := w5
  have q6 : M6.q = [] := q5
  refine tri_seq' (T1 := 20 * n + 1) (T2 := 70 * n + 36)
    (uLoop p c M6 hd6 (by simp [hM6, execL, exec]) w6 (by simp [hM6, execL, exec, hd5.r1])
      (by simp [hM6, execL, exec, hd5.r1])) ?_ (by clear * - ; omega)
  rintro M7 ⟨hd7, u7, q7⟩
  refine tri_seq' (T1 := 4 * n + 2) (T2 := 66 * n + 34) (eraseAll_spec M7 hd7.consts.c2) ?_
    (by clear * - ; omega)
  rintro M8 ⟨w8, r8, m8, im8, q8, p8⟩
  have hd8 : Data4 p c M8 := hd7.congr (fun q hq => p8 q (by omega)) m8 im8 (by rw [r8])
  refine tri_bs (T2 := 66 * n + 30) (by simp [straight]) ?_
    (by simp only [List.length_cons, List.length_nil]; clear * - ; omega)
  set M9 := execL f [.core (.pset 16 0), .core (.add 14 1 1), .core (.add 9 1 1),
    .core (.pset 19 0)] M8 with hM9
  have p9 : ∀ q, q ≠ 16 → q ≠ 19 → M9.p q = M8.p q := fun q hq hq' => by
    simp [hM9, execL, exec, Function.update_apply, hq, hq']
  have hd9 : Data4 p c M9 := hd8.congr (fun q hq => p9 q (by omega) (by omega)) rfl rfl
    (by simp [hM9, execL, exec])
  have u9 : M9.r 8 = mx (uVal p c f) n := by
    rw [← u7, ← r8]; simp [hM9, execL, exec]
  refine tri_seq' (T1 := 20 * n + 1) (T2 := 46 * n + 28)
    (dLoop p c M9 hd9 (by simp [hM9, execL, exec]) w8 (by simp [hM9, execL, exec, hd8.r1])
      (by simp [hM9, execL, exec, hd8.r1]) (by simp [hM9, execL, exec])) ?_ (by clear * - ; omega)
  rintro M10 ⟨hd10, d10, u10, q10, bk, hbk, e19, hb⟩
  refine tri_seq' (T1 := 4 * n + 2) (T2 := 42 * n + 26) (eraseAll_spec M10 hd10.consts.c2) ?_
    (by clear * - ; omega)
  rintro M11 ⟨w11, r11', m11, im11, q11, p11⟩
  have hd11 : Data4 p c M11 := hd10.congr (fun q hq => p11 q (by omega)) m11 im11 (by rw [r11'])
  refine tri_bs (T2 := 10 * n + 3) (by simp [straight]) ?_ (by simp; omega)
  set M12 := execL f [.core (.pset 16 0)] M11 with hM12
  have p12 : ∀ q, q ≠ 16 → M12.p q = M11.p q := fun q hq => by
    simp [hM12, execL, exec, Function.update_apply, hq]
  have hd12 : Data4 p c M12 := hd11.congr (fun q hq => p12 q (by omega)) rfl rfl rfl
  have e19' : M12.p 19 = bk := by rw [p12 19 (by clear * - ; omega), p11 19 (by clear * - ; omega), e19]
  refine tri_seq' (T1 := 10 * n + 1) (T2 := 1)
    (buildLoop p c M12 hd12 (by simp [hM12, execL, exec]) w11 bk hbk e19') ?_ (by clear * - ; omega)
  rintro M13 ⟨w13, r13', q13⟩
  refine tri_blk' (by simp [straight]) (by simp) ?_
  have er : M13.r = M11.r := r13'.trans rfl
  refine ⟨?_, ?_, bk, hbk, w13, ?_⟩
  · have h8 : M13.r 8 = mx (uVal p c f) n := by rw [er, r11', u10, u9]
    have h14 : M13.r 14 = mx (dVal c f) n := by rw [er, r11', d10]
    simp [execL, exec, h8, h14]
  · show M13.q.length = _
    have : M12.q = M10.q := q11
    have q9 : M9.q.length = M7.q.length := by
      show M8.q.length = _; rw [q8]
    rw [q13, this, q10, q9, q7, q6]
    simp; omega
  · rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, d10 ▸ h2⟩
    · exact Or.inr ⟨h1, d10 ▸ h2⟩

theorem thm4_arith (n Kf Dτ : ℕ) :
    1000 * (n + 1) * (n + 3) + 2 * n * (Dτ * (n + 1) ^ Kf) ≤
      (3000 + 2 * Dτ) * (n + 1) ^ (2 + Kf) := by
  rw [pow_add]
  have h4 : 1 ≤ (n + 1) ^ Kf := Nat.one_le_pow _ _ (Nat.succ_pos _)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ Kf := ⟨_, rfl⟩
  rw [← hY] at h4 ⊢
  have h1 : 1000 * (n + 1) * (n + 3) ≤ 3000 * (n + 1) ^ 2 * Y := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ h4)
    have := Nat.mul_le_mul_left (1000 * (n + 1)) (show n + 3 ≤ 3 * (n + 1) by omega)
    refine this.trans (le_of_eq ?_)
    ring
  have h2 : 2 * n * (Dτ * Y) ≤ 2 * Dτ * ((n + 1) ^ 2 * Y) := by
    have h3 : n ≤ (n + 1) ^ 2 := le_trans (Nat.le_succ n) (Nat.le_self_pow two_ne_zero _)
    have := Nat.mul_le_mul_right (2 * Dτ * Y) h3
    calc 2 * n * (Dτ * Y) = n * (2 * Dτ * Y) := by ring
      _ ≤ (n + 1) ^ 2 * (2 * Dτ * Y) := this
      _ = _ := by ring
  calc _ ≤ 3000 * (n + 1) ^ 2 * Y + 2 * Dτ * ((n + 1) ^ 2 * Y) := Nat.add_le_add h1 h2
    _ = _ := by ring

end ARGFContract.Dev.RAM

namespace ARGFContract.Hardness.Supplement
open ARGFContract.Dev.RAM Finset

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem chk_theorem_4 :
    ∃ P : OracleProgram, Admissible P ∧ ∃ d : ℕ, ∀ Kf Dτ : ℕ, ∃ C : ℕ,
      ∀ (n : ℕ) (hn : 0 < n) (p c : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (τ : ℕ → ℕ),
        ARGFContract.Hardness.IsARGF p f → (∀ i, 0 ≤ c i) →
        (∀ m, τ m ≤ Dτ * (m + 1) ^ Kf) →
        0 < minCostCandidateValue hn f c →
        RunsWithin P f τ (initState n (encodeReals c p) (encodeInts (n := n) 0 (fun _ => 0)))
          (C * (n + 1) ^ (d + Kf))
          (fun S a _ =>
            (∃ k ∈ Icc 1 n, S = bottomSet c k) ∧
            netUtilityReal f c S = minCostCandidateValue hn f c ∧
            a = alphaGamma hn f p c ∧ 1 ≤ a ∧
            ∀ α : ℝ, alphaGamma hn f p c ≤ α →
              maxNetUtilityReal f c ≤ α * netUtilityReal f c S) := by
  refine ⟨progOf thm4Stmt, adm_progOf _ ?_, 2, fun Kf Dτ => ⟨3000 + 2 * Dτ, ?_⟩⟩
  · simp [thm4Stmt, initStmt, setupCode, compKey, costKey, keyBody, sortStmt, pairStmt,
      boundsStmt, mergeBody, takeFrom, cmpStmt, copyStmt, copyS, uBody, dBody, buildBody,
      eraseAll, Stmt.Adm, Admissible]
  intro n hn p c f τ hf hc hτ hD
  refine runs_of_tri thm4Stmt τ _ _ (1000 * (n + 1) * (n + 3)) (Dτ * (n + 1) ^ Kf) _ _
    (fun S => ?_) ?_
  · have hS : S.card ≤ n := by simpa using card_le_univ S
    exact le_trans (hτ _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  refine tri_mono (thm4_tri p c ⟨fun _ => 0, fun _ => 0, encodeReals c p,
    encodeInts (n := n) 0 (fun _ => 0), ∅, []⟩ rfl rfl rfl rfl rfl) le_rfl ?_
  rintro M ⟨h0, hlen, bk, hbk, hw, hb⟩
  -- identify the running maxima with `D` and `U`
  have hDsup : (Icc 1 n).sup' (Icc_one_nonempty hn) (dVal c f) = minCostCandidateValue hn f c :=
    rfl
  have hUsup : (Icc 1 n).sup' (Icc_one_nonempty hn) (uVal p c f) = topBottomBound hn f p c :=
    rfl
  have hDmx : mx (dVal c f) n = minCostCandidateValue hn f c := by
    rw [← hDsup]; exact mx_eq_sup _ _ _ (by rw [hDsup]; exact hD.le)
  have htb : ∀ S : Finset (Fin n), S.Nonempty →
      netUtilityReal f c S ≤ topBottomBound hn f p c := by
    intro S hS
    have hk : S.card ∈ Icc 1 n :=
      mem_Icc.mpr ⟨card_pos.mpr hS, by simpa using card_le_univ S⟩
    have := top_bottom p c f hf S
    refine le_trans ?_ (le_sup' (fun k => f (topSet p k) - ∑ i ∈ bottomSet c k, c i) hk)
    unfold netUtilityReal
    linarith [this.1, this.2]
  have hDU : minCostCandidateValue hn f c ≤ topBottomBound hn f p c := by
    refine sup'_le _ _ (fun k hk => htb _ ?_)
    have h1 := mem_Icc.mp hk
    refine card_pos.mp ?_
    rw [show bottomSet c k = keyPrefix c univ k from rfl, card_keyPrefix c k h1.2]
    omega
  have hUpos : 0 < topBottomBound hn f p c := lt_of_lt_of_le hD hDU
  have hUmx : mx (uVal p c f) n = topBottomBound hn f p c := by
    rw [← hUsup]; exact mx_eq_sup _ _ _ (by rw [hUsup]; exact hUpos.le)
  rcases hb with ⟨_, h2⟩ | ⟨hbk1, hbv⟩
  · rw [hDmx] at h2; linarith
  rw [hDmx] at hbv
  have hmu : netUtilityReal f c M.w = minCostCandidateValue hn f c := by rw [hw]; exact hbv
  have ha : M.r 0 = alphaGamma hn f p c := by rw [h0, hUmx, hDmx]; rfl
  have h1a : 1 ≤ alphaGamma hn f p c := by
    unfold alphaGamma
    rw [le_div_iff₀ hD]; linarith
  refine ⟨⟨⟨bk, mem_Icc.mpr ⟨hbk1, hbk⟩, hw⟩, hmu, ha, ha ▸ h1a, fun α hα => ?_⟩, ?_⟩
  · have hU : topBottomBound hn f p c ≤ α * minCostCandidateValue hn f c := by
      unfold alphaGamma at hα
      rwa [div_le_iff₀ hD] at hα
    rw [hmu]
    refine sup'_le _ _ (fun S _ => ?_)
    by_cases hS : S.Nonempty
    · exact le_trans (htb S hS) hU
    · rw [not_nonempty_iff_eq_empty] at hS
      have : netUtilityReal f c ∅ = 0 := by simp [netUtilityReal, hf.1]
      rw [hS, this]; linarith
  · rw [hlen]
    exact thm4_arith n Kf Dτ

end ARGFContract.Hardness.Supplement
end

theorem solution : type_of% @ARGFContract.Hardness.Supplement.chk_theorem_4 :=
  @ARGFContract.Hardness.Supplement.chk_theorem_4
