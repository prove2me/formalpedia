-- Prove2me | solution 1 for GaussMixGated.ExactReal.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-18T17:18:07.907251+00:00
-- url     : https://prove2.me/submissions/8db881f1-6768-45ac-864a-e5c2ddf94690

import Mathlib
import Definitions.hex_ba.hex_3d.Def_GaussMixGated_ExactReal_Machine
import Definitions.hex_d2.hex_07.Def_GaussMixGated_ExactReal_Jet
import Definitions.hex_9f.hex_c4.Def_GaussMixGated_ExactReal_Mixture
import Definitions.hex_44.hex_0f.Def_GaussMixGated_ExactReal_Compression

/-!
# Proposition 4.1 (Zheng–Xie–He, STOC 2027 #36): compression with a local retention guarantee

Self-contained solution. The parts, in order:

* a small structured language (`Stmt`, `HS`) compiled to the machine, with its semantics and
  costs; the construction `PcProg` and the history evaluator `evProg` written in it;
* the stage model of the run: the gated empirical moment matrices, the Jacobi diagonalization,
  the selection of the eigen-directions above `θ = 3Nε`, and the stored co-isometries;
* the deterministic properties (halting, work and length bounds, co-isometries, `e_h ≥ 0`);
* (20): retention of the gates for atoms with `‖u‖ ≤ 1` (Markov bound on the gate quantities);
* (21): Hoeffding concentration of the clipped empirical matrices stage by stage, the clipping
  bias via the inverse-moment bound of the gates, convergence of the Jacobi iteration, and a
  rank argument showing that every unselected direction carries at most `4Nε` of the weighted
  moment matrix.
-/

/-! ## Part `P41_Lang` -/

section

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! ## A structured language compiled to the exact-real machine -/

/-- Plain instructions: everything except jumps, `accept` and `reject`. -/
def Plain : Instr → Prop
  | .core (.jle _ _) => False
  | .core (.pjle _ _ _) => False
  | .core .accept => False
  | .core .reject => False
  | _ => True

/-- The effect of a plain instruction on a configuration (program counter untouched). -/
def exec (e : Env) : Instr → State → State
  | .core (.const dst c), s => { s with regs := Function.update s.regs dst c, work := s.work + 1 }
  | .core (.add dst i j), s =>
      { s with regs := Function.update s.regs dst (s.regs i + s.regs j), work := s.work + 1 }
  | .core (.sub dst i j), s =>
      { s with regs := Function.update s.regs dst (s.regs i - s.regs j), work := s.work + 1 }
  | .core (.mul dst i j), s =>
      { s with regs := Function.update s.regs dst (s.regs i * s.regs j), work := s.work + 1 }
  | .core (.div dst i j), s =>
      { s with regs := Function.update s.regs dst (s.regs i / s.regs j), work := s.work + 1 }
  | .core (.load dst q), s =>
      { s with regs := Function.update s.regs dst (s.mem (s.ptrs q)), work := s.work + 1 }
  | .core (.store q i), s =>
      { s with mem := Function.update s.mem (s.ptrs q) (s.regs i), work := s.work + 1 }
  | .core (.pset q c), s => { s with ptrs := Function.update s.ptrs q c, work := s.work + 1 }
  | .core (.pcopy q q'), s =>
      { s with ptrs := Function.update s.ptrs q (s.ptrs q'), work := s.work + 1 }
  | .core (.pinc q), s =>
      { s with ptrs := Function.update s.ptrs q (s.ptrs q + 1), work := s.work + 1 }
  | .core (.pdec q), s =>
      { s with ptrs := Function.update s.ptrs q (s.ptrs q - 1), work := s.work + 1 }
  | .core (.jle _ _), s => s
  | .core (.pjle _ _ _), s => s
  | .core .accept, s => s
  | .core .reject, s => s
  | .sqrt dst i, s =>
      { s with regs := Function.update s.regs dst (Real.sqrt (s.regs i)), work := s.work + 1 }
  | .exp dst i, s =>
      { s with regs := Function.update s.regs dst (Real.exp (s.regs i)), work := s.work + 1 }
  | .log dst i, s =>
      { s with regs := Function.update s.regs dst (Real.log (s.regs i)), work := s.work + 1 }
  | .gauss dst, s =>
      { s with regs := Function.update s.regs dst (e.gtape s.gused), gused := s.gused + 1,
               work := s.work + 1 }
  | .oracle j q, s =>
      { s with mem := writeBlock s.mem (s.ptrs q) (e.chan j).outDim
                 ((e.chan j).answer (s.calls j)
                   (fun i => if i < (e.chan j).inDim then s.mem (s.ptrs q + i) else 0)),
               calls := Function.update s.calls j (s.calls j + 1),
               work := s.work + 1 + (e.chan j).cost + (e.chan j).outDim }

lemma rep_get (n : ℕ) (c : SmaleNinth.RAMInstr) :
    (List.replicate n SmaleNinth.RAMInstr.reject ++ [c])[n]? = some c := by
  rw [List.getElem?_append_right (by simp)]; simp

theorem step_plain (P : Program) (e : Env) (s : State) (i : Instr) (hi : Plain i)
    (hP : P[s.pc]? = some i) : step P e s = { exec e i s with pc := s.pc + 1 } := by
  cases i with
  | core c =>
    cases c <;> simp_all [Plain, step, exec, coreStep, SmaleNinth.RAMStep, rep_get]
  | sqrt dst i => simp [step, exec, hP]
  | exp dst i => simp [step, exec, hP]
  | log dst i => simp [step, exec, hP]
  | gauss dst => simp [step, exec, hP]
  | oracle j q => simp [step, exec, hP]

/-- Charge `w` units of work. -/
def bump (s : State) (w : ℕ) : State := { s with work := s.work + w }

theorem step_jle (P : Program) (e : Env) (s : State) (r L : ℕ)
    (hP : P[s.pc]? = some (.core (.jle r L))) :
    step P e s = if s.regs r ≤ 0 then { bump s 1 with pc := L }
      else { bump s 1 with pc := s.pc + 1 } := by
  by_cases h : s.regs r ≤ 0 <;> simp [step, hP, coreStep, SmaleNinth.RAMStep, rep_get, h, bump]

theorem step_pjle (P : Program) (e : Env) (s : State) (q q' L : ℕ)
    (hP : P[s.pc]? = some (.core (.pjle q q' L))) :
    step P e s = if s.ptrs q ≤ s.ptrs q' then { bump s 1 with pc := L }
      else { bump s 1 with pc := s.pc + 1 } := by
  by_cases h : s.ptrs q ≤ s.ptrs q' <;>
    simp [step, hP, coreStep, SmaleNinth.RAMStep, rep_get, h, bump]

theorem step_halted (P : Program) (e : Env) (s : State) (h : Halted P s) : step P e s = s := by
  unfold Halted at h; simp [step, h]

theorem run_add (P : Program) (e : Env) (s : State) (a b : ℕ) :
    run P e s (a + b) = run P e (run P e s a) b := by
  unfold run; rw [add_comm, Function.iterate_add_apply]

theorem run_halted (P : Program) (e : Env) (s : State) (t : ℕ) (h : Halted P (run P e s t)) :
    ∀ j, run P e s (t + j) = run P e s t := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, run_add, ih]
    show (step P e)^[1] (run P e s t) = run P e s t
    simp [step_halted P e _ h]

theorem final_eq (P : Program) (e : Env) (s : State) (t : ℕ) (h : Halted P (run P e s t)) :
    final P e s = run P e s t := by
  classical
  have hex : ∃ t, Halted P (run P e s t) := ⟨t, h⟩
  unfold final
  rw [dif_pos hex]
  have hle : Nat.find hex ≤ t := Nat.find_min' hex h
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  rw [hj, run_halted P e s _ (Nat.find_spec hex) j]

/-! ### Statements -/

inductive Stmt : Type
  | ins : Instr → Stmt
  | seq : Stmt → Stmt → Stmt
  /-- `if r[i] ≤ 0 then a else b`. -/
  | ifr : ℕ → Stmt → Stmt → Stmt
  /-- `if p[q] ≤ p[q'] then a else b`. -/
  | ifp : ℕ → ℕ → Stmt → Stmt → Stmt
  /-- `loop c n a`: while `p[c] < p[n]`, run `a` and increment `p[c]`. -/
  | loop : ℕ → ℕ → Stmt → Stmt
  /-- `whr r a`: while `r[r] > 0`, run `a`. -/
  | whr : ℕ → Stmt → Stmt

namespace Stmt

def len : Stmt → ℕ
  | ins _ => 1
  | seq a b => a.len + b.len
  | ifr _ a b => b.len + a.len + 2
  | ifp _ _ a b => b.len + a.len + 2
  | loop _ _ a => a.len + 3
  | whr _ a => a.len + 2

/-- Unconditional jump. -/
def jmp (L : ℕ) : Instr := .core (.pjle 0 0 L)

/-- The code of a statement placed at position `o`. -/
def code : Stmt → ℕ → List Instr
  | ins i, _ => [i]
  | seq a b, o => a.code o ++ b.code (o + a.len)
  | ifr r a b, o => .core (.jle r (o + b.len + 2)) ::
      (b.code (o + 1) ++ (jmp (o + b.len + 2 + a.len) :: a.code (o + b.len + 2)))
  | ifp q q' a b, o => .core (.pjle q q' (o + b.len + 2)) ::
      (b.code (o + 1) ++ (jmp (o + b.len + 2 + a.len) :: a.code (o + b.len + 2)))
  | loop c n a, o => .core (.pjle n c (o + a.len + 3)) ::
      (a.code (o + 1) ++ [.core (.pinc c), jmp o])
  | whr r a, o => .core (.jle r (o + a.len + 2)) :: (a.code (o + 1) ++ [jmp o])

theorem code_length : ∀ (s : Stmt) (o : ℕ), (s.code o).length = s.len := by
  intro s
  induction s with
  | ins i => intro o; rfl
  | seq a b iha ihb => intro o; simp [code, len, iha, ihb]
  | ifr r a b iha ihb => intro o; simp [code, len, iha, ihb]; omega
  | ifp q q' a b iha ihb => intro o; simp [code, len, iha, ihb]; omega
  | loop c n a ih => intro o; simp [code, len, ih]
  | whr r a ih => intro o; simp [code, len, ih]

/-- One round of a loop: test, body, increment, jump back. -/
def loopIter (c : ℕ) (f : State → State) (σ : State) : State :=
  let σ' := f (bump σ 1)
  { σ' with ptrs := Function.update σ'.ptrs c (σ'.ptrs c + 1), work := σ'.work + 2 }

/-- One round of a while loop (identity once the test fails). -/
def wIter (r : ℕ) (f : State → State) (σ : State) : State :=
  if σ.regs r ≤ 0 then σ else bump (f (bump σ 1)) 1

open Classical in
/-- Denotational semantics (a `while` loop that never stops leaves the state unchanged). -/
def eval (e : Env) : Stmt → State → State
  | ins i, s => exec e i s
  | seq a b, s => b.eval e (a.eval e s)
  | ifr r a b, s => if s.regs r ≤ 0 then a.eval e (bump s 1) else bump (b.eval e (bump s 1)) 1
  | ifp q q' a b, s =>
      if s.ptrs q ≤ s.ptrs q' then a.eval e (bump s 1) else bump (b.eval e (bump s 1)) 1
  | loop c n a, s => bump ((loopIter c (a.eval e))^[(s.ptrs n - s.ptrs c).toNat] s) 1
  | whr r a, s => if ∃ N, ((wIter r (a.eval e))^[N] s).regs r ≤ 0 then
      bump ((wIter r (a.eval e))^[sInf {N | ((wIter r (a.eval e))^[N] s).regs r ≤ 0}] s) 1
      else s

/-- The instruction writes pointer register `q`. -/
def wp : Instr → Option ℕ
  | .core (.pset q _) => some q
  | .core (.pcopy q _) => some q
  | .core (.pinc q) => some q
  | .core (.pdec q) => some q
  | _ => none

/-- The instruction writes real register `r`. -/
def wr : Instr → Option ℕ
  | .core (.const dst _) => some dst
  | .core (.add dst _ _) => some dst
  | .core (.sub dst _ _) => some dst
  | .core (.mul dst _ _) => some dst
  | .core (.div dst _ _) => some dst
  | .core (.load dst _) => some dst
  | .sqrt dst _ => some dst
  | .exp dst _ => some dst
  | .log dst _ => some dst
  | .gauss dst => some dst
  | _ => none

/-- Pointer register `q` is never written. -/
def PFree (q : ℕ) : Stmt → Prop
  | ins i => wp i ≠ some q
  | seq a b => a.PFree q ∧ b.PFree q
  | ifr _ a b => a.PFree q ∧ b.PFree q
  | ifp _ _ a b => a.PFree q ∧ b.PFree q
  | loop c _ a => c ≠ q ∧ a.PFree q
  | whr _ a => a.PFree q

/-- Real register `r` is never written. -/
def RFree (r : ℕ) : Stmt → Prop
  | ins i => wr i ≠ some r
  | seq a b => a.RFree r ∧ b.RFree r
  | ifr _ a b => a.RFree r ∧ b.RFree r
  | ifp _ _ a b => a.RFree r ∧ b.RFree r
  | loop _ _ a => a.RFree r
  | whr _ a => a.RFree r

/-- No store and no oracle call: memory is never written. -/
def MFree : Stmt → Prop
  | ins i => (∀ q j, i ≠ .core (.store q j)) ∧ ∀ j q, i ≠ .oracle j q
  | seq a b => a.MFree ∧ b.MFree
  | ifr _ a b => a.MFree ∧ b.MFree
  | ifp _ _ a b => a.MFree ∧ b.MFree
  | loop _ _ a => a.MFree
  | whr _ a => a.MFree

/-- No Gaussian draw. -/
def GFree : Stmt → Prop
  | ins i => ∀ dst, i ≠ .gauss dst
  | seq a b => a.GFree ∧ b.GFree
  | ifr _ a b => a.GFree ∧ b.GFree
  | ifp _ _ a b => a.GFree ∧ b.GFree
  | loop _ _ a => a.GFree
  | whr _ a => a.GFree

/-- No oracle call. -/
def OFree : Stmt → Prop
  | ins i => ∀ j q, i ≠ .oracle j q
  | seq a b => a.OFree ∧ b.OFree
  | ifr _ a b => a.OFree ∧ b.OFree
  | ifp _ _ a b => a.OFree ∧ b.OFree
  | loop _ _ a => a.OFree
  | whr _ a => a.OFree

/-- Well-formed statements: plain instructions, and loops whose body leaves counter and bound
unchanged. -/
def WF : Stmt → Prop
  | ins i => Plain i
  | seq a b => a.WF ∧ b.WF
  | ifr _ a b => a.WF ∧ b.WF
  | ifp _ _ a b => a.WF ∧ b.WF
  | loop c n a => a.WF ∧ c ≠ n ∧ a.PFree c ∧ a.PFree n
  | whr _ a => a.WF

/-- Rational constants and no `reject`. -/
def Adm : Stmt → Prop
  | ins i => (∀ dst c, i = .core (.const dst c) → ∃ r : ℚ, c = r) ∧ i ≠ .core .reject
  | seq a b => a.Adm ∧ b.Adm
  | ifr _ a b => a.Adm ∧ b.Adm
  | ifp _ _ a b => a.Adm ∧ b.Adm
  | loop _ _ a => a.Adm
  | whr _ a => a.Adm

/-! ### Basic properties of `eval` -/

theorem exec_pc (e : Env) (i : Instr) (s : State) : (exec e i s).pc = s.pc := by
  cases i with
  | core c => cases c <;> rfl
  | _ => rfl

theorem wIter_fix (r : ℕ) (f : State → State) (σ : State) (h : σ.regs r ≤ 0) :
    wIter r f σ = σ := by
  simp [wIter, h]

theorem wIter_stable (r : ℕ) (f : State → State) (σ : State) (n : ℕ)
    (h : ((wIter r f)^[n] σ).regs r ≤ 0) : ∀ m, (wIter r f)^[n + m] σ = (wIter r f)^[n] σ := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, Function.iterate_succ_apply', ih, wIter_fix r f _ h]

theorem eval_whr_of (e : Env) (r : ℕ) (a : Stmt) (σ : State) (n : ℕ)
    (h : ((wIter r (a.eval e))^[n] σ).regs r ≤ 0) :
    (whr r a).eval e σ = bump ((wIter r (a.eval e))^[n] σ) 1 := by
  have hex : ∃ N, ((wIter r (a.eval e))^[N] σ).regs r ≤ 0 := ⟨n, h⟩
  rw [eval, if_pos hex]
  have h1 : sInf {N | ((wIter r (a.eval e))^[N] σ).regs r ≤ 0} ∈
      {N | ((wIter r (a.eval e))^[N] σ).regs r ≤ 0} := Nat.sInf_mem hex
  have h2 : sInf {N | ((wIter r (a.eval e))^[N] σ).regs r ≤ 0} ≤ n := Nat.sInf_le h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
  rw [hm, wIter_stable r _ σ _ h1 m]

theorem eval_whr_cases (e : Env) (r : ℕ) (a : Stmt) (σ : State) :
    (whr r a).eval e σ = σ ∨ ∃ N, (whr r a).eval e σ = bump ((wIter r (a.eval e))^[N] σ) 1 := by
  by_cases hex : ∃ N, ((wIter r (a.eval e))^[N] σ).regs r ≤ 0
  · obtain ⟨N, hN⟩ := hex; exact Or.inr ⟨N, eval_whr_of e r a σ N hN⟩
  · left; rw [eval, if_neg hex]

/-- A property of configurations kept by `f`, by `bump` and by `loopIter`/`wIter` rounds. -/
theorem iter_keep {Q : State → State → Prop} (hrefl : ∀ τ, Q τ τ)
    (htrans : ∀ τ₁ τ₂ τ₃, Q τ₁ τ₂ → Q τ₂ τ₃ → Q τ₁ τ₃) (g : State → State)
    (hg : ∀ τ, Q τ (g τ)) : ∀ N τ, Q τ (g^[N] τ) := by
  intro N
  induction N with
  | zero => intro τ; exact hrefl τ
  | succ N ih => intro τ; rw [Function.iterate_succ_apply]; exact htrans _ _ _ (hg τ) (ih _)

theorem eval_pc (e : Env) : ∀ (s : Stmt) (σ : State), (s.eval e σ).pc = σ.pc := by
  intro s
  induction s with
  | ins i => intro σ; exact exec_pc e i σ
  | seq a b iha ihb => intro σ; simp [eval, iha, ihb]
  | ifr r a b iha ihb =>
    intro σ; unfold eval; split_ifs <;> simp [iha, ihb, bump]
  | ifp q q' a b iha ihb =>
    intro σ; unfold eval; split_ifs <;> simp [iha, ihb, bump]
  | loop c n a ih =>
    intro σ
    have := iter_keep (Q := fun τ τ' => τ'.pc = τ.pc) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (loopIter c (a.eval e))
      (fun τ => by simp [loopIter, ih, bump]) (σ.ptrs n - σ.ptrs c).toNat σ
    simp only [eval, bump]; exact this
  | whr r a ih =>
    intro σ
    have := iter_keep (Q := fun τ τ' => τ'.pc = τ.pc) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (wIter r (a.eval e))
      (fun τ => by unfold wIter; split_ifs <;> simp [ih, bump])
    rcases eval_whr_cases e r a σ with h1 | ⟨N, h1⟩
    · rw [h1]
    · rw [h1]; simp only [bump]; exact this N σ

theorem exec_with_pc (e : Env) (i : Instr) (s : State) (p : ℕ) :
    exec e i { s with pc := p } = { exec e i s with pc := p } := by
  cases i with
  | core c => cases c <;> rfl
  | _ => rfl

theorem eval_with_pc (e : Env) : ∀ (s : Stmt) (σ : State) (p : ℕ),
    s.eval e { σ with pc := p } = { s.eval e σ with pc := p } := by
  intro s
  induction s with
  | ins i => intro σ p; exact exec_with_pc e i σ p
  | seq a b iha ihb => intro σ p; simp only [eval]; rw [iha, ihb]
  | ifr r a b iha ihb =>
    intro σ p
    simp only [eval]
    have h1 : bump { σ with pc := p } 1 = { bump σ 1 with pc := p } := rfl
    split_ifs
    · rw [h1, iha]
    · rw [h1, ihb]; rfl
  | ifp q q' a b iha ihb =>
    intro σ p
    simp only [eval]
    have h1 : bump { σ with pc := p } 1 = { bump σ 1 with pc := p } := rfl
    split_ifs
    · rw [h1, iha]
    · rw [h1, ihb]; rfl
  | loop c n a ih =>
    intro σ p
    simp only [eval]
    have hit : ∀ (τ : State), loopIter c (a.eval e) { τ with pc := p } =
        { loopIter c (a.eval e) τ with pc := p } := by
      intro τ
      have h1 : bump { τ with pc := p } 1 = { bump τ 1 with pc := p } := rfl
      simp only [loopIter]; rw [h1, ih]
    have : ∀ N (τ : State), (loopIter c (a.eval e))^[N] { τ with pc := p } =
        { (loopIter c (a.eval e))^[N] τ with pc := p } := by
      intro N
      induction N with
      | zero => intro τ; rfl
      | succ N ihN =>
        intro τ; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hit, ihN]
    rw [this]; rfl
  | whr r a ih =>
    intro σ p
    have hit : ∀ (τ : State), wIter r (a.eval e) { τ with pc := p } =
        { wIter r (a.eval e) τ with pc := p } := by
      intro τ
      have h1 : bump { τ with pc := p } 1 = { bump τ 1 with pc := p } := rfl
      unfold wIter
      split_ifs with hc
      · rfl
      · rw [h1, ih]; rfl
    have hiter : ∀ N (τ : State), (wIter r (a.eval e))^[N] { τ with pc := p } =
        { (wIter r (a.eval e))^[N] τ with pc := p } := by
      intro N
      induction N with
      | zero => intro τ; rfl
      | succ N ihN =>
        intro τ; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hit, ihN]
    by_cases hex : ∃ N, ((wIter r (a.eval e))^[N] σ).regs r ≤ 0
    · obtain ⟨N, hN⟩ := hex
      rw [eval_whr_of e r a _ N (by rw [hiter]; exact hN), eval_whr_of e r a σ N hN, hiter]; rfl
    · have hex' : ¬ ∃ N, ((wIter r (a.eval e))^[N] { σ with pc := p }).regs r ≤ 0 := by
        simpa [hiter] using hex
      rw [eval, if_neg hex', eval, if_neg hex]

theorem loopIter_iter_with_pc (e : Env) (c : ℕ) (a : Stmt) (N : ℕ) (τ : State) (p : ℕ) :
    (loopIter c (a.eval e))^[N] { τ with pc := p } =
      { (loopIter c (a.eval e))^[N] τ with pc := p } := by
  induction N generalizing τ with
  | zero => rfl
  | succ N ihN =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : bump { τ with pc := p } 1 = { bump τ 1 with pc := p } := rfl
    have : loopIter c (a.eval e) { τ with pc := p } = { loopIter c (a.eval e) τ with pc := p } := by
      simp only [loopIter]; rw [h1, eval_with_pc]
    rw [this, ihN]

theorem wIter_iter_with_pc (e : Env) (r : ℕ) (a : Stmt) (N : ℕ) (τ : State) (p : ℕ) :
    (wIter r (a.eval e))^[N] { τ with pc := p } =
      { (wIter r (a.eval e))^[N] τ with pc := p } := by
  induction N generalizing τ with
  | zero => rfl
  | succ N ihN =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : bump { τ with pc := p } 1 = { bump τ 1 with pc := p } := rfl
    have : wIter r (a.eval e) { τ with pc := p } = { wIter r (a.eval e) τ with pc := p } := by
      unfold wIter
      split_ifs with hc
      · rfl
      · rw [h1, eval_with_pc]; rfl
    rw [this, ihN]

theorem exec_ptrs_of (e : Env) (i : Instr) (s : State) (q : ℕ) (h : wp i ≠ some q) :
    (exec e i s).ptrs q = s.ptrs q := by
  cases i with
  | core c =>
    cases c <;> simp_all [exec, wp, Function.update_of_ne, Ne.symm]
  | _ => rfl

theorem eval_ptrs_of (e : Env) (q : ℕ) : ∀ (s : Stmt), s.PFree q → ∀ σ : State,
    (s.eval e σ).ptrs q = σ.ptrs q := by
  intro s
  induction s with
  | ins i => intro h σ; exact exec_ptrs_of e i σ q h
  | seq a b iha ihb => intro h σ; simp [eval, iha h.1, ihb h.2]
  | ifr r a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | ifp r r' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | loop c n a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.ptrs q = τ.ptrs q) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (loopIter c (a.eval e))
      (fun τ => by simp [loopIter, Function.update_of_ne (Ne.symm h.1), ih h.2, bump])
      (σ.ptrs n - σ.ptrs c).toNat σ
    simp only [eval, bump]; exact this
  | whr r a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.ptrs q = τ.ptrs q) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (wIter r (a.eval e))
      (fun τ => by unfold wIter; split_ifs <;> simp [ih h, bump])
    rcases eval_whr_cases e r a σ with h1 | ⟨N, h1⟩
    · rw [h1]
    · rw [h1]; simp only [bump]; exact this N σ

theorem exec_regs_of (e : Env) (i : Instr) (s : State) (r : ℕ) (h : wr i ≠ some r) :
    (exec e i s).regs r = s.regs r := by
  cases i with
  | core c =>
    cases c <;> simp_all [exec, wr, Function.update_of_ne, Ne.symm]
  | _ => simp_all [exec, wr, Function.update_of_ne, Ne.symm]

theorem eval_regs_of (e : Env) (r : ℕ) : ∀ (s : Stmt), s.RFree r → ∀ σ : State,
    (s.eval e σ).regs r = σ.regs r := by
  intro s
  induction s with
  | ins i => intro h σ; exact exec_regs_of e i σ r h
  | seq a b iha ihb => intro h σ; simp [eval, iha h.1, ihb h.2]
  | ifr r' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | ifp q q' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | loop c n a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.regs r = τ.regs r) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (loopIter c (a.eval e))
      (fun τ => by simp [loopIter, ih h, bump]) (σ.ptrs n - σ.ptrs c).toNat σ
    simp only [eval, bump]; exact this
  | whr r' a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.regs r = τ.regs r) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (wIter r' (a.eval e))
      (fun τ => by unfold wIter; split_ifs <;> simp [ih h, bump])
    rcases eval_whr_cases e r' a σ with h1 | ⟨N, h1⟩
    · rw [h1]
    · rw [h1]; simp only [bump]; exact this N σ

theorem exec_mem_of (e : Env) (i : Instr) (s : State)
    (h : (∀ q j, i ≠ .core (.store q j)) ∧ ∀ j q, i ≠ .oracle j q) :
    (exec e i s).mem = s.mem := by
  cases i with
  | core c =>
    cases c <;> simp_all [exec]
  | oracle j q => exact absurd rfl (h.2 j q)
  | _ => rfl

theorem eval_mem_of (e : Env) : ∀ (s : Stmt), s.MFree → ∀ σ : State,
    (s.eval e σ).mem = σ.mem := by
  intro s
  induction s with
  | ins i => intro h σ; exact exec_mem_of e i σ h
  | seq a b iha ihb => intro h σ; simp [eval, iha h.1, ihb h.2]
  | ifr r' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | ifp q q' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | loop c n a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.mem = τ.mem) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (loopIter c (a.eval e))
      (fun τ => by simp [loopIter, ih h, bump]) (σ.ptrs n - σ.ptrs c).toNat σ
    simp only [eval, bump]; exact this
  | whr r' a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.mem = τ.mem) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (wIter r' (a.eval e))
      (fun τ => by unfold wIter; split_ifs <;> simp [ih h, bump])
    rcases eval_whr_cases e r' a σ with h1 | ⟨N, h1⟩
    · rw [h1]
    · rw [h1]; simp only [bump]; exact this N σ

theorem exec_gused_of (e : Env) (i : Instr) (s : State) (h : ∀ dst, i ≠ .gauss dst) :
    (exec e i s).gused = s.gused := by
  cases i with
  | core c => cases c <;> rfl
  | gauss dst => exact absurd rfl (h dst)
  | _ => rfl

theorem eval_gused_of (e : Env) : ∀ (s : Stmt), s.GFree → ∀ σ : State,
    (s.eval e σ).gused = σ.gused := by
  intro s
  induction s with
  | ins i => intro h σ; exact exec_gused_of e i σ h
  | seq a b iha ihb => intro h σ; simp [eval, iha h.1, ihb h.2]
  | ifr r' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | ifp q q' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | loop c n a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.gused = τ.gused) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (loopIter c (a.eval e))
      (fun τ => by simp [loopIter, ih h, bump]) (σ.ptrs n - σ.ptrs c).toNat σ
    simp only [eval, bump]; exact this
  | whr r' a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.gused = τ.gused) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (wIter r' (a.eval e))
      (fun τ => by unfold wIter; split_ifs <;> simp [ih h, bump])
    rcases eval_whr_cases e r' a σ with h1 | ⟨N, h1⟩
    · rw [h1]
    · rw [h1]; simp only [bump]; exact this N σ

theorem exec_calls_of (e : Env) (i : Instr) (s : State) (h : ∀ j q, i ≠ .oracle j q) :
    (exec e i s).calls = s.calls := by
  cases i with
  | core c => cases c <;> rfl
  | oracle j q => exact absurd rfl (h j q)
  | _ => rfl

theorem eval_calls_of (e : Env) : ∀ (s : Stmt), s.OFree → ∀ σ : State,
    (s.eval e σ).calls = σ.calls := by
  intro s
  induction s with
  | ins i => intro h σ; exact exec_calls_of e i σ h
  | seq a b iha ihb => intro h σ; simp [eval, iha h.1, ihb h.2]
  | ifr r' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | ifp q q' a b iha ihb =>
    intro h σ; unfold eval; split_ifs
    · rw [iha h.1]; rfl
    · simp [bump, ihb h.2]
  | loop c n a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.calls = τ.calls) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (loopIter c (a.eval e))
      (fun τ => by simp [loopIter, ih h, bump]) (σ.ptrs n - σ.ptrs c).toNat σ
    simp only [eval, bump]; exact this
  | whr r' a ih =>
    intro h σ
    have := iter_keep (Q := fun τ τ' => τ'.calls = τ.calls) (fun _ => rfl)
      (fun _ _ _ h1 h2 => h2.trans h1) (wIter r' (a.eval e))
      (fun τ => by unfold wIter; split_ifs <;> simp [ih h, bump])
    rcases eval_whr_cases e r' a σ with h1 | ⟨N, h1⟩
    · rw [h1]
    · rw [h1]; simp only [bump]; exact this N σ

theorem exec_work_ge (e : Env) (i : Instr) (s : State) : s.work ≤ (exec e i s).work := by
  cases i with
  | core c => cases c <;> simp [exec]
  | oracle j q => simp [exec]; omega
  | _ => simp [exec]

theorem eval_work_ge (e : Env) : ∀ (s : Stmt) (σ : State), σ.work ≤ (s.eval e σ).work := by
  intro s
  induction s with
  | ins i => intro σ; exact exec_work_ge e i σ
  | seq a b iha ihb => intro σ; exact (iha σ).trans (ihb _)
  | ifr r' a b iha ihb =>
    intro σ; unfold eval; split_ifs
    · have := iha (bump σ 1); simp only [bump] at this ⊢; omega
    · simp only [bump]; have := ihb (bump σ 1); simp only [bump] at this; omega
  | ifp q q' a b iha ihb =>
    intro σ; unfold eval; split_ifs
    · have := iha (bump σ 1); simp only [bump] at this ⊢; omega
    · simp only [bump]; have := ihb (bump σ 1); simp only [bump] at this; omega
  | loop c n a ih =>
    intro σ
    have := iter_keep (Q := fun τ τ' => τ.work ≤ τ'.work) (fun _ => le_rfl)
      (fun _ _ _ h1 h2 => h1.trans h2) (loopIter c (a.eval e))
      (fun τ => by
        have := ih (bump τ 1); simp only [loopIter, bump] at this ⊢; omega)
      (σ.ptrs n - σ.ptrs c).toNat σ
    simp only [eval, bump]; omega
  | whr r' a ih =>
    intro σ
    have := iter_keep (Q := fun τ τ' => τ.work ≤ τ'.work) (fun _ => le_rfl)
      (fun _ _ _ h1 h2 => h1.trans h2) (wIter r' (a.eval e))
      (fun τ => by
        unfold wIter; split_ifs
        · exact le_rfl
        · have := ih (bump τ 1); simp only [bump] at this ⊢; omega)
    rcases eval_whr_cases e r' a σ with h1 | ⟨N, h1⟩
    · rw [h1]
    · rw [h1]; simp only [bump]; have := this N σ; omega

/-! ### Termination of the `while` loops met during an evaluation -/

/-- Every `while` loop met during the evaluation from `σ` stops. -/
def Fits (e : Env) : Stmt → State → Prop
  | ins _, _ => True
  | seq a b, σ => a.Fits e σ ∧ b.Fits e (a.eval e σ)
  | ifr r a b, σ => if σ.regs r ≤ 0 then a.Fits e (bump σ 1) else b.Fits e (bump σ 1)
  | ifp q q' a b, σ => if σ.ptrs q ≤ σ.ptrs q' then a.Fits e (bump σ 1) else b.Fits e (bump σ 1)
  | loop c n a, σ => ∀ j < (σ.ptrs n - σ.ptrs c).toNat,
      a.Fits e (bump ((loopIter c (a.eval e))^[j] σ) 1)
  | whr r a, σ => ∃ N, ((wIter r (a.eval e))^[N] σ).regs r ≤ 0 ∧
      ∀ j < N, ¬ ((wIter r (a.eval e))^[j] σ).regs r ≤ 0 →
        a.Fits e (bump ((wIter r (a.eval e))^[j] σ) 1)

theorem fits_with_pc (e : Env) : ∀ (s : Stmt) (σ : State) (p : ℕ), s.Fits e σ →
    s.Fits e { σ with pc := p } := by
  intro s
  induction s with
  | ins i => intro σ p _; trivial
  | seq a b iha ihb =>
    intro σ p h
    refine ⟨iha σ p h.1, ?_⟩
    rw [eval_with_pc]; exact ihb _ p h.2
  | ifr r a b iha ihb =>
    intro σ p h
    have h1 : bump { σ with pc := p } 1 = { bump σ 1 with pc := p } := rfl
    simp only [Fits] at h ⊢
    split_ifs at h ⊢ with hc
    · rw [h1]; exact iha _ p h
    · rw [h1]; exact ihb _ p h
  | ifp q q' a b iha ihb =>
    intro σ p h
    have h1 : bump { σ with pc := p } 1 = { bump σ 1 with pc := p } := rfl
    simp only [Fits] at h ⊢
    split_ifs at h ⊢ with hc
    · rw [h1]; exact iha _ p h
    · rw [h1]; exact ihb _ p h
  | loop c n a ih =>
    intro σ p h j hj
    have h1 : bump { (loopIter c (a.eval e))^[j] σ with pc := p } 1 =
        { bump ((loopIter c (a.eval e))^[j] σ) 1 with pc := p } := rfl
    rw [loopIter_iter_with_pc, h1]
    exact ih _ p (h j hj)
  | whr r a ih =>
    intro σ p h
    obtain ⟨N, hN, hj⟩ := h
    refine ⟨N, by rw [wIter_iter_with_pc]; exact hN, fun j hjN hc => ?_⟩
    rw [wIter_iter_with_pc] at hc ⊢
    have h1 : bump { (wIter r (a.eval e))^[j] σ with pc := p } 1 =
        { bump ((wIter r (a.eval e))^[j] σ) 1 with pc := p } := rfl
    rw [h1]
    exact ih _ p (hj j hjN hc)

/-! ### Correctness of the compiled code -/

/-- `l` occupies positions `o, o + 1, …` of `P`. -/
def CodeAt (P : Program) (o : ℕ) (l : List Instr) : Prop :=
  ∀ i (h : i < l.length), P[o + i]? = some l[i]

theorem CodeAt.left {P : Program} {o : ℕ} {l₁ l₂ : List Instr} (h : CodeAt P o (l₁ ++ l₂)) :
    CodeAt P o l₁ := by
  intro i hi
  have := h i (by simp; omega)
  rw [this]; simp [List.getElem_append_left hi]

theorem CodeAt.right {P : Program} {o : ℕ} {l₁ l₂ : List Instr} (h : CodeAt P o (l₁ ++ l₂)) :
    CodeAt P (o + l₁.length) l₂ := by
  intro i hi
  have := h (l₁.length + i) (by simp; omega)
  rw [← add_assoc] at this
  rw [this]; simp

theorem CodeAt.head {P : Program} {o : ℕ} {x : Instr} {l : List Instr} (h : CodeAt P o (x :: l)) :
    P[o]? = some x := by
  have := h 0 (by simp); simpa using this

theorem CodeAt.tail {P : Program} {o : ℕ} {x : Instr} {l : List Instr} (h : CodeAt P o (x :: l)) :
    CodeAt P (o + 1) l := by
  intro i hi
  have := h (i + 1) (by simp; omega)
  rw [show o + (i + 1) = o + 1 + i by omega] at this
  rw [this]; simp

theorem run_one (P : Program) (e : Env) (s : State) : run P e s 1 = step P e s := rfl

theorem run_trans {P : Program} {e : Env} {σ σ' σ'' : State} {t₁ t₂ : ℕ}
    (h₁ : run P e σ t₁ = σ') (h₂ : run P e σ' t₂ = σ'') : run P e σ (t₁ + t₂) = σ'' := by
  rw [run_add, h₁, h₂]

theorem with_pc_with_pc (σ : State) (p p' : ℕ) :
    ({ { σ with pc := p } with pc := p' } : State) = { σ with pc := p' } := rfl

theorem correct (e : Env) : ∀ (s : Stmt), s.WF → ∀ (P : Program) (o : ℕ), CodeAt P o (s.code o) →
    ∀ σ : State, σ.pc = o → s.Fits e σ →
      ∃ t, run P e σ t = { s.eval e σ with pc := o + s.len } := by
  intro s
  induction s with
  | ins i =>
    intro hwf P o hP σ hσ _
    refine ⟨1, ?_⟩
    rw [run_one, step_plain P e σ i hwf (by rw [hσ]; exact hP.head)]
    simp [eval, len, hσ]
  | seq a b iha ihb =>
    intro hwf P o hP σ hσ hfit
    simp only [code] at hP
    obtain ⟨t₁, h₁⟩ := iha hwf.1 P o hP.left σ hσ hfit.1
    have hb := hP.right
    rw [code_length] at hb
    obtain ⟨t₂, h₂⟩ := ihb hwf.2 P (o + a.len) hb _ rfl (fits_with_pc e b _ _ hfit.2)
    refine ⟨t₁ + t₂, run_trans h₁ ?_⟩
    rw [h₂, eval_with_pc, with_pc_with_pc]
    simp only [eval, len, add_assoc]
  | ifr r a b iha ihb =>
    intro hwf P o hP σ hσ hfit
    simp only [code] at hP
    have h0 := hP.head
    have hrest := hP.tail
    have hbcode := hrest.left
    have hjmp := hrest.right
    rw [code_length] at hjmp
    have hj := hjmp.head
    have hacode := hjmp.tail
    simp only [Fits] at hfit
    by_cases hc : σ.regs r ≤ 0
    · rw [if_pos hc] at hfit
      have hs1 : run P e σ 1 = { bump σ 1 with pc := o + b.len + 2 } := by
        rw [run_one, step_jle P e σ r _ (by rw [hσ]; exact h0), if_pos hc]
      obtain ⟨t, ht⟩ := iha hwf.1 P (o + b.len + 2) (by
          rw [show o + 1 + b.len + 1 = o + b.len + 2 by omega] at hacode; exact hacode)
        { bump σ 1 with pc := o + b.len + 2 } rfl (fits_with_pc e a _ _ hfit)
      refine ⟨1 + t, run_trans hs1 ?_⟩
      rw [ht, eval_with_pc, with_pc_with_pc]
      simp only [eval, if_pos hc, len]
      congr 1; omega
    · rw [if_neg hc] at hfit
      have hs1 : run P e σ 1 = { bump σ 1 with pc := o + 1 } := by
        rw [run_one, step_jle P e σ r _ (by rw [hσ]; exact h0), if_neg hc, hσ]
      obtain ⟨t, ht⟩ := ihb hwf.2 P (o + 1) hbcode { bump σ 1 with pc := o + 1 } rfl
        (fits_with_pc e b _ _ hfit)
      rw [eval_with_pc, with_pc_with_pc] at ht
      have hs3 : run P e { b.eval e (bump σ 1) with pc := o + 1 + b.len } 1 =
          { bump (b.eval e (bump σ 1)) 1 with pc := o + b.len + 2 + a.len } := by
        rw [run_one, step_pjle P e _ 0 0 _ (by simpa [code_length, jmp] using hj), if_pos le_rfl]
        rfl
      refine ⟨1 + t + 1, run_trans (run_trans hs1 ht) ?_⟩
      rw [hs3]
      simp only [eval, if_neg hc, len]
      congr 1; omega
  | ifp q q' a b iha ihb =>
    intro hwf P o hP σ hσ hfit
    simp only [code] at hP
    have h0 := hP.head
    have hrest := hP.tail
    have hbcode := hrest.left
    have hjmp := hrest.right
    rw [code_length] at hjmp
    have hj := hjmp.head
    have hacode := hjmp.tail
    simp only [Fits] at hfit
    by_cases hc : σ.ptrs q ≤ σ.ptrs q'
    · rw [if_pos hc] at hfit
      have hs1 : run P e σ 1 = { bump σ 1 with pc := o + b.len + 2 } := by
        rw [run_one, step_pjle P e σ q q' _ (by rw [hσ]; exact h0), if_pos hc]
      obtain ⟨t, ht⟩ := iha hwf.1 P (o + b.len + 2) (by
          rw [show o + 1 + b.len + 1 = o + b.len + 2 by omega] at hacode; exact hacode)
        { bump σ 1 with pc := o + b.len + 2 } rfl (fits_with_pc e a _ _ hfit)
      refine ⟨1 + t, run_trans hs1 ?_⟩
      rw [ht, eval_with_pc, with_pc_with_pc]
      simp only [eval, if_pos hc, len]
      congr 1; omega
    · rw [if_neg hc] at hfit
      have hs1 : run P e σ 1 = { bump σ 1 with pc := o + 1 } := by
        rw [run_one, step_pjle P e σ q q' _ (by rw [hσ]; exact h0), if_neg hc, hσ]
      obtain ⟨t, ht⟩ := ihb hwf.2 P (o + 1) hbcode { bump σ 1 with pc := o + 1 } rfl
        (fits_with_pc e b _ _ hfit)
      rw [eval_with_pc, with_pc_with_pc] at ht
      have hs3 : run P e { b.eval e (bump σ 1) with pc := o + 1 + b.len } 1 =
          { bump (b.eval e (bump σ 1)) 1 with pc := o + b.len + 2 + a.len } := by
        rw [run_one, step_pjle P e _ 0 0 _ (by simpa [code_length, jmp] using hj), if_pos le_rfl]
        rfl
      refine ⟨1 + t + 1, run_trans (run_trans hs1 ht) ?_⟩
      rw [hs3]
      simp only [eval, if_neg hc, len]
      congr 1; omega
  | loop c n a ih =>
    intro hwf P o hP
    simp only [code] at hP
    have h0 := hP.head
    have hrest := hP.tail
    have hacode := hrest.left
    have htail := hrest.right
    rw [code_length] at htail
    have hpinc := htail.head
    have hjmp := htail.tail.head
    obtain ⟨hwa, hcn, hfc, hfn⟩ := hwf
    have key : ∀ (N : ℕ) (σ : State), σ.pc = o → (σ.ptrs n - σ.ptrs c).toNat = N →
        (∀ j < N, a.Fits e (bump ((loopIter c (a.eval e))^[j] σ) 1)) →
        ∃ t, run P e σ t =
          { bump ((loopIter c (a.eval e))^[N] σ) 1 with pc := o + (a.len + 3) } := by
      intro N
      induction N with
      | zero =>
        intro σ hσ hN _
        have hle : σ.ptrs n ≤ σ.ptrs c := by omega
        refine ⟨1, ?_⟩
        rw [run_one, step_pjle P e σ n c _ (by rw [hσ]; exact h0), if_pos hle]
        all_goals (congr 1 <;> omega)
      | succ N ihN =>
        intro σ hσ hN hfit
        have hlt : ¬ σ.ptrs n ≤ σ.ptrs c := by omega
        have hs1 : run P e σ 1 = { bump σ 1 with pc := o + 1 } := by
          rw [run_one, step_pjle P e σ n c _ (by rw [hσ]; exact h0), if_neg hlt, hσ]
        obtain ⟨t₁, h₁⟩ := ih hwa P (o + 1) hacode { bump σ 1 with pc := o + 1 } rfl
          (fits_with_pc e a _ _ (hfit 0 (Nat.succ_pos _)))
        rw [eval_with_pc, with_pc_with_pc] at h₁
        set X := a.eval e (bump σ 1) with hX
        have hs3 : run P e { X with pc := o + 1 + a.len } 1 =
            { exec e (.core (.pinc c)) X with pc := o + 1 + a.len + 1 } := by
          rw [run_one, step_plain P e _ (.core (.pinc c)) trivial (by simpa using hpinc),
            exec_with_pc]
          all_goals rfl
        have hs4 : run P e { exec e (.core (.pinc c)) X with pc := o + 1 + a.len + 1 } 1 =
            { loopIter c (a.eval e) σ with pc := o } := by
          rw [run_one, step_pjle P e _ 0 0 _ (by simpa [Nat.add_assoc, jmp] using hjmp),
            if_pos le_rfl]
          simp only [loopIter, exec, bump, hX]
          all_goals rfl
        set σ₁ := loopIter c (a.eval e) σ with hσ₁
        have hc1 : σ₁.ptrs c = σ.ptrs c + 1 := by
          simp [σ₁, loopIter, eval_ptrs_of e c a hfc, bump]
        have hn1 : σ₁.ptrs n = σ.ptrs n := by
          simp [σ₁, loopIter, Function.update_of_ne (Ne.symm hcn), eval_ptrs_of e n a hfn, bump]
        have hN1 : ((({ σ₁ with pc := o } : State).ptrs n -
            ({ σ₁ with pc := o } : State).ptrs c)).toNat = N := by
          show (σ₁.ptrs n - σ₁.ptrs c).toNat = N
          rw [hc1, hn1]; omega
        have hfit1 : ∀ j < N, a.Fits e
            (bump ((loopIter c (a.eval e))^[j] { σ₁ with pc := o }) 1) := by
          intro j hj
          rw [loopIter_iter_with_pc]
          have h1 : bump { (loopIter c (a.eval e))^[j] σ₁ with pc := o } 1 =
              { bump ((loopIter c (a.eval e))^[j] σ₁) 1 with pc := o } := rfl
          rw [h1]
          apply fits_with_pc
          have := hfit (j + 1) (by omega)
          rwa [Function.iterate_succ_apply] at this
        obtain ⟨t₂, h₂⟩ := ihN { σ₁ with pc := o } rfl hN1 hfit1
        refine ⟨1 + t₁ + 1 + 1 + t₂,
          run_trans (run_trans (run_trans (run_trans hs1 h₁) hs3) hs4) ?_⟩
        rw [h₂, loopIter_iter_with_pc, with_pc_with_pc, Function.iterate_succ_apply]
        rfl
    intro σ hσ hfit
    obtain ⟨t, ht⟩ := key _ σ hσ rfl hfit
    exact ⟨t, by rw [ht]; rfl⟩
  | whr r a ih =>
    intro hwf P o hP
    simp only [code] at hP
    have h0 := hP.head
    have hrest := hP.tail
    have hacode := hrest.left
    have htail := hrest.right
    rw [code_length] at htail
    have hjmp := htail.head
    have key : ∀ (N : ℕ) (σ : State), σ.pc = o → ((wIter r (a.eval e))^[N] σ).regs r ≤ 0 →
        (∀ j < N, ¬ ((wIter r (a.eval e))^[j] σ).regs r ≤ 0 →
          a.Fits e (bump ((wIter r (a.eval e))^[j] σ) 1)) →
        ∃ t, run P e σ t =
          { bump ((wIter r (a.eval e))^[N] σ) 1 with pc := o + (a.len + 2) } := by
      intro N
      induction N with
      | zero =>
        intro σ hσ hN _
        simp only [Function.iterate_zero, id] at hN ⊢
        refine ⟨1, ?_⟩
        rw [run_one, step_jle P e σ r _ (by rw [hσ]; exact h0), if_pos hN]
        all_goals (congr 1 <;> omega)
      | succ N ihN =>
        intro σ hσ hN hfit
        by_cases hc : σ.regs r ≤ 0
        · have hfix : ∀ m, (wIter r (a.eval e))^[m] σ = σ := by
            intro m
            have := wIter_stable r (a.eval e) σ 0 hc m
            simpa using this
          rw [hfix]
          refine ⟨1, ?_⟩
          rw [run_one, step_jle P e σ r _ (by rw [hσ]; exact h0), if_pos hc]
          all_goals (congr 1 <;> omega)
        · have hs1 : run P e σ 1 = { bump σ 1 with pc := o + 1 } := by
            rw [run_one, step_jle P e σ r _ (by rw [hσ]; exact h0), if_neg hc, hσ]
          obtain ⟨t₁, h₁⟩ := ih hwf P (o + 1) hacode { bump σ 1 with pc := o + 1 } rfl
            (fits_with_pc e a _ _ (hfit 0 (Nat.succ_pos _) hc))
          rw [eval_with_pc, with_pc_with_pc] at h₁
          set σ₁ := wIter r (a.eval e) σ with hσ₁
          have hσ₁' : σ₁ = bump (a.eval e (bump σ 1)) 1 := by simp [σ₁, wIter, hc]
          have hs3 : run P e { a.eval e (bump σ 1) with pc := o + 1 + a.len } 1 =
              { σ₁ with pc := o } := by
            rw [run_one, step_pjle P e _ 0 0 _ (by simpa [Nat.add_assoc, jmp] using hjmp),
              if_pos le_rfl, hσ₁']
            rfl
          have hN1 : ((wIter r (a.eval e))^[N] { σ₁ with pc := o }).regs r ≤ 0 := by
            rw [wIter_iter_with_pc]
            have := hN
            rwa [Function.iterate_succ_apply] at this
          have hfit1 : ∀ j < N, ¬ ((wIter r (a.eval e))^[j] { σ₁ with pc := o }).regs r ≤ 0 →
              a.Fits e (bump ((wIter r (a.eval e))^[j] { σ₁ with pc := o }) 1) := by
            intro j hj hcj
            rw [wIter_iter_with_pc] at hcj ⊢
            have h1 : bump { (wIter r (a.eval e))^[j] σ₁ with pc := o } 1 =
                { bump ((wIter r (a.eval e))^[j] σ₁) 1 with pc := o } := rfl
            rw [h1]
            apply fits_with_pc
            have := hfit (j + 1) (by omega)
            rw [Function.iterate_succ_apply] at this
            exact this hcj
          obtain ⟨t₂, h₂⟩ := ihN { σ₁ with pc := o } rfl hN1 hfit1
          refine ⟨1 + t₁ + 1 + t₂, run_trans (run_trans (run_trans hs1 h₁) hs3) ?_⟩
          rw [h₂, wIter_iter_with_pc, with_pc_with_pc, Function.iterate_succ_apply]
          rfl
    intro σ hσ hfit
    obtain ⟨N, hN, hj⟩ := hfit
    obtain ⟨t, ht⟩ := key N σ hσ hN hj
    refine ⟨t, ?_⟩
    rw [ht, eval_whr_of e r a σ N hN]
    rfl

/-! ### Whole programs -/

/-- The program of a statement: its code followed by `accept`. -/
def prog (s : Stmt) : Program := s.code 0 ++ [.core .accept]

theorem prog_codeAt (s : Stmt) : CodeAt (prog s) 0 (s.code 0) := by
  intro i hi
  rw [Nat.zero_add, prog, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem prog_halted (s : Stmt) (σ : State) (hσ : σ.pc = s.len) : Halted (prog s) σ := by
  have h : (prog s)[s.len]? = some (.core .accept) := by
    rw [prog, List.getElem?_append_right (by rw [code_length])]; simp [code_length]
  unfold Halted; rw [hσ]; exact h

theorem prog_final (e : Env) (s : Stmt) (hs : s.WF) (σ : State) (hσ : σ.pc = 0)
    (hfit : s.Fits e σ) :
    final (prog s) e σ = { s.eval e σ with pc := s.len } ∧
      HaltsWithin (prog s) e σ ((s.eval e σ).work + 1) := by
  obtain ⟨t, ht⟩ := correct e s hs (prog s) 0 (prog_codeAt s) σ hσ hfit
  have hh : Halted (prog s) (run (prog s) e σ t) := by
    apply prog_halted; rw [ht]; simp
  refine ⟨?_, t, hh, ?_⟩
  · rw [final_eq _ _ _ t hh, ht]; simp
  · rw [ht]; simp [haltingWork]

theorem adm_code : ∀ (s : Stmt), s.Adm → ∀ (o : ℕ), ∀ x ∈ s.code o,
    (∀ (dst : ℕ) (c : ℝ), x = .core (.const dst c) → ∃ r : ℚ, c = r) ∧ x ≠ .core .reject := by
  intro s
  induction s with
  | ins i => intro h o x hx; simp [code] at hx; subst hx; exact h
  | seq a b iha ihb =>
    intro h o x hx; simp only [code, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha h.1 _ x hx
    · exact ihb h.2 _ x hx
  | ifr r a b iha ihb =>
    intro h o x hx; simp only [code, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx | hx
    · subst hx; simp
    · exact ihb h.2 _ x hx
    · subst hx; simp [jmp]
    · exact iha h.1 _ x hx
  | ifp q q' a b iha ihb =>
    intro h o x hx; simp only [code, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx | hx
    · subst hx; simp
    · exact ihb h.2 _ x hx
    · subst hx; simp [jmp]
    · exact iha h.1 _ x hx
  | loop c n a ih =>
    intro h o x hx; simp only [code, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx | hx
    · subst hx; simp
    · exact ih h _ x hx
    · subst hx; simp
    · simp at hx; subst hx; simp [jmp]
  | whr r a ih =>
    intro h o x hx; simp only [code, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · subst hx; simp
    · exact ih h _ x hx
    · simp at hx; subst hx; simp [jmp]

theorem prog_admissible (s : Stmt) (h : s.Adm) : Admissible (prog s) := by
  intro x hx
  simp only [prog, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | hx
  · exact adm_code s h 0 x hx
  · subst hx; simp

theorem ofree_code : ∀ (s : Stmt), s.OFree → ∀ (o : ℕ), ∀ x ∈ s.code o, ∀ j q, x ≠ .oracle j q := by
  intro s
  induction s with
  | ins i => intro h o x hx; simp [code] at hx; subst hx; exact h
  | seq a b iha ihb =>
    intro h o x hx; simp only [code, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha h.1 _ x hx
    · exact ihb h.2 _ x hx
  | ifr r a b iha ihb =>
    intro h o x hx; simp only [code, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx | hx
    · subst hx; simp
    · exact ihb h.2 _ x hx
    · subst hx; simp [jmp]
    · exact iha h.1 _ x hx
  | ifp q q' a b iha ihb =>
    intro h o x hx; simp only [code, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx | hx
    · subst hx; simp
    · exact ihb h.2 _ x hx
    · subst hx; simp [jmp]
    · exact iha h.1 _ x hx
  | loop c n a ih =>
    intro h o x hx; simp only [code, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx | hx
    · subst hx; simp
    · exact ih h _ x hx
    · subst hx; simp
    · simp at hx; subst hx; simp [jmp]
  | whr r a ih =>
    intro h o x hx; simp only [code, List.mem_cons, List.mem_append] at hx
    rcases hx with hx | hx | hx
    · subst hx; simp
    · exact ih h _ x hx
    · simp at hx; subst hx; simp [jmp]

theorem prog_oracleFree (s : Stmt) (h : s.OFree) : OracleFree (prog s) := by
  intro x hx j q
  simp only [prog, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | hx
  · exact ofree_code s h 0 x hx j q
  · subst hx; simp

end Stmt

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Lib` -/

section

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

theorem State.ext' {s t : State} (h1 : s.pc = t.pc) (h2 : s.regs = t.regs) (h3 : s.ptrs = t.ptrs)
    (h4 : s.mem = t.mem) (h5 : s.gused = t.gused) (h6 : s.calls = t.calls)
    (h7 : s.work = t.work) : s = t := by
  cases s; cases t; simp_all

namespace Stmt

/-! ## Macros on top of the structured language

Pointer registers and real registers `≥ 1000` are reserved for the macros below; programs use
registers `< 1000`; pointer register `499` holds the base of the scratch regions. Scratch memory is organised in `RR = 32` interleaved regions below the base
cell `B`, held in pointer register `PB`: entry `i` of region `r` is the cell `B − (32 i + r)`. -/

/-- The number of interleaved regions. -/
def RR : ℕ := 32

/-- Pointer register holding the base cell of the scratch regions. -/
def PB : ℕ := 499
/-- Macro temporaries. -/
def T0 : ℕ := 1001
def T1 : ℕ := 1002
def T2 : ℕ := 1003
def T3 : ℕ := 1004
def TS : ℕ := 1009
/-- Real temporaries of the macros. -/
def RZ : ℕ := 1000
def R1 : ℕ := 1001
def RA : ℕ := 1002
def RC : ℕ := 1003

/-- The cell of entry `i` of region `r`. -/
def cell (B : ℤ) (r i : ℕ) : ℤ := B - ((i * RR + r : ℕ) : ℤ)

theorem cell_inj {B : ℤ} {r r' i i' : ℕ} (hr : r < RR) (hr' : r' < RR)
    (h : cell B r i = cell B r' i') : r = r' ∧ i = i' := by
  unfold cell at h
  have h2 : i * RR + r = i' * RR + r' := by omega
  have h3 : (i * RR + r) % RR = (i' * RR + r') % RR := by rw [h2]
  rw [Nat.mul_comm i, Nat.mul_comm i', Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h3
  subst h3
  refine ⟨rfl, ?_⟩
  have : i * RR = i' * RR := by omega
  exact Nat.eq_of_mul_eq_mul_right (by unfold RR; norm_num) this

theorem cell_ne_of_ne {B : ℤ} {r r' i i' : ℕ} (hr : r < RR) (hr' : r' < RR) (h : r ≠ r') :
    cell B r i ≠ cell B r' i' := fun h' => h (cell_inj hr hr' h').1

theorem cell_ne_of_ne' {B : ℤ} {r i i' : ℕ} (hr : r < RR) (h : i ≠ i') :
    cell B r i ≠ cell B r i' := fun h' => h (cell_inj hr hr h').2

theorem cell_le (B : ℤ) (r i : ℕ) : cell B r i ≤ B := by unfold cell; omega

/-- The value held in entry `i` of region `r`. -/
def rd (σ : State) (r i : ℕ) : ℝ := σ.mem (cell (σ.ptrs PB) r i)

/-! ### Elementary macros -/

/-- A no-op (one unit of work). -/
def skip : Stmt := ins (.core (.pcopy TS TS))

/-- `n` copies of an instruction, then `skip`. -/
def rep (i : Instr) : ℕ → Stmt
  | 0 => skip
  | n + 1 => seq (ins i) (rep i n)

theorem eval_skip (e : Env) (σ : State) : skip.eval e σ = bump σ 1 := by
  apply State.ext' <;> simp [skip, eval, exec, bump]

theorem eval_rep_pdec (e : Env) (q : ℕ) : ∀ (n : ℕ) (σ : State),
    (rep (.core (.pdec q)) n).eval e σ =
      { σ with ptrs := Function.update σ.ptrs q (σ.ptrs q - n), work := σ.work + (n + 1) } := by
  intro n
  induction n with
  | zero => intro σ; rw [rep, eval_skip]; apply State.ext' <;> simp [bump]
  | succ n ih =>
    intro σ
    simp only [rep, eval, ih, exec]
    apply State.ext' <;> simp
    · funext x; by_cases hx : x = q
      · subst hx; simp; ring
      · simp [hx]
    · omega

theorem eval_rep_pinc (e : Env) (q : ℕ) : ∀ (n : ℕ) (σ : State),
    (rep (.core (.pinc q)) n).eval e σ =
      { σ with ptrs := Function.update σ.ptrs q (σ.ptrs q + n), work := σ.work + (n + 1) } := by
  intro n
  induction n with
  | zero => intro σ; rw [rep, eval_skip]; apply State.ext' <;> simp [bump]
  | succ n ih =>
    intro σ
    simp only [rep, eval, ih, exec]
    apply State.ext' <;> simp
    · funext x; by_cases hx : x = q
      · subst hx; simp; ring
      · simp [hx]
    · omega

theorem rep_pfree (i : Instr) (q : ℕ) (hi : wp i ≠ some q) (hq : q ≠ TS) :
    ∀ n, (rep i n).PFree q := by
  intro n
  induction n with
  | zero => simp [rep, skip, PFree, wp]; exact fun h => hq h.symm
  | succ n ih => exact ⟨hi, ih⟩

/-! ### Loops -/

/-- `for c < n do a`: the counter starts at `0`. -/
def forN (c n : ℕ) (a : Stmt) : Stmt := seq (ins (.core (.pset c 0))) (loop c n a)

/-- Induction principle for loops. -/
theorem loop_induct (e : Env) (c n : ℕ) (a : Stmt) (hcn : c ≠ n) (hc : a.PFree c)
    (hn : a.PFree n) (σ : State) (P : ℕ → State → Prop) (h0 : P 0 σ)
    (hs : ∀ j τ, j < (σ.ptrs n - σ.ptrs c).toNat → P j τ → τ.ptrs c = σ.ptrs c + j →
      τ.ptrs n = σ.ptrs n → P (j + 1) (loopIter c (a.eval e) τ)) :
    ∃ τ, P (σ.ptrs n - σ.ptrs c).toNat τ ∧ τ.ptrs c = σ.ptrs c + (σ.ptrs n - σ.ptrs c).toNat ∧
      τ.ptrs n = σ.ptrs n ∧ (loop c n a).eval e σ = bump τ 1 := by
  set N := (σ.ptrs n - σ.ptrs c).toNat
  have key : ∀ j ≤ N, P j ((loopIter c (a.eval e))^[j] σ) ∧
      ((loopIter c (a.eval e))^[j] σ).ptrs c = σ.ptrs c + j ∧
      ((loopIter c (a.eval e))^[j] σ).ptrs n = σ.ptrs n := by
    intro j
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      refine ⟨hs j _ (by omega) h1 h2 h3, ?_, ?_⟩
      · simp only [loopIter, Function.update_self]
        rw [eval_ptrs_of e c a hc]; simp [bump, h2]; ring
      · simp only [loopIter]
        rw [Function.update_of_ne (Ne.symm hcn), eval_ptrs_of e n a hn]; simp [bump, h3]
  obtain ⟨h1, h2, h3⟩ := key N le_rfl
  exact ⟨_, h1, h2, h3, rfl⟩

/-- A `for` loop whose body acts on a state by a fixed rule `F j` (`j` the counter value). -/
theorem eval_forN (e : Env) (c n : ℕ) (a : Stmt) (hcn : c ≠ n) (hc : a.PFree c)
    (hn : a.PFree n) (σ : State) (P : ℕ → State → Prop)
    (h0 : P 0 { bump σ 1 with ptrs := Function.update σ.ptrs c 0 })
    (hs : ∀ j τ, j < (σ.ptrs n).toNat → P j τ → τ.ptrs c = j → τ.ptrs n = σ.ptrs n →
      P (j + 1) (loopIter c (a.eval e) τ)) :
    ∃ τ, P (σ.ptrs n).toNat τ ∧ τ.ptrs c = (σ.ptrs n).toNat ∧ τ.ptrs n = σ.ptrs n ∧
      (forN c n a).eval e σ = bump τ 1 := by
  set σ₀ : State := { bump σ 1 with ptrs := Function.update σ.ptrs c 0 } with hσ₀
  have e0 : (ins (.core (.pset c 0))).eval e σ = σ₀ := by
    apply State.ext' <;> simp [eval, exec, σ₀, bump]
  have hc0 : σ₀.ptrs c = 0 := by simp [σ₀]
  have hn0 : σ₀.ptrs n = σ.ptrs n := by simp [σ₀, Function.update_of_ne (Ne.symm hcn)]
  obtain ⟨τ, h1, h2, h3, h4⟩ := loop_induct e c n a hcn hc hn σ₀ P h0 (by
    intro j τ hj hP hτc hτn
    rw [hc0, hn0] at hj
    rw [hc0] at hτc
    rw [hn0] at hτn
    exact hs j τ (by simpa using hj) hP (by simpa using hτc) hτn)
  rw [hc0, hn0, sub_zero] at h1 h2
  rw [hn0] at h3
  refine ⟨τ, h1, by simpa using h2, h3, ?_⟩
  show (loop c n a).eval e ((ins (.core (.pset c 0))).eval e σ) = bump τ 1
  rw [e0, h4]

/-! ### Address computation, loads and stores -/

/-- `ptrs q := B − (32 · i + r)` where `i = ptrs iq`. Uses `T1`. -/
def addr (q r iq : ℕ) : Stmt :=
  seq (ins (.core (.pcopy q PB)))
    (seq (forN T1 iq (rep (.core (.pdec q)) RR)) (rep (.core (.pdec q)) r))

/-- The state inside the address loop. -/
def addrSt (σ : State) (q : ℕ) (B : ℤ) (j : ℕ) : State :=
  { σ with ptrs := Function.update (Function.update σ.ptrs q (B - ((j * RR : ℕ) : ℤ))) T1 j,
           work := σ.work + 2 + j * (RR + 4) }

/-- The state after the address computation. -/
def addrRes (σ : State) (q r iq : ℕ) : State :=
  { σ with
    ptrs := Function.update (Function.update σ.ptrs q (cell (σ.ptrs PB) r (σ.ptrs iq).toNat)) T1
      (σ.ptrs iq)
    work := σ.work + ((σ.ptrs iq).toNat * (RR + 4) + r + 4) }

theorem eval_addr (e : Env) (q r iq : ℕ) (hq : 1000 < q) (hqT : q ≠ T1) (hqS : q ≠ TS)
    (hi : iq < 1000) (σ : State) (hi0 : 0 ≤ σ.ptrs iq) :
    (addr q r iq).eval e σ = addrRes σ q r iq := by
  have hqi : q ≠ iq := by omega
  have hTi : T1 ≠ iq := by unfold T1; omega
  have hqB : q ≠ PB := by unfold PB; omega
  set B := σ.ptrs PB
  set σ₁ : State := { σ with ptrs := Function.update σ.ptrs q B, work := σ.work + 1 } with hσ₁
  have e1 : (ins (.core (.pcopy q PB))).eval e σ = σ₁ := by
    apply State.ext' <;> simp [eval, exec, σ₁, B]
  have hpf1 : (rep (.core (.pdec q)) RR).PFree T1 :=
    rep_pfree _ _ (by simp [wp]; exact hqT) (by unfold T1 TS; omega) RR
  have hpfi : (rep (.core (.pdec q)) RR).PFree iq :=
    rep_pfree _ _ (by simp [wp]; exact hqi) (by unfold TS; omega) RR
  have hiσ₁ : σ₁.ptrs iq = σ.ptrs iq := by simp [σ₁, Function.update_of_ne (Ne.symm hqi)]
  obtain ⟨τ, h1, h2, h3, h4⟩ := eval_forN e T1 iq _ hTi hpf1 hpfi σ₁
    (fun j τ => τ = addrSt σ q B j)
    (by apply State.ext' <;> simp [σ₁, bump, addrSt])
    (by
      intro j τ hj hP hc hn
      subst hP
      simp only [loopIter, bump, addrSt]
      rw [eval_rep_pdec]
      apply State.ext' <;> simp
      · funext x
        by_cases hx1 : x = T1
        · subst hx1; simp [Function.update_of_ne (Ne.symm hqT)]
        · by_cases hx2 : x = q
          · subst hx2; simp [Function.update_of_ne hqT]; push_cast; ring
          · simp [hx1, hx2]
      · ring)
  have hN : (σ₁.ptrs iq).toNat = (σ.ptrs iq).toNat := by rw [hiσ₁]
  rw [hN] at h1
  have hexp : (addr q r iq).eval e σ = (rep (.core (.pdec q)) r).eval e
      ((forN T1 iq (rep (.core (.pdec q)) RR)).eval e ((ins (.core (.pcopy q PB))).eval e σ)) :=
    rfl
  rw [hexp, e1, h4, h1]
  simp only [bump, addrSt, addrRes]
  rw [eval_rep_pdec]
  apply State.ext' <;> simp
  · funext x
    by_cases hx1 : x = T1
    · subst hx1; simp [Function.update_of_ne (Ne.symm hqT)]; omega
    · by_cases hx2 : x = q
      · subst hx2; simp [Function.update_of_ne hqT, cell, B]; push_cast; ring
      · simp [hx1, hx2]
  · ring

/-- `regs dst := (region r)[ptrs iq]`. -/
def ld (dst r iq : ℕ) : Stmt := seq (addr T0 r iq) (ins (.core (.load dst T0)))

/-- `(region r)[ptrs iq] := regs src`. -/
def st (r iq src : ℕ) : Stmt := seq (addr T0 r iq) (ins (.core (.store T0 src)))

theorem eval_ld (e : Env) (dst r iq : ℕ) (hi : iq < 1000) (σ : State) (hi0 : 0 ≤ σ.ptrs iq) :
    (ld dst r iq).eval e σ =
      { addrRes σ T0 r iq with
        regs := Function.update σ.regs dst (rd σ r (σ.ptrs iq).toNat)
        work := (addrRes σ T0 r iq).work + 1 } := by
  have h := eval_addr e T0 r iq (by unfold T0; omega) (by unfold T0 T1; omega)
    (by unfold T0 TS; omega) hi σ hi0
  show (ins (.core (.load dst T0))).eval e ((addr T0 r iq).eval e σ) = _
  rw [h]
  apply State.ext' <;> simp [eval, exec, addrRes, rd,
    Function.update_of_ne (show T0 ≠ T1 by unfold T0 T1; omega)]

theorem eval_st (e : Env) (r iq src : ℕ) (hi : iq < 1000) (σ : State) (hi0 : 0 ≤ σ.ptrs iq) :
    (st r iq src).eval e σ =
      { addrRes σ T0 r iq with
        mem := Function.update σ.mem (cell (σ.ptrs PB) r (σ.ptrs iq).toNat) (σ.regs src)
        work := (addrRes σ T0 r iq).work + 1 } := by
  have h := eval_addr e T0 r iq (by unfold T0; omega) (by unfold T0 T1; omega)
    (by unfold T0 TS; omega) hi σ hi0
  show (ins (.core (.store T0 src))).eval e ((addr T0 r iq).eval e σ) = _
  rw [h]
  apply State.ext' <;> simp [eval, exec, addrRes,
    Function.update_of_ne (show T0 ≠ T1 by unfold T0 T1; omega)]

/-! ### Pointer arithmetic -/

/-- `ptrs q := ptrs a + ptrs b` (for `ptrs b ≥ 0`). Uses `T2`. -/
def padd (q a b : ℕ) : Stmt :=
  seq (ins (.core (.pcopy q a))) (forN T2 b (ins (.core (.pinc q))))

/-- The state after `padd`. -/
def paddRes (σ : State) (q a b : ℕ) : State :=
  { σ with
    ptrs := Function.update (Function.update σ.ptrs q (σ.ptrs a + σ.ptrs b)) T2 (σ.ptrs b)
    work := σ.work + (4 * (σ.ptrs b).toNat + 3) }

theorem eval_padd (e : Env) (q a b : ℕ) (hq : q < 1000) (hb : b < 1000) (hqb : q ≠ b)
    (σ : State) (hb0 : 0 ≤ σ.ptrs b) : (padd q a b).eval e σ = paddRes σ q a b := by
  have hqT : q ≠ T2 := by unfold T2; omega
  have hbT : T2 ≠ b := by unfold T2; omega
  set σ₁ : State := { σ with ptrs := Function.update σ.ptrs q (σ.ptrs a), work := σ.work + 1 }
  have e1 : (ins (.core (.pcopy q a))).eval e σ = σ₁ := by
    apply State.ext' <;> simp [eval, exec, σ₁]
  have hb1 : σ₁.ptrs b = σ.ptrs b := by simp [σ₁, Function.update_of_ne (Ne.symm hqb)]
  obtain ⟨τ, h1, h2, h3, h4⟩ := eval_forN e T2 b (ins (.core (.pinc q))) hbT
    (by simp [PFree, wp]; exact hqT) (by simp [PFree, wp]; exact hqb) σ₁
    (fun j τ => τ = { σ with
      ptrs := Function.update (Function.update σ.ptrs q (σ.ptrs a + j)) T2 j
      work := σ.work + 2 + 4 * j })
    (by apply State.ext' <;> simp [σ₁, bump])
    (by
      intro j τ hj hP hc hn
      subst hP
      apply State.ext' <;> simp [loopIter, eval, exec, bump]
      · funext x
        by_cases hx1 : x = T2
        · subst hx1; simp [Function.update_of_ne (Ne.symm hqT)]
        · by_cases hx2 : x = q
          · subst hx2; simp [Function.update_of_ne hqT]; ring
          · simp [hx1, hx2]
      · ring)
  rw [hb1] at h1
  show (forN T2 b (ins (.core (.pinc q)))).eval e ((ins (.core (.pcopy q a))).eval e σ) = _
  rw [e1, h4, h1]
  apply State.ext' <;> simp [paddRes, bump]
  · funext x
    by_cases hx1 : x = T2
    · subst hx1; simp [Function.update_of_ne (Ne.symm hqT)]; omega
    · by_cases hx2 : x = q
      · subst hx2; simp [Function.update_of_ne hqT]; omega
      · simp [hx1, hx2]
  · ring

/-- `ptrs q := ptrs a · ptrs b` (for nonnegative values). Uses `T2`, `T3`. -/
def pmul (q a b : ℕ) : Stmt :=
  seq (ins (.core (.pset q 0))) (forN T2 a (forN T3 b (ins (.core (.pinc q)))))

theorem eval_pmul (e : Env) (q a b : ℕ) (hq : q < 1000) (ha : a < 1000) (hb : b < 1000)
    (hqa : q ≠ a) (hqb : q ≠ b) (σ : State) (ha0 : 0 ≤ σ.ptrs a) (hb0 : 0 ≤ σ.ptrs b) :
    ((pmul q a b).eval e σ).ptrs q = σ.ptrs a * σ.ptrs b ∧
      ((pmul q a b).eval e σ).work =
        σ.work + ((σ.ptrs a).toNat * (4 * (σ.ptrs b).toNat + 5) + 3) := by
  have hq2 : q ≠ T2 := by unfold T2; omega
  have hq3 : q ≠ T3 := by unfold T3; omega
  have h2a : T2 ≠ a := by unfold T2; omega
  have h3b : T3 ≠ b := by unfold T3; omega
  have h3a : T3 ≠ a := by unfold T3; omega
  have h23 : T2 ≠ T3 := by unfold T2 T3; omega
  have hb2 : b ≠ T2 := by unfold T2; omega
  set nb := (σ.ptrs b).toNat
  have hnb : σ.ptrs b = nb := by omega
  set σ₁ : State := { σ with ptrs := Function.update σ.ptrs q 0, work := σ.work + 1 }
  have e1 : (ins (.core (.pset q 0))).eval e σ = σ₁ := by
    apply State.ext' <;> simp [eval, exec, σ₁]
  -- the inner loop
  have inner : ∀ τ : State, τ.ptrs b = σ.ptrs b →
      ((forN T3 b (ins (.core (.pinc q)))).eval e τ).ptrs q = τ.ptrs q + nb ∧
      ((forN T3 b (ins (.core (.pinc q)))).eval e τ).work = τ.work + (4 * nb + 2) ∧
      ((forN T3 b (ins (.core (.pinc q)))).eval e τ).ptrs b = σ.ptrs b := by
    intro τ hτb
    obtain ⟨τ', h1, h2, h3, h4⟩ := eval_forN e T3 b (ins (.core (.pinc q))) h3b
      (by simp [PFree, wp]; exact hq3) (by simp [PFree, wp]; exact hqb) τ
      (fun j τ' => τ'.ptrs q = τ.ptrs q + j ∧ τ'.work = τ.work + 1 + 4 * j)
      (by simp [bump, Function.update_of_ne hq3])
      (by
        intro j τ'' hj hP hc hn
        simp only [loopIter, eval, exec, bump, Function.update_self]
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne hq3, Function.update_self, hP.1]; push_cast; ring
        · rw [hP.2]; ring)
    rw [h4, hτb] at *
    refine ⟨?_, ?_, ?_⟩
    · simp only [bump]; rw [h1.1]
    · simp only [bump]; rw [h1.2]; ring
    · simp only [bump]; rw [h3, hτb]
  obtain ⟨τ, h1, h2, h3, h4⟩ := eval_forN e T2 a (forN T3 b (ins (.core (.pinc q)))) h2a
    (by simp [forN, PFree, wp, T2, T3]; omega)
    (by simp [forN, PFree, wp, T2, T3]; omega) σ₁
    (fun j τ => τ.ptrs q = nb * j ∧ τ.ptrs b = σ.ptrs b ∧
      τ.work = σ.work + 2 + j * (4 * nb + 5))
    (by
      refine ⟨by simp [σ₁, bump, Function.update_of_ne hq2], ?_, by simp [σ₁, bump]⟩
      simp [σ₁, bump, Function.update_of_ne hb2, Function.update_of_ne (Ne.symm hqb)])
    (by
      intro j τ hj hP hc hn
      obtain ⟨p1, p2, p3⟩ := hP
      obtain ⟨i1, i2, i3⟩ := inner (bump τ 1) (by simp [bump, p2])
      simp only [loopIter]
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne hq2, i1]; simp [bump, p1]; ring
      · rw [Function.update_of_ne hb2, i3]
      · rw [i2]; simp [bump, p3]; ring)
  have ha1 : σ₁.ptrs a = σ.ptrs a := by simp [σ₁, Function.update_of_ne (Ne.symm hqa)]
  rw [ha1] at h1
  have hexp : (pmul q a b).eval e σ = (forN T2 a (forN T3 b (ins (.core (.pinc q))))).eval e
      ((ins (.core (.pset q 0))).eval e σ) := rfl
  rw [hexp, e1, h4]
  refine ⟨?_, ?_⟩
  · simp only [bump]; rw [h1.1]; rw [Int.toNat_of_nonneg ha0, hnb]; ring
  · simp only [bump]; rw [h1.2.2]; ring


/-! ### Further macros -/

/-- A pointer temporary holding `0`. -/
def TZ : ℕ := 1005

/-- `ptrs dst := max (ptrs p) 0`. Uses `TZ`. -/
def pnat (dst p : ℕ) : Stmt :=
  seq (ins (.core (.pset TZ 0)))
    (ifp p TZ (ins (.core (.pset dst 0))) (ins (.core (.pcopy dst p))))

theorem eval_pnat (e : Env) (dst p : ℕ) (hd : dst < 1000) (hp : p < 1000) (σ : State) :
    (pnat dst p).eval e σ =
      { σ with
        ptrs := Function.update (Function.update σ.ptrs TZ 0) dst ((σ.ptrs p).toNat : ℤ)
        work := σ.work + (if σ.ptrs p ≤ 0 then 3 else 4) } := by
  have hpT : p ≠ TZ := by unfold TZ; omega
  have hdT : dst ≠ TZ := by unfold TZ; omega
  show (ifp p TZ _ _).eval e ((ins (.core (.pset TZ 0))).eval e σ) = _
  have hs0 : (ins (.core (.pset TZ 0))).eval e σ =
      { σ with ptrs := Function.update σ.ptrs TZ 0, work := σ.work + 1 } := by
    apply State.ext' <;> simp [eval, exec]
  rw [hs0]
  by_cases h : σ.ptrs p ≤ 0
  · have h' : (σ.ptrs p).toNat = 0 := by omega
    apply State.ext' <;> simp [eval, exec, bump, h, h', Function.update_of_ne hpT]
  · have h' : ((σ.ptrs p).toNat : ℤ) = σ.ptrs p := by omega
    apply State.ext' <;> simp [eval, exec, bump, h, h', Function.update_of_ne hpT]

/-- `ptrs q := −1 − ptrs a` (for `ptrs a ≥ 0`). Uses `T2`. -/
def pneg (q a : ℕ) : Stmt :=
  seq (ins (.core (.pset q (-1)))) (forN T2 a (ins (.core (.pdec q))))

theorem eval_pneg (e : Env) (q a : ℕ) (hq : q < 1000) (ha : a < 1000) (hqa : q ≠ a)
    (σ : State) (ha0 : 0 ≤ σ.ptrs a) : (pneg q a).eval e σ =
      { σ with
        ptrs := Function.update (Function.update σ.ptrs q (-1 - σ.ptrs a)) T2 (σ.ptrs a)
        work := σ.work + (4 * (σ.ptrs a).toNat + 3) } := by
  have hqT : q ≠ T2 := by unfold T2; omega
  have haT : T2 ≠ a := by unfold T2; omega
  set σ₁ : State := { σ with ptrs := Function.update σ.ptrs q (-1), work := σ.work + 1 }
  have e1 : (ins (.core (.pset q (-1)))).eval e σ = σ₁ := by
    apply State.ext' <;> simp [eval, exec, σ₁]
  have ha1 : σ₁.ptrs a = σ.ptrs a := by simp [σ₁, Function.update_of_ne (Ne.symm hqa)]
  obtain ⟨τ, h1, h2, h3, h4⟩ := eval_forN e T2 a (ins (.core (.pdec q))) haT
    (by simp [PFree, wp]; exact hqT) (by simp [PFree, wp]; exact hqa) σ₁
    (fun j τ => τ = { σ with
      ptrs := Function.update (Function.update σ.ptrs q (-1 - j)) T2 j
      work := σ.work + 2 + 4 * j })
    (by apply State.ext' <;> simp [σ₁, bump])
    (by
      intro j τ hj hP hc hn
      subst hP
      apply State.ext' <;> simp [loopIter, eval, exec, bump]
      · funext x
        by_cases hx1 : x = T2
        · subst hx1; simp [Function.update_of_ne (Ne.symm hqT)]
        · by_cases hx2 : x = q
          · subst hx2; simp [Function.update_of_ne hqT]; ring
          · simp [hx1, hx2]
      · ring)
  rw [ha1] at h1
  show (forN T2 a (ins (.core (.pdec q)))).eval e ((ins (.core (.pset q (-1)))).eval e σ) = _
  rw [e1, h4, h1]
  apply State.ext' <;> simp [bump]
  · funext x
    by_cases hx1 : x = T2
    · subst hx1; simp [Function.update_of_ne (Ne.symm hqT)]; omega
    · by_cases hx2 : x = q
      · subst hx2; simp [Function.update_of_ne hqT]; omega
      · simp [hx1, hx2]
  · ring

/-- `regs dst := (ptrs a).toNat`. Uses `R1`, `T2`. -/
def ofNat (dst a : ℕ) : Stmt :=
  seq (ins (.core (.const dst 0)))
    (seq (ins (.core (.const R1 1))) (forN T2 a (ins (.core (.add dst dst R1)))))

theorem eval_ofNat (e : Env) (dst a : ℕ) (hd : dst < 1000) (ha : a < 1000) (σ : State) :
    (ofNat dst a).eval e σ =
      { σ with
        regs := Function.update (Function.update σ.regs R1 1) dst ((σ.ptrs a).toNat : ℝ)
        ptrs := Function.update σ.ptrs T2 ((σ.ptrs a).toNat : ℤ)
        work := σ.work + (4 * (σ.ptrs a).toNat + 4) } := by
  have hdR : dst ≠ R1 := by unfold R1; omega
  have haT : T2 ≠ a := by unfold T2; omega
  set σ₂ : State :=
    { σ with
      regs := Function.update (Function.update σ.regs dst 0) R1 1
      work := σ.work + 2 }
  have e2 : (seq (ins (.core (.const dst 0))) (ins (.core (.const R1 1)))).eval e σ = σ₂ := by
    apply State.ext' <;> simp [eval, exec, σ₂]
  have ha2 : σ₂.ptrs a = σ.ptrs a := rfl
  obtain ⟨τ, h1, h2, h3, h4⟩ := eval_forN e T2 a (ins (.core (.add dst dst R1))) haT
    (by simp [PFree, wp]) (by simp [PFree, wp]) σ₂
    (fun j τ => τ = { σ with
      regs := Function.update (Function.update σ.regs R1 1) dst (j : ℝ)
      ptrs := Function.update σ.ptrs T2 j
      work := σ.work + 3 + 4 * j })
    (by
      apply State.ext' <;> simp [σ₂, bump]
      funext x
      by_cases hx1 : x = dst
      · subst hx1; simp [Function.update_of_ne hdR]
      · by_cases hx2 : x = R1
        · subst hx2; simp [Function.update_of_ne (Ne.symm hdR)]
        · simp [hx1, hx2])
    (by
      intro j τ hj hP hc hn
      subst hP
      apply State.ext' <;> simp [loopIter, eval, exec, bump]
      · funext x
        by_cases hx1 : x = dst
        · subst hx1; simp [Function.update_of_ne (Ne.symm hdR)]
        · simp [hx1]
      · ring)
  rw [ha2] at h1
  have hexp : (ofNat dst a).eval e σ = (forN T2 a (ins (.core (.add dst dst R1)))).eval e
      ((seq (ins (.core (.const dst 0))) (ins (.core (.const R1 1)))).eval e σ) := rfl
  rw [hexp, e2, h4, h1]
  apply State.ext' <;> simp [bump]
  ring

/-- `regs dst := regs src`. Uses `RZ`. -/
def rcopy (dst src : ℕ) : Stmt :=
  seq (ins (.core (.const RZ 0))) (ins (.core (.add dst src RZ)))

theorem eval_rcopy (e : Env) (dst src : ℕ) (hs : src < 1000) (σ : State) :
    (rcopy dst src).eval e σ =
      { σ with
        regs := Function.update (Function.update σ.regs RZ 0) dst (σ.regs src)
        work := σ.work + 2 } := by
  have hsR : src ≠ RZ := by unfold RZ; omega
  apply State.ext' <;> simp [rcopy, eval, exec, Function.update_of_ne hsR]

/-- `ptrs q := ⌈regs r⌉₊`. Uses `RZ`, `RA`, `R1`. -/
def ceilM (q r : ℕ) : Stmt :=
  seq (ins (.core (.const RZ 0))) (seq (ins (.core (.add RA r RZ)))
    (seq (ins (.core (.const R1 1))) (seq (ins (.core (.pset q 0)))
      (whr RA (seq (ins (.core (.sub RA RA R1))) (ins (.core (.pinc q))))))))

/-- The body of the `ceilM` loop. -/
def ceilBody (q : ℕ) : Stmt := seq (ins (.core (.sub RA RA R1))) (ins (.core (.pinc q)))

/-- The state after the set-up of `ceilM` and `j` rounds. -/
def ceilSt (σ : State) (q r j : ℕ) : State :=
  { σ with
    regs := Function.update (Function.update (Function.update σ.regs RZ 0) RA (σ.regs r - j)) R1 1
    ptrs := Function.update σ.ptrs q j
    work := σ.work + 4 + 4 * j }

theorem ceilSt_iter (e : Env) (q r : ℕ) (hq : q < 1000) (hr : r < 1000) (σ : State) :
    ∀ j ≤ ⌈σ.regs r⌉₊, (wIter RA ((ceilBody q).eval e))^[j] (ceilSt σ q r 0) = ceilSt σ q r j := by
  have hRA1 : RA ≠ R1 := by unfold RA R1; omega
  have hRAZ : RA ≠ RZ := by unfold RA RZ; omega
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hpos : ¬ (ceilSt σ q r j).regs RA ≤ 0 := by
      have : (j : ℝ) < σ.regs r := Nat.lt_ceil.1 (by omega)
      simp [ceilSt, Function.update_of_ne hRA1]
      linarith
    simp only [wIter, if_neg hpos]
    apply State.ext' <;> simp [ceilSt, ceilBody, eval, exec, bump, Function.update_of_ne hRA1]
    · funext x
      by_cases hx1 : x = RA
      · subst hx1; simp [Function.update_of_ne hRA1]; ring
      · simp [Function.update_apply, hx1]
    · omega

theorem eval_ceilM (e : Env) (q r : ℕ) (hq : q < 1000) (hr : r < 1000) (σ : State) :
    (ceilM q r).eval e σ = bump (ceilSt σ q r ⌈σ.regs r⌉₊) 1 ∧ (ceilM q r).Fits e σ := by
  have hrZ : r ≠ RZ := by unfold RZ; omega
  have hRA1 : RA ≠ R1 := by unfold RA R1; omega
  have hRAZ : RA ≠ RZ := by unfold RA RZ; omega
  have h4 : (seq (ins (.core (.const RZ 0))) (seq (ins (.core (.add RA r RZ)))
      (seq (ins (.core (.const R1 1))) (ins (.core (.pset q 0)))))).eval e σ = ceilSt σ q r 0 := by
    apply State.ext' <;> simp [eval, exec, ceilSt, Function.update_of_ne hrZ]
  have hit := ceilSt_iter e q r hq hr σ ⌈σ.regs r⌉₊ le_rfl
  have hstop : ((wIter RA ((ceilBody q).eval e))^[⌈σ.regs r⌉₊] (ceilSt σ q r 0)).regs RA ≤ 0 := by
    rw [hit]
    simp [ceilSt, Function.update_of_ne hRA1]
    exact Nat.le_ceil _
  have hexp : (ceilM q r).eval e σ = (whr RA (ceilBody q)).eval e
      ((seq (ins (.core (.const RZ 0))) (seq (ins (.core (.add RA r RZ)))
      (seq (ins (.core (.const R1 1))) (ins (.core (.pset q 0)))))).eval e σ) := rfl
  refine ⟨?_, ?_⟩
  · rw [hexp, h4, eval_whr_of e RA (ceilBody q) _ _ hstop, hit]
  · refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    show (whr RA (ceilBody q)).Fits e
      ((seq (ins (.core (.const RZ 0))) (seq (ins (.core (.add RA r RZ)))
      (seq (ins (.core (.const R1 1))) (ins (.core (.pset q 0)))))).eval e σ)
    rw [h4]
    exact ⟨_, hstop, fun _ _ _ => ⟨trivial, trivial⟩⟩

end Stmt
end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_HL` -/

section

/-!
# A small high-level language compiled to the structured machine language

Registers `< 500` are user registers (pointer register `499 = PB` holds the base of the scratch
regions); registers `500 … 999` are temporaries of the compiler; registers `≥ 1000` belong to
the macros.
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt

/-- Natural-number expressions (`bv i` is a bound variable, de Bruijn index `i`). -/
inductive NE : Type
  | lit : ℕ → NE
  | var : ℕ → NE
  | bv : ℕ → NE
  | add : NE → NE → NE
  | mul : NE → NE → NE

/-- Extending an environment of bound variables. -/
def cons (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i + 1 => f i

/-- Bound variables `i < n` are held in pointer registers `rv i < t`. -/
def BV (n : ℕ) (rv ev : ℕ → ℕ) (t : ℕ) (σ : State) : Prop :=
  ∀ i < n, rv i < t ∧ σ.ptrs (rv i) = ev i

/-- The effect of compiled pointer code: pointer register `dst` receives `v`; registers `< t`
are otherwise unchanged. -/
structure NRes (t dst : ℕ) (σ τ : State) (v : ℤ) (w : ℕ) : Prop where
  dst_eq : τ.ptrs dst = v
  ptrs_eq : ∀ j < t, j ≠ dst → τ.ptrs j = σ.ptrs j
  regs_eq : ∀ j < t, τ.regs j = σ.regs j
  mem_eq : τ.mem = σ.mem
  gused_eq : τ.gused = σ.gused
  calls_eq : τ.calls = σ.calls
  work_eq : τ.work = σ.work + w

/-- The effect of compiled real code: real register `dst` receives `v`; registers `< t` are
otherwise unchanged. -/
structure RRes (t dst : ℕ) (σ τ : State) (v : ℝ) (w : ℕ) : Prop where
  dst_eq : τ.regs dst = v
  regs_eq : ∀ j < t, j ≠ dst → τ.regs j = σ.regs j
  ptrs_eq : ∀ j < t, τ.ptrs j = σ.ptrs j
  mem_eq : τ.mem = σ.mem
  gused_eq : τ.gused = σ.gused
  calls_eq : τ.calls = σ.calls
  work_eq : τ.work = σ.work + w

/-- No `while` loop. -/
def Stmt.NoW : Stmt → Prop
  | .ins _ => True
  | .seq a b => a.NoW ∧ b.NoW
  | .ifr _ a b => a.NoW ∧ b.NoW
  | .ifp _ _ a b => a.NoW ∧ b.NoW
  | .loop _ _ a => a.NoW
  | .whr _ _ => False

theorem Stmt.fits_of_noW (e : Env) : ∀ (s : Stmt), s.NoW → ∀ σ, s.Fits e σ := by
  intro s
  induction s with
  | ins i => intro _ _; trivial
  | seq a b iha ihb => intro h σ; exact ⟨iha h.1 σ, ihb h.2 _⟩
  | ifr r a b iha ihb =>
    intro h σ; simp only [Fits]; split_ifs
    · exact iha h.1 _
    · exact ihb h.2 _
  | ifp q q' a b iha ihb =>
    intro h σ; simp only [Fits]; split_ifs
    · exact iha h.1 _
    · exact ihb h.2 _
  | loop c n a ih => intro h σ j _; exact ih h _
  | whr r a _ => intro h; exact h.elim

namespace NE

/-- Value of a natural-number expression. -/
def den (σ : State) (ev : ℕ → ℕ) : NE → ℕ
  | lit c => c
  | var p => (σ.ptrs p).toNat
  | bv i => ev i
  | add a b => a.den σ ev + b.den σ ev
  | mul a b => a.den σ ev * b.den σ ev

/-- Temporaries needed above the base. -/
def need : NE → ℕ
  | lit _ => 0
  | var _ => 0
  | bv _ => 0
  | add a b => max a.need b.need + 2
  | mul a b => max a.need b.need + 2

/-- Variables are user registers; bound variables are in scope. -/
def ok (n : ℕ) : NE → Prop
  | lit _ => True
  | var p => p < 500
  | bv i => i < n
  | add a b => a.ok n ∧ b.ok n
  | mul a b => a.ok n ∧ b.ok n

/-- Code computing the expression into pointer register `dst` with temporaries `≥ t`. -/
def comp (dst t : ℕ) (rv : ℕ → ℕ) : NE → Stmt
  | lit c => .ins (.core (.pset dst c))
  | var p => pnat dst p
  | bv i => .ins (.core (.pcopy dst (rv i)))
  | add a b => .seq (a.comp t (t + 2) rv) (.seq (b.comp (t + 1) (t + 2) rv) (padd dst t (t + 1)))
  | mul a b => .seq (a.comp t (t + 2) rv) (.seq (b.comp (t + 1) (t + 2) rv) (pmul dst t (t + 1)))

/-- Work of the compiled code. -/
def cost (σ : State) (ev : ℕ → ℕ) : NE → ℕ
  | lit _ => 1
  | var p => if σ.ptrs p ≤ 0 then 3 else 4
  | bv _ => 1
  | add a b => a.cost σ ev + b.cost σ ev + (4 * b.den σ ev + 3)
  | mul a b => a.cost σ ev + b.cost σ ev + (a.den σ ev * (4 * b.den σ ev + 5) + 3)

theorem den_congr {σ τ : State} (hp : ∀ p < 500, σ.ptrs p = τ.ptrs p) (n : ℕ) (ev : ℕ → ℕ) :
    ∀ e : NE, e.ok n → e.den σ ev = e.den τ ev ∧ e.cost σ ev = e.cost τ ev := by
  intro e
  induction e with
  | lit c => intro _; exact ⟨rfl, rfl⟩
  | var p => intro h; simp only [ok] at h; simp [den, cost, hp p h]
  | bv i => intro _; exact ⟨rfl, rfl⟩
  | add a b iha ihb =>
    intro h; obtain ⟨h1, h2⟩ := iha h.1; obtain ⟨h3, h4⟩ := ihb h.2
    simp [den, cost, h1, h2, h3, h4]
  | mul a b iha ihb =>
    intro h; obtain ⟨h1, h2⟩ := iha h.1; obtain ⟨h3, h4⟩ := ihb h.2
    simp [den, cost, h1, h2, h3, h4]

end NE

theorem pmul_frame (E : Env) (q a b : ℕ) (σ : State) :
    (∀ j, j ≠ q → j ≠ T2 → j ≠ T3 → ((pmul q a b).eval E σ).ptrs j = σ.ptrs j) ∧
    ((pmul q a b).eval E σ).regs = σ.regs ∧ ((pmul q a b).eval E σ).mem = σ.mem ∧
    ((pmul q a b).eval E σ).gused = σ.gused ∧ ((pmul q a b).eval E σ).calls = σ.calls := by
  refine ⟨fun j h1 h2 h3 => eval_ptrs_of E j _ ?_ σ, ?_, eval_mem_of E _ ?_ σ,
    eval_gused_of E _ ?_ σ, eval_calls_of E _ ?_ σ⟩
  · simp [pmul, forN, PFree, wp, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  · funext r; exact eval_regs_of E r _ (by simp [pmul, forN, RFree, wr]) σ
  · simp [pmul, forN, MFree]
  · simp [pmul, forN, GFree]
  · simp [pmul, forN, OFree]

namespace NE

theorem comp_spec (E : Env) : ∀ (e : NE) (n t dst : ℕ) (rv ev : ℕ → ℕ) (σ : State),
    e.ok n → t + e.need ≤ 1000 → dst < t → 500 ≤ t → BV n rv ev t σ →
    NRes t dst σ ((e.comp dst t rv).eval E σ) (e.den σ ev) (e.cost σ ev) := by
  intro e
  induction e with
  | lit c =>
    intro n t dst rv ev σ _ _ hdst _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [comp, eval, exec, den, cost]
    intro j _ hj; simp [Function.update_of_ne hj]
  | var p =>
    intro n t dst rv ev σ hok hneed hdst ht _
    simp only [ok] at hok
    rw [show (var p).comp dst t rv = pnat dst p from rfl, eval_pnat E dst p (by omega) (by omega)]
    have hdT : dst ≠ TZ := by unfold TZ; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [den, cost]
    intro j hj hjd
    rw [Function.update_of_ne hjd, Function.update_of_ne (show j ≠ TZ by unfold TZ; omega)]
  | bv i =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [ok] at hok
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [comp, eval, exec, den, cost]
    · exact (hbv i hok).2
    · intro j _ hj; simp [Function.update_of_ne hj]
  | add a b iha ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [need] at hneed
    have hA := iha n (t + 2) t rv ev σ hok.1 (by omega) (by omega) (by omega)
      (fun i hi => ⟨by have := (hbv i hi).1; omega, (hbv i hi).2⟩)
    have hbv1 : BV n rv ev (t + 2) ((a.comp t (t + 2) rv).eval E σ) := fun i hi => by
      have h := hbv i hi
      refine ⟨by omega, ?_⟩
      rw [hA.ptrs_eq _ (by omega) (by omega)]; exact h.2
    have hB := ihb n (t + 2) (t + 1) rv ev _ hok.2 (by omega) (by omega) (by omega) hbv1
    have hc := den_congr (σ := (a.comp t (t + 2) rv).eval E σ) (τ := σ)
      (fun p hp => hA.ptrs_eq p (by omega) (by omega)) n ev b hok.2
    have h2t : ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ)).ptrs t =
        a.den σ ev := by
      rw [hB.ptrs_eq t (by omega) (by omega)]; exact hA.dst_eq
    have h2t1 : ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ)).ptrs
        (t + 1) = b.den σ ev := by rw [hB.dst_eq, hc.1]
    have hP := eval_padd E dst t (t + 1) (by omega) (by omega) (by omega)
      ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ))
      (by rw [h2t1]; positivity)
    have hexp : ((NE.add a b).comp dst t rv).eval E σ = (padd dst t (t + 1)).eval E
        ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ)) := rfl
    rw [hexp, hP]
    have hdT : dst ≠ T2 := by unfold T2; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [paddRes]
      rw [Function.update_of_ne hdT, Function.update_self, h2t, h2t1, den]; push_cast; ring
    · intro j hj hjd
      simp only [paddRes]
      rw [Function.update_of_ne (show j ≠ T2 by unfold T2; omega), Function.update_of_ne hjd,
        hB.ptrs_eq j (by omega) (by omega), hA.ptrs_eq j (by omega) (by omega)]
    · intro j hj; simp only [paddRes]; rw [hB.regs_eq j (by omega), hA.regs_eq j (by omega)]
    · simp only [paddRes]; rw [hB.mem_eq, hA.mem_eq]
    · simp only [paddRes]; rw [hB.gused_eq, hA.gused_eq]
    · simp only [paddRes]; rw [hB.calls_eq, hA.calls_eq]
    · simp only [paddRes, cost]; rw [hB.work_eq, hA.work_eq, h2t1, hc.2]; simp; ring
  | mul a b iha ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [need] at hneed
    have hA := iha n (t + 2) t rv ev σ hok.1 (by omega) (by omega) (by omega)
      (fun i hi => ⟨by have := (hbv i hi).1; omega, (hbv i hi).2⟩)
    have hbv1 : BV n rv ev (t + 2) ((a.comp t (t + 2) rv).eval E σ) := fun i hi => by
      have h := hbv i hi
      refine ⟨by omega, ?_⟩
      rw [hA.ptrs_eq _ (by omega) (by omega)]; exact h.2
    have hB := ihb n (t + 2) (t + 1) rv ev _ hok.2 (by omega) (by omega) (by omega) hbv1
    have hc := den_congr (σ := (a.comp t (t + 2) rv).eval E σ) (τ := σ)
      (fun p hp => hA.ptrs_eq p (by omega) (by omega)) n ev b hok.2
    have h2t : ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ)).ptrs t =
        a.den σ ev := by
      rw [hB.ptrs_eq t (by omega) (by omega)]; exact hA.dst_eq
    have h2t1 : ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ)).ptrs
        (t + 1) = b.den σ ev := by rw [hB.dst_eq, hc.1]
    obtain ⟨hv, hw⟩ := eval_pmul E dst t (t + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ))
      (by rw [h2t]; positivity) (by rw [h2t1]; positivity)
    obtain ⟨f1, f2, f3, f4, f5⟩ := pmul_frame E dst t (t + 1)
      ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ))
    have hexp : ((NE.mul a b).comp dst t rv).eval E σ = (pmul dst t (t + 1)).eval E
        ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ)) := rfl
    rw [hexp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv, h2t, h2t1, den]; push_cast; ring
    · intro j hj hjd
      rw [f1 j hjd (by unfold T2; omega) (by unfold T3; omega),
        hB.ptrs_eq j (by omega) (by omega), hA.ptrs_eq j (by omega) (by omega)]
    · intro j hj; rw [f2, hB.regs_eq j (by omega), hA.regs_eq j (by omega)]
    · rw [f3, hB.mem_eq, hA.mem_eq]
    · rw [f4, hB.gused_eq, hA.gused_eq]
    · rw [f5, hB.calls_eq, hA.calls_eq]
    · rw [hw, cost, hB.work_eq, hA.work_eq, h2t, h2t1, hc.2]; simp; ring

end NE

theorem BV.mono {n : ℕ} {rv ev : ℕ → ℕ} {t t' : ℕ} {σ τ : State} (h : BV n rv ev t σ)
    (hp : ∀ x < t, τ.ptrs x = σ.ptrs x) (ht : t ≤ t') : BV n rv ev t' τ := fun i hi =>
  ⟨by have := (h i hi).1; omega, by rw [hp _ (h i hi).1]; exact (h i hi).2⟩

@[simp] theorem bump_regs (s : State) (w : ℕ) : (bump s w).regs = s.regs := rfl
@[simp] theorem bump_ptrs (s : State) (w : ℕ) : (bump s w).ptrs = s.ptrs := rfl
@[simp] theorem bump_mem (s : State) (w : ℕ) : (bump s w).mem = s.mem := rfl
@[simp] theorem bump_gused (s : State) (w : ℕ) : (bump s w).gused = s.gused := rfl
@[simp] theorem bump_calls (s : State) (w : ℕ) : (bump s w).calls = s.calls := rfl
@[simp] theorem bump_work (s : State) (w : ℕ) : (bump s w).work = s.work + w := rfl

/-- Real expressions (`sum n b` binds a new de Bruijn variable in `b`). -/
inductive RE : Type
  | lit : ℚ → RE
  | var : ℕ → RE
  | arr : ℕ → NE → RE
  | cel : NE → RE
  | pt : NE → RE
  | nat : NE → RE
  | add : RE → RE → RE
  | sub : RE → RE → RE
  | mul : RE → RE → RE
  | div : RE → RE → RE
  | sqrt : RE → RE
  | exp : RE → RE
  | log : RE → RE
  | ifle : RE → RE → RE → RE
  | ifn : NE → NE → RE → RE → RE
  | sum : NE → RE → RE

namespace RE

/-- Value of a real expression. -/
def den (σ : State) : RE → (ℕ → ℕ) → ℝ
  | lit q, _ => (q : ℝ)
  | var x, _ => σ.regs x
  | arr j i, ev => σ.mem (cell (σ.ptrs PB) j (i.den σ ev))
  | cel i, ev => σ.mem (i.den σ ev : ℤ)
  | pt i, ev => σ.mem (-1 - (i.den σ ev : ℤ))
  | nat i, ev => (i.den σ ev : ℝ)
  | add a b, ev => a.den σ ev + b.den σ ev
  | sub a b, ev => a.den σ ev - b.den σ ev
  | mul a b, ev => a.den σ ev * b.den σ ev
  | div a b, ev => a.den σ ev / b.den σ ev
  | sqrt a, ev => Real.sqrt (a.den σ ev)
  | exp a, ev => Real.exp (a.den σ ev)
  | log a, ev => Real.log (a.den σ ev)
  | ifle c a b, ev => if c.den σ ev ≤ 0 then a.den σ ev else b.den σ ev
  | ifn i j a b, ev => if i.den σ ev ≤ j.den σ ev then a.den σ ev else b.den σ ev
  | sum m b, ev => ∑ v ∈ Finset.range (m.den σ ev), b.den σ (cons v ev)

/-- Temporaries needed above the base. -/
def need : RE → ℕ
  | lit _ => 0
  | var _ => 0
  | arr _ i => i.need + 1
  | cel i => i.need + 1
  | pt i => i.need + 2
  | nat i => i.need + 1
  | add a b => max a.need b.need + 2
  | sub a b => max a.need b.need + 2
  | mul a b => max a.need b.need + 2
  | div a b => max a.need b.need + 2
  | sqrt a => a.need + 1
  | exp a => a.need + 1
  | log a => a.need + 1
  | ifle c a b => max c.need (max a.need b.need) + 1
  | ifn i j a b => max (max i.need j.need) (max a.need b.need) + 2
  | sum m b => max m.need b.need + 2

/-- Well-formedness. -/
def ok (n : ℕ) : RE → Prop
  | lit _ => True
  | var x => x < 500
  | arr j i => j < RR ∧ i.ok n
  | cel i => i.ok n
  | pt i => i.ok n
  | nat i => i.ok n
  | add a b => a.ok n ∧ b.ok n
  | sub a b => a.ok n ∧ b.ok n
  | mul a b => a.ok n ∧ b.ok n
  | div a b => a.ok n ∧ b.ok n
  | sqrt a => a.ok n
  | exp a => a.ok n
  | log a => a.ok n
  | ifle c a b => c.ok n ∧ a.ok n ∧ b.ok n
  | ifn i j a b => i.ok n ∧ j.ok n ∧ a.ok n ∧ b.ok n
  | sum m b => m.ok n ∧ b.ok (n + 1)

/-- Code computing the expression into real register `dst` with temporaries `≥ t`. -/
def comp (dst t : ℕ) (rv : ℕ → ℕ) : RE → Stmt
  | lit q => .ins (.core (.const dst (q : ℝ)))
  | var x => rcopy dst x
  | arr j i => .seq (i.comp t (t + 1) rv) (ld dst j t)
  | cel i => .seq (i.comp t (t + 1) rv) (.ins (.core (.load dst t)))
  | pt i => .seq (i.comp t (t + 2) rv) (.seq (pneg (t + 1) t) (.ins (.core (.load dst (t + 1)))))
  | nat i => .seq (i.comp t (t + 1) rv) (ofNat dst t)
  | add a b => .seq (a.comp t (t + 2) rv)
      (.seq (b.comp (t + 1) (t + 2) rv) (.ins (.core (.add dst t (t + 1)))))
  | sub a b => .seq (a.comp t (t + 2) rv)
      (.seq (b.comp (t + 1) (t + 2) rv) (.ins (.core (.sub dst t (t + 1)))))
  | mul a b => .seq (a.comp t (t + 2) rv)
      (.seq (b.comp (t + 1) (t + 2) rv) (.ins (.core (.mul dst t (t + 1)))))
  | div a b => .seq (a.comp t (t + 2) rv)
      (.seq (b.comp (t + 1) (t + 2) rv) (.ins (.core (.div dst t (t + 1)))))
  | sqrt a => .seq (a.comp t (t + 1) rv) (.ins (.sqrt dst t))
  | exp a => .seq (a.comp t (t + 1) rv) (.ins (.exp dst t))
  | log a => .seq (a.comp t (t + 1) rv) (.ins (.log dst t))
  | ifle c a b => .seq (c.comp t (t + 1) rv) (.ifr t (a.comp dst (t + 1) rv) (b.comp dst (t + 1) rv))
  | ifn i j a b => .seq (i.comp t (t + 2) rv) (.seq (j.comp (t + 1) (t + 2) rv)
      (.ifp t (t + 1) (a.comp dst (t + 2) rv) (b.comp dst (t + 2) rv)))
  | sum m b => .seq (m.comp t (t + 2) rv) (.seq (.ins (.core (.const t 0)))
      (.seq (forN (t + 1) t (.seq (b.comp (t + 1) (t + 2) (cons (t + 1) rv))
        (.ins (.core (.add t t (t + 1)))))) (rcopy dst t)))

/-- Work of the compiled code. -/
def cost (σ : State) : RE → (ℕ → ℕ) → ℕ
  | lit _, _ => 1
  | var _, _ => 2
  | arr j i, ev => i.cost σ ev + (i.den σ ev * (RR + 4) + j + 4) + 1
  | cel i, ev => i.cost σ ev + 1
  | pt i, ev => i.cost σ ev + (4 * i.den σ ev + 3) + 1
  | nat i, ev => i.cost σ ev + (4 * i.den σ ev + 4)
  | add a b, ev => a.cost σ ev + b.cost σ ev + 1
  | sub a b, ev => a.cost σ ev + b.cost σ ev + 1
  | mul a b, ev => a.cost σ ev + b.cost σ ev + 1
  | div a b, ev => a.cost σ ev + b.cost σ ev + 1
  | sqrt a, ev => a.cost σ ev + 1
  | exp a, ev => a.cost σ ev + 1
  | log a, ev => a.cost σ ev + 1
  | ifle c a b, ev => c.cost σ ev + (if c.den σ ev ≤ 0 then a.cost σ ev + 1 else b.cost σ ev + 2)
  | ifn i j a b, ev => i.cost σ ev + j.cost σ ev +
      (if i.den σ ev ≤ j.den σ ev then a.cost σ ev + 1 else b.cost σ ev + 2)
  | sum m b, ev => m.cost σ ev + 1 + (2 + ∑ v ∈ Finset.range (m.den σ ev),
      (b.cost σ (cons v ev) + 4)) + 2

theorem den_congr {σ τ : State} (hr : ∀ x < 500, σ.regs x = τ.regs x)
    (hp : ∀ p < 500, σ.ptrs p = τ.ptrs p) (hm : σ.mem = τ.mem) :
    ∀ (e : RE) (n : ℕ) (ev : ℕ → ℕ), e.ok n → e.den σ ev = e.den τ ev ∧ e.cost σ ev = e.cost τ ev := by
  intro e
  induction e with
  | lit q => intro _ _ _; exact ⟨rfl, rfl⟩
  | var x => intro n ev h; simp only [ok] at h; simp [den, cost, hr x h]
  | arr j i =>
    intro n ev h
    obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h.2
    simp [den, cost, h1, h2, hm, hp PB (by unfold PB; omega)]
  | cel i => intro n ev h; obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h; simp [den, cost, h1, h2, hm]
  | pt i => intro n ev h; obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h; simp [den, cost, h1, h2, hm]
  | nat i => intro n ev h; obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h; simp [den, cost, h1, h2]
  | add a b iha ihb =>
    intro n ev h; obtain ⟨h1, h2⟩ := iha n ev h.1; obtain ⟨h3, h4⟩ := ihb n ev h.2
    simp [den, cost, h1, h2, h3, h4]
  | sub a b iha ihb =>
    intro n ev h; obtain ⟨h1, h2⟩ := iha n ev h.1; obtain ⟨h3, h4⟩ := ihb n ev h.2
    simp [den, cost, h1, h2, h3, h4]
  | mul a b iha ihb =>
    intro n ev h; obtain ⟨h1, h2⟩ := iha n ev h.1; obtain ⟨h3, h4⟩ := ihb n ev h.2
    simp [den, cost, h1, h2, h3, h4]
  | div a b iha ihb =>
    intro n ev h; obtain ⟨h1, h2⟩ := iha n ev h.1; obtain ⟨h3, h4⟩ := ihb n ev h.2
    simp [den, cost, h1, h2, h3, h4]
  | sqrt a iha => intro n ev h; obtain ⟨h1, h2⟩ := iha n ev h; simp [den, cost, h1, h2]
  | exp a iha => intro n ev h; obtain ⟨h1, h2⟩ := iha n ev h; simp [den, cost, h1, h2]
  | log a iha => intro n ev h; obtain ⟨h1, h2⟩ := iha n ev h; simp [den, cost, h1, h2]
  | ifle c a b ihc iha ihb =>
    intro n ev h
    obtain ⟨h1, h2⟩ := ihc n ev h.1; obtain ⟨h3, h4⟩ := iha n ev h.2.1
    obtain ⟨h5, h6⟩ := ihb n ev h.2.2
    simp [den, cost, h1, h2, h3, h4, h5, h6]
  | ifn i j a b iha ihb =>
    intro n ev h
    obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h.1
    obtain ⟨h3, h4⟩ := NE.den_congr hp n ev j h.2.1
    obtain ⟨h5, h6⟩ := iha n ev h.2.2.1; obtain ⟨h7, h8⟩ := ihb n ev h.2.2.2
    simp [den, cost, h1, h2, h3, h4, h5, h6, h7, h8]
  | sum m b ihb =>
    intro n ev h
    obtain ⟨h1, h2⟩ := NE.den_congr hp n ev m h.1
    refine ⟨?_, ?_⟩
    · simp only [den]; rw [h1]
      exact Finset.sum_congr rfl fun v _ => (ihb (n + 1) (cons v ev) h.2).1
    · simp only [cost]; rw [h1, h2]
      have : ∑ v ∈ Finset.range (NE.den τ ev m), (cost σ b (cons v ev) + 4) =
          ∑ v ∈ Finset.range (NE.den τ ev m), (cost τ b (cons v ev) + 4) :=
        Finset.sum_congr rfl fun v _ => by rw [(ihb (n + 1) (cons v ev) h.2).2]
      rw [this]

/-- Correctness of the compiled code. -/
def Spec (E : Env) (e : RE) : Prop :=
  ∀ (n t dst : ℕ) (rv ev : ℕ → ℕ) (σ : State), e.ok n → t + e.need ≤ 1000 → dst < t →
    500 ≤ t → BV n rv ev t σ → RRes t dst σ ((e.comp dst t rv).eval E σ) (e.den σ ev) (e.cost σ ev)

end RE

/-! ### Syntactic properties of compiled code -/

theorem rep_pfree' (i : Instr) (q n : ℕ) (hi : wp i ≠ some q) (hq : q < 1000) :
    (rep i n).PFree q := rep_pfree i q hi (by unfold TS; omega) n

theorem rep_wf (i : Instr) (hi : Plain i) : ∀ n, (rep i n).WF := by
  intro n; induction n with
  | zero => simp [rep, skip, WF, Plain]
  | succ n ih => exact ⟨hi, ih⟩

theorem rep_noW (i : Instr) : ∀ n, (rep i n).NoW := by
  intro n; induction n with
  | zero => simp [rep, skip, Stmt.NoW]
  | succ n ih => exact ⟨trivial, ih⟩

theorem rep_adm (i : Instr) (hi : (∀ dst c, i = .core (.const dst c) → ∃ r : ℚ, c = r) ∧
    i ≠ .core .reject) : ∀ n, (rep i n).Adm := by
  intro n; induction n with
  | zero => simp [rep, skip, Adm]
  | succ n ih => exact ⟨hi, ih⟩

theorem rep_ofree (i : Instr) (hi : ∀ j q, i ≠ .oracle j q) : ∀ n, (rep i n).OFree := by
  intro n; induction n with
  | zero => simp [rep, skip, OFree]
  | succ n ih => exact ⟨hi, ih⟩

theorem addr_pfree (q r iq x : ℕ) (hx : x < 1000) (hq : q ≠ x) : (addr q r iq).PFree x := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [PFree, wp]; exact hq
  · simp [PFree, wp, T1]; omega
  · unfold T1; omega
  · exact rep_pfree' _ _ _ (by simp [wp]; exact hq) hx
  · exact rep_pfree' _ _ _ (by simp [wp]; exact hq) hx

theorem addr_wf (q r iq : ℕ) (hq : q ≠ T1) (hqS : q ≠ TS) (hqi : q ≠ iq) (hi : iq < 1000) :
    (addr q r iq).WF := by
  refine ⟨trivial, ⟨trivial, rep_wf (.core (.pdec q)) trivial _, by unfold T1; omega,
    rep_pfree _ _ (by simp [wp]; exact hq) (by unfold T1 TS; omega) _,
    rep_pfree _ _ (by simp [wp]; exact hqi) (by unfold TS; omega) _⟩,
    rep_wf (.core (.pdec q)) trivial _⟩

theorem addr_noW (q r iq : ℕ) : (addr q r iq).NoW :=
  ⟨trivial, ⟨trivial, rep_noW _ _⟩, rep_noW _ _⟩

theorem addr_adm (q r iq : ℕ) : (addr q r iq).Adm :=
  ⟨by simp [Adm], ⟨by simp [Adm], rep_adm _ (by simp) _⟩, rep_adm _ (by simp) _⟩

theorem addr_ofree (q r iq : ℕ) : (addr q r iq).OFree :=
  ⟨by simp [OFree], ⟨by simp [OFree], rep_ofree _ (by simp) _⟩, rep_ofree _ (by simp) _⟩

namespace NE

theorem comp_pfree : ∀ (e : NE) (dst t : ℕ) (rv : ℕ → ℕ) (q : ℕ), q < t → q ≠ dst → q < 1000 →
    (e.comp dst t rv).PFree q := by
  intro e
  induction e with
  | lit c => intro dst t rv q _ hq _; simp [comp, PFree, wp]; omega
  | var p => intro dst t rv q _ hq h1; simp [comp, pnat, PFree, wp, TZ]; omega
  | bv i => intro dst t rv q _ hq _; simp [comp, PFree, wp]; omega
  | add a b iha ihb =>
    intro dst t rv q hqt hq h1
    refine ⟨iha _ _ _ _ (by omega) (by omega) h1, ihb _ _ _ _ (by omega) (by omega) h1, ?_⟩
    simp [padd, forN, PFree, wp, T2]; omega
  | mul a b iha ihb =>
    intro dst t rv q hqt hq h1
    refine ⟨iha _ _ _ _ (by omega) (by omega) h1, ihb _ _ _ _ (by omega) (by omega) h1, ?_⟩
    simp [pmul, forN, PFree, wp, T2, T3]; omega

theorem comp_wf : ∀ (e : NE) (dst t : ℕ) (rv : ℕ → ℕ), t + e.need ≤ 1000 → dst < t →
    (e.comp dst t rv).WF := by
  intro e
  induction e with
  | lit c => intro _ _ _ _ _; trivial
  | var p => intro dst t rv _ _; exact ⟨trivial, trivial, trivial⟩
  | bv i => intro _ _ _ _ _; trivial
  | add a b iha ihb =>
    intro dst t rv hn hd
    simp only [need] at hn
    refine ⟨iha _ _ _ (by omega) (by omega), ihb _ _ _ (by omega) (by omega), ?_⟩
    simp [padd, forN, WF, PFree, wp, Plain, T2]; omega
  | mul a b iha ihb =>
    intro dst t rv hn hd
    simp only [need] at hn
    refine ⟨iha _ _ _ (by omega) (by omega), ihb _ _ _ (by omega) (by omega), ?_⟩
    simp [pmul, forN, WF, PFree, wp, Plain, T2, T3]; omega

theorem comp_noW : ∀ (e : NE) (dst t : ℕ) (rv : ℕ → ℕ), (e.comp dst t rv).NoW := by
  intro e
  induction e with
  | lit c => intro _ _ _; trivial
  | var p => intro _ _ _; exact ⟨trivial, trivial, trivial⟩
  | bv i => intro _ _ _; trivial
  | add a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, trivial, trivial, trivial⟩
  | mul a b iha ihb =>
    intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, trivial, trivial, trivial, trivial⟩

theorem comp_adm : ∀ (e : NE) (dst t : ℕ) (rv : ℕ → ℕ), (e.comp dst t rv).Adm := by
  intro e
  induction e with
  | lit c => intro _ _ _; simp [comp, Adm]
  | var p => intro _ _ _; simp [comp, pnat, Adm]
  | bv i => intro _ _ _; simp [comp, Adm]
  | add a b iha ihb =>
    intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [padd, forN, Adm]⟩
  | mul a b iha ihb =>
    intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [pmul, forN, Adm]⟩

theorem comp_ofree : ∀ (e : NE) (dst t : ℕ) (rv : ℕ → ℕ), (e.comp dst t rv).OFree := by
  intro e
  induction e with
  | lit c => intro _ _ _; simp [comp, OFree]
  | var p => intro _ _ _; simp [comp, pnat, OFree]
  | bv i => intro _ _ _; simp [comp, OFree]
  | add a b iha ihb =>
    intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [padd, forN, OFree]⟩
  | mul a b iha ihb =>
    intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [pmul, forN, OFree]⟩

end NE

namespace RE

theorem comp_pfree : ∀ (e : RE) (dst t : ℕ) (rv : ℕ → ℕ) (q : ℕ), q < t → q < 1000 →
    (e.comp dst t rv).PFree q := by
  intro e
  induction e with
  | lit c => intro _ _ _ _ _ _; simp [comp, PFree, wp]
  | var x => intro _ _ _ _ _ _; simp [comp, rcopy, PFree, wp]
  | arr j i =>
    intro dst t rv q hq h
    exact ⟨NE.comp_pfree i t (t + 1) rv q (by omega) (by omega) h,
      addr_pfree T0 j t q h (by unfold T0; omega), by simp [PFree, wp]⟩
  | cel i =>
    intro dst t rv q hq h
    exact ⟨NE.comp_pfree i t (t + 1) rv q (by omega) (by omega) h, by simp [PFree, wp]⟩
  | pt i =>
    intro dst t rv q hq h
    refine ⟨NE.comp_pfree i t (t + 2) rv q (by omega) (by omega) h, ?_, by simp [PFree, wp]⟩
    simp [pneg, forN, PFree, wp, T2]; omega
  | nat i =>
    intro dst t rv q hq h
    refine ⟨NE.comp_pfree i t (t + 1) rv q (by omega) (by omega) h, ?_⟩
    simp [ofNat, forN, PFree, wp, T2]; omega
  | add a b iha ihb =>
    intro dst t rv q hq h
    exact ⟨iha _ _ _ _ (by omega) h, ihb _ _ _ _ (by omega) h, by simp [PFree, wp]⟩
  | sub a b iha ihb =>
    intro dst t rv q hq h
    exact ⟨iha _ _ _ _ (by omega) h, ihb _ _ _ _ (by omega) h, by simp [PFree, wp]⟩
  | mul a b iha ihb =>
    intro dst t rv q hq h
    exact ⟨iha _ _ _ _ (by omega) h, ihb _ _ _ _ (by omega) h, by simp [PFree, wp]⟩
  | div a b iha ihb =>
    intro dst t rv q hq h
    exact ⟨iha _ _ _ _ (by omega) h, ihb _ _ _ _ (by omega) h, by simp [PFree, wp]⟩
  | sqrt a iha => intro dst t rv q hq h; exact ⟨iha _ _ _ _ (by omega) h, by simp [PFree, wp]⟩
  | exp a iha => intro dst t rv q hq h; exact ⟨iha _ _ _ _ (by omega) h, by simp [PFree, wp]⟩
  | log a iha => intro dst t rv q hq h; exact ⟨iha _ _ _ _ (by omega) h, by simp [PFree, wp]⟩
  | ifle c a b ihc iha ihb =>
    intro dst t rv q hq h
    exact ⟨ihc _ _ _ _ (by omega) h, iha _ _ _ _ (by omega) h, ihb _ _ _ _ (by omega) h⟩
  | ifn i j a b iha ihb =>
    intro dst t rv q hq h
    exact ⟨NE.comp_pfree i t (t + 2) rv q (by omega) (by omega) h,
      NE.comp_pfree j (t + 1) (t + 2) rv q (by omega) (by omega) h,
      iha _ _ _ _ (by omega) h, ihb _ _ _ _ (by omega) h⟩
  | sum m b ihb =>
    intro dst t rv q hq h
    refine ⟨NE.comp_pfree m t (t + 2) rv q (by omega) (by omega) h, by simp [PFree, wp],
      ⟨by simp [PFree, wp]; omega, by omega, ihb _ _ _ _ (by omega) h, by simp [PFree, wp]⟩,
      by simp [rcopy, PFree, wp]⟩

theorem comp_wf : ∀ (e : RE) (dst t : ℕ) (rv : ℕ → ℕ), t + e.need ≤ 1000 → dst < t →
    (e.comp dst t rv).WF := by
  intro e
  induction e with
  | lit c => intro _ _ _ _ _; trivial
  | var x => intro _ _ _ _ _; exact ⟨trivial, trivial⟩
  | arr j i =>
    intro dst t rv hn hd; simp only [need] at hn
    exact ⟨NE.comp_wf i t (t + 1) rv (by omega) (by omega),
      addr_wf T0 j t (by unfold T0 T1; omega) (by unfold T0 TS; omega) (by unfold T0; omega)
        (by omega), trivial⟩
  | cel i =>
    intro dst t rv hn hd; simp only [need] at hn
    exact ⟨NE.comp_wf i t (t + 1) rv (by omega) (by omega), trivial⟩
  | pt i =>
    intro dst t rv hn hd; simp only [need] at hn
    refine ⟨NE.comp_wf i t (t + 2) rv (by omega) (by omega), ?_, trivial⟩
    simp [pneg, forN, WF, PFree, wp, Plain, T2]; omega
  | nat i =>
    intro dst t rv hn hd; simp only [need] at hn
    refine ⟨NE.comp_wf i t (t + 1) rv (by omega) (by omega), ?_⟩
    simp [ofNat, forN, WF, PFree, wp, Plain, T2]; omega
  | add a b iha ihb =>
    intro dst t rv hn hd; simp only [need] at hn
    exact ⟨iha _ _ _ (by omega) (by omega), ihb _ _ _ (by omega) (by omega), trivial⟩
  | sub a b iha ihb =>
    intro dst t rv hn hd; simp only [need] at hn
    exact ⟨iha _ _ _ (by omega) (by omega), ihb _ _ _ (by omega) (by omega), trivial⟩
  | mul a b iha ihb =>
    intro dst t rv hn hd; simp only [need] at hn
    exact ⟨iha _ _ _ (by omega) (by omega), ihb _ _ _ (by omega) (by omega), trivial⟩
  | div a b iha ihb =>
    intro dst t rv hn hd; simp only [need] at hn
    exact ⟨iha _ _ _ (by omega) (by omega), ihb _ _ _ (by omega) (by omega), trivial⟩
  | sqrt a iha =>
    intro dst t rv hn hd; simp only [need] at hn; exact ⟨iha _ _ _ (by omega) (by omega), trivial⟩
  | exp a iha =>
    intro dst t rv hn hd; simp only [need] at hn; exact ⟨iha _ _ _ (by omega) (by omega), trivial⟩
  | log a iha =>
    intro dst t rv hn hd; simp only [need] at hn; exact ⟨iha _ _ _ (by omega) (by omega), trivial⟩
  | ifle c a b ihc iha ihb =>
    intro dst t rv hn hd; simp only [need] at hn
    exact ⟨ihc _ _ _ (by omega) (by omega), iha _ _ _ (by omega) (by omega),
      ihb _ _ _ (by omega) (by omega)⟩
  | ifn i j a b iha ihb =>
    intro dst t rv hn hd; simp only [need] at hn
    exact ⟨NE.comp_wf i t (t + 2) rv (by omega) (by omega),
      NE.comp_wf j (t + 1) (t + 2) rv (by omega) (by omega),
      iha _ _ _ (by omega) (by omega), ihb _ _ _ (by omega) (by omega)⟩
  | sum m b ihb =>
    intro dst t rv hn hd; simp only [need] at hn
    refine ⟨NE.comp_wf m t (t + 2) rv (by omega) (by omega), trivial,
      ⟨trivial, ⟨ihb _ _ _ (by omega) (by omega), trivial⟩, by omega,
        ⟨comp_pfree b (t + 1) (t + 2) _ (t + 1) (by omega) (by omega), by simp [PFree, wp]⟩,
        ⟨comp_pfree b (t + 1) (t + 2) _ t (by omega) (by omega), by simp [PFree, wp]⟩⟩,
      ⟨trivial, trivial⟩⟩

theorem comp_noW : ∀ (e : RE) (dst t : ℕ) (rv : ℕ → ℕ), (e.comp dst t rv).NoW := by
  intro e
  induction e with
  | lit c => intro _ _ _; trivial
  | var x => intro _ _ _; exact ⟨trivial, trivial⟩
  | arr j i => intro _ _ _; exact ⟨NE.comp_noW _ _ _ _, addr_noW _ _ _, trivial⟩
  | cel i => intro _ _ _; exact ⟨NE.comp_noW _ _ _ _, trivial⟩
  | pt i => intro _ _ _; exact ⟨NE.comp_noW _ _ _ _, ⟨trivial, trivial, trivial⟩, trivial⟩
  | nat i => intro _ _ _; exact ⟨NE.comp_noW _ _ _ _, trivial, trivial, trivial, trivial⟩
  | add a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, trivial⟩
  | sub a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, trivial⟩
  | mul a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, trivial⟩
  | div a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, trivial⟩
  | sqrt a iha => intro _ _ _; exact ⟨iha _ _ _, trivial⟩
  | exp a iha => intro _ _ _; exact ⟨iha _ _ _, trivial⟩
  | log a iha => intro _ _ _; exact ⟨iha _ _ _, trivial⟩
  | ifle c a b ihc iha ihb => intro _ _ _; exact ⟨ihc _ _ _, iha _ _ _, ihb _ _ _⟩
  | ifn i j a b iha ihb =>
    intro _ _ _; exact ⟨NE.comp_noW _ _ _ _, NE.comp_noW _ _ _ _, iha _ _ _, ihb _ _ _⟩
  | sum m b ihb =>
    intro _ _ _
    exact ⟨NE.comp_noW _ _ _ _, trivial, ⟨trivial, ihb _ _ _, trivial⟩, trivial, trivial⟩

theorem comp_adm : ∀ (e : RE) (dst t : ℕ) (rv : ℕ → ℕ), (e.comp dst t rv).Adm := by
  intro e
  induction e with
  | lit c => intro _ _ _; simp [comp, Adm]
  | var x => intro _ _ _; simp [comp, rcopy, Adm]; exact ⟨0, by simp⟩
  | arr j i => intro _ _ _; exact ⟨NE.comp_adm _ _ _ _, addr_adm _ _ _, by simp [Adm]⟩
  | cel i => intro _ _ _; exact ⟨NE.comp_adm _ _ _ _, by simp [Adm]⟩
  | pt i => intro _ _ _; exact ⟨NE.comp_adm _ _ _ _, by simp [pneg, forN, Adm], by simp [Adm]⟩
  | nat i => intro _ _ _; exact ⟨NE.comp_adm _ _ _ _, by simp [ofNat, forN, Adm]; exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩⟩
  | add a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [Adm]⟩
  | sub a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [Adm]⟩
  | mul a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [Adm]⟩
  | div a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [Adm]⟩
  | sqrt a iha => intro _ _ _; exact ⟨iha _ _ _, by simp [Adm]⟩
  | exp a iha => intro _ _ _; exact ⟨iha _ _ _, by simp [Adm]⟩
  | log a iha => intro _ _ _; exact ⟨iha _ _ _, by simp [Adm]⟩
  | ifle c a b ihc iha ihb => intro _ _ _; exact ⟨ihc _ _ _, iha _ _ _, ihb _ _ _⟩
  | ifn i j a b iha ihb =>
    intro _ _ _; exact ⟨NE.comp_adm _ _ _ _, NE.comp_adm _ _ _ _, iha _ _ _, ihb _ _ _⟩
  | sum m b ihb =>
    intro _ _ _
    exact ⟨NE.comp_adm _ _ _ _, ⟨fun _ _ h => ⟨0, by simp at h; simp [h.2]⟩, by simp⟩,
      ⟨by simp [Adm], ihb _ _ _, by simp [Adm]⟩, by simp [rcopy, Adm]; exact ⟨0, by simp⟩⟩

theorem comp_ofree : ∀ (e : RE) (dst t : ℕ) (rv : ℕ → ℕ), (e.comp dst t rv).OFree := by
  intro e
  induction e with
  | lit c => intro _ _ _; simp [comp, OFree]
  | var x => intro _ _ _; simp [comp, rcopy, OFree]
  | arr j i => intro _ _ _; exact ⟨NE.comp_ofree _ _ _ _, addr_ofree _ _ _, by simp [OFree]⟩
  | cel i => intro _ _ _; exact ⟨NE.comp_ofree _ _ _ _, by simp [OFree]⟩
  | pt i =>
    intro _ _ _; exact ⟨NE.comp_ofree _ _ _ _, by simp [pneg, forN, OFree], by simp [OFree]⟩
  | nat i => intro _ _ _; exact ⟨NE.comp_ofree _ _ _ _, by simp [ofNat, forN, OFree]⟩
  | add a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [OFree]⟩
  | sub a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [OFree]⟩
  | mul a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [OFree]⟩
  | div a b iha ihb => intro _ _ _; exact ⟨iha _ _ _, ihb _ _ _, by simp [OFree]⟩
  | sqrt a iha => intro _ _ _; exact ⟨iha _ _ _, by simp [OFree]⟩
  | exp a iha => intro _ _ _; exact ⟨iha _ _ _, by simp [OFree]⟩
  | log a iha => intro _ _ _; exact ⟨iha _ _ _, by simp [OFree]⟩
  | ifle c a b ihc iha ihb => intro _ _ _; exact ⟨ihc _ _ _, iha _ _ _, ihb _ _ _⟩
  | ifn i j a b iha ihb =>
    intro _ _ _; exact ⟨NE.comp_ofree _ _ _ _, NE.comp_ofree _ _ _ _, iha _ _ _, ihb _ _ _⟩
  | sum m b ihb =>
    intro _ _ _
    exact ⟨NE.comp_ofree _ _ _ _, by simp [OFree], ⟨by simp [OFree], ihb _ _ _, by simp [OFree]⟩,
      by simp [rcopy, OFree]⟩

end RE

namespace RE

theorem bin_spec (E : Env) {a b : RE} (ha : Spec E a) (hb : Spec E b) (I : ℕ → ℕ → ℕ → Instr)
    (f : ℝ → ℝ → ℝ)
    (hI : ∀ dst t τ, exec E (I dst t (t + 1)) τ =
      { τ with
        regs := Function.update τ.regs dst (f (τ.regs t) (τ.regs (t + 1)))
        work := τ.work + 1 })
    (n t dst : ℕ) (rv ev : ℕ → ℕ) (σ : State) (hok : a.ok n ∧ b.ok n)
    (hneed : t + (max a.need b.need + 2) ≤ 1000) (hdst : dst < t) (ht : 500 ≤ t)
    (hbv : BV n rv ev t σ) :
    RRes t dst σ ((Stmt.seq (a.comp t (t + 2) rv) (.seq (b.comp (t + 1) (t + 2) rv)
      (.ins (I dst t (t + 1))))).eval E σ) (f (a.den σ ev) (b.den σ ev))
      (a.cost σ ev + b.cost σ ev + 1) := by
  have hA := ha n (t + 2) t rv ev σ hok.1 (by omega) (by omega) (by omega)
    (hbv.mono (fun _ _ => rfl) (by omega))
  have hB := hb n (t + 2) (t + 1) rv ev _ hok.2 (by omega) (by omega) (by omega)
    (hbv.mono (fun x hx => hA.ptrs_eq x (by omega)) (by omega))
  have hc := den_congr (σ := (a.comp t (t + 2) rv).eval E σ) (τ := σ)
    (fun x hx => hA.regs_eq x (by omega) (by omega)) (fun x hx => hA.ptrs_eq x (by omega))
    hA.mem_eq b n ev hok.2
  have h2t : ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ)).regs t =
      a.den σ ev := by rw [hB.regs_eq t (by omega) (by omega)]; exact hA.dst_eq
  have h2t1 : ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ)).regs
      (t + 1) = b.den σ ev := by rw [hB.dst_eq, hc.1]
  show RRes t dst σ (exec E (I dst t (t + 1))
    ((b.comp (t + 1) (t + 2) rv).eval E ((a.comp t (t + 2) rv).eval E σ))) _ _
  rw [hI]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h2t, h2t1]
  · intro j hj hjd
    simp only [Function.update_of_ne hjd]
    rw [hB.regs_eq j (by omega) (by omega), hA.regs_eq j (by omega) (by omega)]
  · intro j hj; simp only; rw [hB.ptrs_eq j (by omega), hA.ptrs_eq j (by omega)]
  · simp only; rw [hB.mem_eq, hA.mem_eq]
  · simp only; rw [hB.gused_eq, hA.gused_eq]
  · simp only; rw [hB.calls_eq, hA.calls_eq]
  · simp only; rw [hB.work_eq, hA.work_eq, hc.2]; ring

theorem un_spec (E : Env) {a : RE} (ha : Spec E a) (I : ℕ → ℕ → Instr) (f : ℝ → ℝ)
    (hI : ∀ dst t τ, exec E (I dst t) τ =
      { τ with regs := Function.update τ.regs dst (f (τ.regs t)), work := τ.work + 1 })
    (n t dst : ℕ) (rv ev : ℕ → ℕ) (σ : State) (hok : a.ok n)
    (hneed : t + (a.need + 1) ≤ 1000) (hdst : dst < t) (ht : 500 ≤ t)
    (hbv : BV n rv ev t σ) :
    RRes t dst σ ((Stmt.seq (a.comp t (t + 1) rv) (.ins (I dst t))).eval E σ) (f (a.den σ ev))
      (a.cost σ ev + 1) := by
  have hA := ha n (t + 1) t rv ev σ hok (by omega) (by omega) (by omega)
    (hbv.mono (fun _ _ => rfl) (by omega))
  show RRes t dst σ (exec E (I dst t) ((a.comp t (t + 1) rv).eval E σ)) _ _
  rw [hI]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hA.dst_eq]
  · intro j hj hjd
    simp only [Function.update_of_ne hjd]
    rw [hA.regs_eq j (by omega) (by omega)]
  · intro j hj; simp only; rw [hA.ptrs_eq j (by omega)]
  · simp only; rw [hA.mem_eq]
  · simp only; rw [hA.gused_eq]
  · simp only; rw [hA.calls_eq]
  · simp only; rw [hA.work_eq]; ring

theorem comp_spec (E : Env) : ∀ e : RE, Spec E e := by
  intro e
  induction e with
  | lit q =>
    intro n t dst rv ev σ _ _ hdst _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [comp, eval, exec, den, cost]
    intro j _ hj; simp [Function.update_of_ne hj]
  | var x =>
    intro n t dst rv ev σ hok _ hdst ht _
    simp only [ok] at hok
    rw [show (var x).comp dst t rv = rcopy dst x from rfl, eval_rcopy E dst x (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [den, cost]
    intro j hj hjd
    rw [Function.update_of_ne hjd, Function.update_of_ne (show j ≠ RZ by unfold RZ; omega)]
  | arr j i =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [ok] at hok; simp only [need] at hneed
    have hI := NE.comp_spec E i n (t + 1) t rv ev σ hok.2 (by omega) (by omega) (by omega)
      (hbv.mono (fun _ _ => rfl) (by omega))
    have hL := eval_ld E dst j t (by omega) ((i.comp t (t + 1) rv).eval E σ)
      (by rw [hI.dst_eq]; positivity)
    show RRes t dst σ ((ld dst j t).eval E ((i.comp t (t + 1) rv).eval E σ)) _ _
    rw [hL]
    have hPB : ((i.comp t (t + 1) rv).eval E σ).ptrs PB = σ.ptrs PB :=
      hI.ptrs_eq PB (by unfold PB; omega) (by unfold PB; omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [rd, den, hI.dst_eq, hI.mem_eq, hPB]
    · intro x hx hxd
      simp only [Function.update_of_ne hxd]
      exact hI.regs_eq x (by omega)
    · intro x hx
      simp only [addrRes]
      rw [Function.update_of_ne (show x ≠ T1 by unfold T1; omega),
        Function.update_of_ne (show x ≠ T0 by unfold T0; omega)]
      exact hI.ptrs_eq x (by omega) (by omega)
    · simp [addrRes, hI.mem_eq]
    · simp [addrRes, hI.gused_eq]
    · simp [addrRes, hI.calls_eq]
    · simp [addrRes, cost, hI.work_eq, hI.dst_eq]; ring
  | cel i =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [ok] at hok; simp only [need] at hneed
    have hI := NE.comp_spec E i n (t + 1) t rv ev σ hok (by omega) (by omega) (by omega)
      (hbv.mono (fun _ _ => rfl) (by omega))
    show RRes t dst σ (exec E (.core (.load dst t)) ((i.comp t (t + 1) rv).eval E σ)) _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [exec, den, hI.dst_eq, hI.mem_eq]
    · intro x hx hxd
      simp only [exec, Function.update_of_ne hxd]
      exact hI.regs_eq x (by omega)
    · intro x hx; simp only [exec]; exact hI.ptrs_eq x (by omega) (by omega)
    · simp [exec, hI.mem_eq]
    · simp [exec, hI.gused_eq]
    · simp [exec, hI.calls_eq]
    · simp [exec, cost, hI.work_eq]; ring
  | pt i =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [ok] at hok; simp only [need] at hneed
    have hI := NE.comp_spec E i n (t + 2) t rv ev σ hok (by omega) (by omega) (by omega)
      (hbv.mono (fun _ _ => rfl) (by omega))
    have hN := eval_pneg E (t + 1) t (by omega) (by omega) (by omega)
      ((i.comp t (t + 2) rv).eval E σ) (by rw [hI.dst_eq]; positivity)
    show RRes t dst σ (exec E (.core (.load dst (t + 1)))
      ((pneg (t + 1) t).eval E ((i.comp t (t + 2) rv).eval E σ))) _ _
    rw [hN]
    have hT2 : t + 1 ≠ T2 := by unfold T2; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [exec, den, hI.dst_eq, hI.mem_eq, Function.update_of_ne hT2]
    · intro x hx hxd
      simp only [exec, Function.update_of_ne hxd]
      exact hI.regs_eq x (by omega)
    · intro x hx
      simp only [exec]
      rw [Function.update_of_ne (show x ≠ T2 by unfold T2; omega),
        Function.update_of_ne (show x ≠ t + 1 by omega)]
      exact hI.ptrs_eq x (by omega) (by omega)
    · simp [exec, hI.mem_eq]
    · simp [exec, hI.gused_eq]
    · simp [exec, hI.calls_eq]
    · simp [exec, cost, hI.work_eq, hI.dst_eq]; ring
  | nat i =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [ok] at hok; simp only [need] at hneed
    have hI := NE.comp_spec E i n (t + 1) t rv ev σ hok (by omega) (by omega) (by omega)
      (hbv.mono (fun _ _ => rfl) (by omega))
    have hO := eval_ofNat E dst t (by omega) (by omega) ((i.comp t (t + 1) rv).eval E σ)
    show RRes t dst σ ((ofNat dst t).eval E ((i.comp t (t + 1) rv).eval E σ)) _ _
    rw [hO]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [den, hI.dst_eq]
    · intro x hx hxd
      simp only
      rw [Function.update_of_ne hxd, Function.update_of_ne (show x ≠ R1 by unfold R1; omega)]
      exact hI.regs_eq x (by omega)
    · intro x hx
      simp only
      rw [Function.update_of_ne (show x ≠ T2 by unfold T2; omega)]
      exact hI.ptrs_eq x (by omega) (by omega)
    · simp [hI.mem_eq]
    · simp [hI.gused_eq]
    · simp [hI.calls_eq]
    · simp [cost, hI.work_eq, hI.dst_eq]; ring
  | add a b iha ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    exact bin_spec E iha ihb (fun d t₀ t₁ => .core (.add d t₀ t₁)) (· + ·) (fun _ _ _ => rfl)
      n t dst rv ev σ hok hneed hdst ht hbv
  | sub a b iha ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    exact bin_spec E iha ihb (fun d t₀ t₁ => .core (.sub d t₀ t₁)) (· - ·) (fun _ _ _ => rfl)
      n t dst rv ev σ hok hneed hdst ht hbv
  | mul a b iha ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    exact bin_spec E iha ihb (fun d t₀ t₁ => .core (.mul d t₀ t₁)) (· * ·) (fun _ _ _ => rfl)
      n t dst rv ev σ hok hneed hdst ht hbv
  | div a b iha ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    exact bin_spec E iha ihb (fun d t₀ t₁ => .core (.div d t₀ t₁)) (· / ·) (fun _ _ _ => rfl)
      n t dst rv ev σ hok hneed hdst ht hbv
  | sqrt a iha =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    exact un_spec E iha (fun d t₀ => .sqrt d t₀) Real.sqrt (fun _ _ _ => rfl)
      n t dst rv ev σ hok hneed hdst ht hbv
  | exp a iha =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    exact un_spec E iha (fun d t₀ => .exp d t₀) Real.exp (fun _ _ _ => rfl)
      n t dst rv ev σ hok hneed hdst ht hbv
  | log a iha =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    exact un_spec E iha (fun d t₀ => .log d t₀) Real.log (fun _ _ _ => rfl)
      n t dst rv ev σ hok hneed hdst ht hbv
  | ifle c a b ihc iha ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [ok] at hok; simp only [need] at hneed
    have hC := ihc n (t + 1) t rv ev σ hok.1 (by omega) (by omega) (by omega)
      (hbv.mono (fun _ _ => rfl) (by omega))
    have hbv1 : BV n rv ev (t + 1) (bump ((c.comp t (t + 1) rv).eval E σ) 1) :=
      hbv.mono (fun x hx => hC.ptrs_eq x (by omega)) (by omega)
    have hcong := fun (e' : RE) (h' : e'.ok n) => den_congr
      (σ := bump ((c.comp t (t + 1) rv).eval E σ) 1) (τ := σ)
      (fun x hx => hC.regs_eq x (by omega) (by omega)) (fun x hx => hC.ptrs_eq x (by omega))
      hC.mem_eq e' n ev h'
    show RRes t dst σ ((Stmt.ifr t (a.comp dst (t + 1) rv) (b.comp dst (t + 1) rv)).eval E
      ((c.comp t (t + 1) rv).eval E σ)) _ _
    by_cases hcv : c.den σ ev ≤ 0
    · have h' : ((c.comp t (t + 1) rv).eval E σ).regs t ≤ 0 := by rw [hC.dst_eq]; exact hcv
      have hE : (Stmt.ifr t (a.comp dst (t + 1) rv) (b.comp dst (t + 1) rv)).eval E
          ((c.comp t (t + 1) rv).eval E σ) = (a.comp dst (t + 1) rv).eval E
            (bump ((c.comp t (t + 1) rv).eval E σ) 1) := by
        show (if _ ≤ 0 then _ else _) = _
        rw [if_pos h']
      rw [hE]
      have hA := iha n (t + 1) dst rv ev _ hok.2.1 (by omega) (by omega) (by omega) hbv1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hA.dst_eq, (hcong a hok.2.1).1]; simp [den, hcv]
      · intro x hx hxd; rw [hA.regs_eq x (by omega) hxd]; exact hC.regs_eq x (by omega) (by omega)
      · intro x hx; rw [hA.ptrs_eq x (by omega)]; exact hC.ptrs_eq x (by omega)
      · rw [hA.mem_eq]; exact hC.mem_eq
      · rw [hA.gused_eq]; exact hC.gused_eq
      · rw [hA.calls_eq]; exact hC.calls_eq
      · rw [hA.work_eq, (hcong a hok.2.1).2]; simp [bump, cost, hcv, hC.work_eq]; ring
    · have h' : ¬ ((c.comp t (t + 1) rv).eval E σ).regs t ≤ 0 := by rw [hC.dst_eq]; exact hcv
      have hE : (Stmt.ifr t (a.comp dst (t + 1) rv) (b.comp dst (t + 1) rv)).eval E
          ((c.comp t (t + 1) rv).eval E σ) = bump ((b.comp dst (t + 1) rv).eval E
            (bump ((c.comp t (t + 1) rv).eval E σ) 1)) 1 := by
        show (if _ ≤ 0 then _ else _) = _
        rw [if_neg h']
      rw [hE]
      have hB := ihb n (t + 1) dst rv ev _ hok.2.2 (by omega) (by omega) (by omega) hbv1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [bump_regs, hB.dst_eq, (hcong b hok.2.2).1]; simp [den, hcv]
      · intro x hx hxd; rw [bump_regs, hB.regs_eq x (by omega) hxd]
        exact hC.regs_eq x (by omega) (by omega)
      · intro x hx; rw [bump_ptrs, hB.ptrs_eq x (by omega)]; exact hC.ptrs_eq x (by omega)
      · rw [bump_mem, hB.mem_eq]; exact hC.mem_eq
      · rw [bump_gused, hB.gused_eq]; exact hC.gused_eq
      · rw [bump_calls, hB.calls_eq]; exact hC.calls_eq
      · rw [bump_work, hB.work_eq, (hcong b hok.2.2).2]
        simp [cost, hcv, hC.work_eq]; ring
  | ifn i j a b iha ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [ok] at hok; simp only [need] at hneed
    have hI := NE.comp_spec E i n (t + 2) t rv ev σ hok.1 (by omega) (by omega) (by omega)
      (hbv.mono (fun _ _ => rfl) (by omega))
    have hJ := NE.comp_spec E j n (t + 2) (t + 1) rv ev _ hok.2.1 (by omega) (by omega)
      (by omega) (hbv.mono (fun x hx => hI.ptrs_eq x (by omega) (by omega)) (by omega))
    have hcj := NE.den_congr (σ := (i.comp t (t + 2) rv).eval E σ) (τ := σ)
      (fun p hp => hI.ptrs_eq p (by omega) (by omega)) n ev j hok.2.1
    set τ₂ := (j.comp (t + 1) (t + 2) rv).eval E ((i.comp t (t + 2) rv).eval E σ) with hτ₂
    have h2t : τ₂.ptrs t = i.den σ ev := by
      rw [hJ.ptrs_eq t (by omega) (by omega)]; exact hI.dst_eq
    have h2t1 : τ₂.ptrs (t + 1) = j.den σ ev := by rw [hJ.dst_eq, hcj.1]
    have hfr : ∀ x < t, τ₂.ptrs x = σ.ptrs x := fun x hx => by
      rw [hJ.ptrs_eq x (by omega) (by omega)]; exact hI.ptrs_eq x (by omega) (by omega)
    have hfrr : ∀ x < t, τ₂.regs x = σ.regs x := fun x hx => by
      rw [hJ.regs_eq x (by omega)]; exact hI.regs_eq x (by omega)
    have hmem : τ₂.mem = σ.mem := by rw [hJ.mem_eq, hI.mem_eq]
    have hbv1 : BV n rv ev (t + 2) (bump τ₂ 1) := hbv.mono hfr (by omega)
    have hcong := fun (e' : RE) (h' : e'.ok n) => den_congr (σ := bump τ₂ 1) (τ := σ)
      (fun x hx => hfrr x (by omega)) (fun x hx => hfr x (by omega)) hmem e' n ev h'
    show RRes t dst σ ((Stmt.ifp t (t + 1) (a.comp dst (t + 2) rv) (b.comp dst (t + 2) rv)).eval E
      τ₂) _ _
    by_cases hcv : i.den σ ev ≤ j.den σ ev
    · have h' : τ₂.ptrs t ≤ τ₂.ptrs (t + 1) := by rw [h2t, h2t1]; exact_mod_cast hcv
      have hE : (Stmt.ifp t (t + 1) (a.comp dst (t + 2) rv) (b.comp dst (t + 2) rv)).eval E τ₂ =
          (a.comp dst (t + 2) rv).eval E (bump τ₂ 1) := by
        show (if _ ≤ _ then _ else _) = _
        rw [if_pos h']
      rw [hE]
      have hA := iha n (t + 2) dst rv ev _ hok.2.2.1 (by omega) (by omega) (by omega) hbv1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hA.dst_eq, (hcong a hok.2.2.1).1]; simp [den, hcv]
      · intro x hx hxd; rw [hA.regs_eq x (by omega) hxd]; exact hfrr x hx
      · intro x hx; rw [hA.ptrs_eq x (by omega)]; exact hfr x hx
      · rw [hA.mem_eq]; exact hmem
      · rw [hA.gused_eq, bump_gused, hJ.gused_eq, hI.gused_eq]
      · rw [hA.calls_eq, bump_calls, hJ.calls_eq, hI.calls_eq]
      · rw [hA.work_eq, (hcong a hok.2.2.1).2, bump_work, hJ.work_eq, hI.work_eq, hcj.2]
        simp [cost, hcv]; ring
    · have h' : ¬ τ₂.ptrs t ≤ τ₂.ptrs (t + 1) := by rw [h2t, h2t1]; exact_mod_cast hcv
      have hE : (Stmt.ifp t (t + 1) (a.comp dst (t + 2) rv) (b.comp dst (t + 2) rv)).eval E τ₂ =
          bump ((b.comp dst (t + 2) rv).eval E (bump τ₂ 1)) 1 := by
        show (if _ ≤ _ then _ else _) = _
        rw [if_neg h']
      rw [hE]
      have hB := ihb n (t + 2) dst rv ev _ hok.2.2.2 (by omega) (by omega) (by omega) hbv1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [bump_regs, hB.dst_eq, (hcong b hok.2.2.2).1]; simp [den, hcv]
      · intro x hx hxd; rw [bump_regs, hB.regs_eq x (by omega) hxd]; exact hfrr x hx
      · intro x hx; rw [bump_ptrs, hB.ptrs_eq x (by omega)]; exact hfr x hx
      · rw [bump_mem, hB.mem_eq]; exact hmem
      · rw [bump_gused, hB.gused_eq, bump_gused, hJ.gused_eq, hI.gused_eq]
      · rw [bump_calls, hB.calls_eq, bump_calls, hJ.calls_eq, hI.calls_eq]
      · rw [bump_work, hB.work_eq, (hcong b hok.2.2.2).2, bump_work, hJ.work_eq, hI.work_eq, hcj.2]
        simp [cost, hcv]; ring
  | sum m b ihb =>
    intro n t dst rv ev σ hok hneed hdst ht hbv
    simp only [ok] at hok; simp only [need] at hneed
    have hM := NE.comp_spec E m n (t + 2) t rv ev σ hok.1 (by omega) (by omega) (by omega)
      (hbv.mono (fun _ _ => rfl) (by omega))
    have hpf1 : (Stmt.seq (b.comp (t + 1) (t + 2) (cons (t + 1) rv))
        (.ins (.core (.add t t (t + 1))))).PFree (t + 1) :=
      ⟨comp_pfree b (t + 1) (t + 2) _ (t + 1) (by omega) (by omega), by simp [PFree, wp]⟩
    have hpf0 : (Stmt.seq (b.comp (t + 1) (t + 2) (cons (t + 1) rv))
        (.ins (.core (.add t t (t + 1))))).PFree t :=
      ⟨comp_pfree b (t + 1) (t + 2) _ t (by omega) (by omega), by simp [PFree, wp]⟩
    have hτ₂t : (exec E (.core (.const t 0)) ((m.comp t (t + 2) rv).eval E σ)).ptrs t =
        m.den σ ev := hM.dst_eq
    obtain ⟨τ₃, h1, h2, h3, h4⟩ := eval_forN E (t + 1) t (Stmt.seq
      (b.comp (t + 1) (t + 2) (cons (t + 1) rv)) (.ins (.core (.add t t (t + 1)))))
      (by omega) hpf1 hpf0 (exec E (.core (.const t 0)) ((m.comp t (t + 2) rv).eval E σ))
      (fun j τ => τ.regs t = ∑ v ∈ Finset.range j, b.den σ (cons v ev) ∧
        (∀ x < t, τ.regs x = σ.regs x) ∧ (∀ x < t, τ.ptrs x = σ.ptrs x) ∧
        τ.mem = σ.mem ∧ τ.gused = σ.gused ∧ τ.calls = σ.calls ∧
        τ.work = σ.work + m.cost σ ev + 2 + ∑ v ∈ Finset.range j, (b.cost σ (cons v ev) + 4))
      (by
        refine ⟨by simp [exec], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp only [exec, bump_regs]
          rw [Function.update_of_ne (show x ≠ t by omega)]
          exact hM.regs_eq x (by omega)
        · intro x hx
          simp only [exec]
          rw [Function.update_of_ne (show x ≠ t + 1 by omega)]
          exact hM.ptrs_eq x (by omega) (by omega)
        · simp [exec, hM.mem_eq]
        · simp [exec, hM.gused_eq]
        · simp [exec, hM.calls_eq]
        · simp [exec, hM.work_eq])
      (by
        intro j τ hj hP hc hn
        obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hP
        have hbvj : BV (n + 1) (cons (t + 1) rv) (cons j ev) (t + 2) (bump τ 1) := by
          intro i hi
          cases i with
          | zero => exact ⟨by simp [cons], by simp [cons, hc]⟩
          | succ i =>
            have := hbv i (by omega)
            refine ⟨by simp [cons]; omega, ?_⟩
            simp only [cons, bump_ptrs]; rw [p3 _ this.1]; exact this.2
        have hBv := ihb (n + 1) (t + 2) (t + 1) (cons (t + 1) rv) (cons j ev) (bump τ 1) hok.2
          (by omega) (by omega) (by omega) hbvj
        have hcg := den_congr (σ := bump τ 1) (τ := σ) (fun x hx => p2 x (by omega))
          (fun x hx => p3 x (by omega)) p4 b (n + 1) (cons j ev) hok.2
        have hτt : ((b.comp (t + 1) (t + 2) (cons (t + 1) rv)).eval E (bump τ 1)).regs t =
            τ.regs t := hBv.regs_eq t (by omega) (by omega)
        simp only [loopIter]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · show (exec E (.core (.add t t (t + 1)))
            ((b.comp (t + 1) (t + 2) (cons (t + 1) rv)).eval E (bump τ 1))).regs t = _
          simp only [exec, Function.update_self]
          rw [hτt, hBv.dst_eq, hcg.1, p1, Finset.sum_range_succ]
        · intro x hx
          show (exec E (.core (.add t t (t + 1)))
            ((b.comp (t + 1) (t + 2) (cons (t + 1) rv)).eval E (bump τ 1))).regs x = _
          simp only [exec]
          rw [Function.update_of_ne (show x ≠ t by omega), hBv.regs_eq x (by omega) (by omega)]
          exact p2 x hx
        · intro x hx
          rw [Function.update_of_ne (show x ≠ t + 1 by omega)]
          show ((b.comp (t + 1) (t + 2) (cons (t + 1) rv)).eval E (bump τ 1)).ptrs x = _
          rw [hBv.ptrs_eq x (by omega)]; exact p3 x hx
        · show ((b.comp (t + 1) (t + 2) (cons (t + 1) rv)).eval E (bump τ 1)).mem = _
          rw [hBv.mem_eq]; exact p4
        · show ((b.comp (t + 1) (t + 2) (cons (t + 1) rv)).eval E (bump τ 1)).gused = _
          rw [hBv.gused_eq]; exact p5
        · show ((b.comp (t + 1) (t + 2) (cons (t + 1) rv)).eval E (bump τ 1)).calls = _
          rw [hBv.calls_eq]; exact p6
        · show ((b.comp (t + 1) (t + 2) (cons (t + 1) rv)).eval E (bump τ 1)).work + 1 + 2 = _
          rw [hBv.work_eq, hcg.2, bump_work, p7, Finset.sum_range_succ]; ring)
    rw [hτ₂t] at h1
    simp only [Int.toNat_natCast] at h1
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h1
    have hexp : ((RE.sum m b).comp dst t rv).eval E σ = (rcopy dst t).eval E
        ((forN (t + 1) t (Stmt.seq (b.comp (t + 1) (t + 2) (cons (t + 1) rv))
          (.ins (.core (.add t t (t + 1)))))).eval E
          (exec E (.core (.const t 0)) ((m.comp t (t + 2) rv).eval E σ))) := rfl
    rw [hexp, h4, eval_rcopy E dst t (by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [den, p1]
    · intro x hx hxd
      simp only [bump_regs]
      rw [Function.update_of_ne hxd, Function.update_of_ne (show x ≠ RZ by unfold RZ; omega)]
      exact p2 x hx
    · intro x hx; exact p3 x hx
    · exact p4
    · exact p5
    · exact p6
    · simp only [bump_work]; rw [p7]; simp only [cost]; ring

end RE

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_HS` -/

section

/-!
# Statements of the high-level language and their verified compiler

A statement denotes a function on configurations that only touches registers `< 500`, memory,
the Gaussian counter and the oracle counters. Its compiled code (temporaries `≥ t ≥ 500`) agrees
with the denotation on all of these, and its work is given exactly by `HS.cost`.
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt

/-- Agreement of two configurations on registers `< t`, memory, Gaussian and oracle counters. -/
structure Agree (t : ℕ) (σ ρ : State) : Prop where
  regs : ∀ x < t, σ.regs x = ρ.regs x
  ptrs : ∀ x < t, σ.ptrs x = ρ.ptrs x
  mem : σ.mem = ρ.mem
  gused : σ.gused = ρ.gused
  calls : σ.calls = ρ.calls

namespace Agree

theorem refl (t : ℕ) (σ : State) : Agree t σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩

theorem symm {t : ℕ} {σ ρ : State} (h : Agree t σ ρ) : Agree t ρ σ :=
  ⟨fun x hx => (h.regs x hx).symm, fun x hx => (h.ptrs x hx).symm, h.mem.symm, h.gused.symm,
    h.calls.symm⟩

theorem trans {t : ℕ} {σ ρ κ : State} (h₁ : Agree t σ ρ) (h₂ : Agree t ρ κ) : Agree t σ κ :=
  ⟨fun x hx => (h₁.regs x hx).trans (h₂.regs x hx), fun x hx => (h₁.ptrs x hx).trans (h₂.ptrs x hx),
    h₁.mem.trans h₂.mem, h₁.gused.trans h₂.gused, h₁.calls.trans h₂.calls⟩

theorem mono {t t' : ℕ} {σ ρ : State} (h : Agree t σ ρ) (ht : t' ≤ t) : Agree t' σ ρ :=
  ⟨fun x hx => h.regs x (by omega), fun x hx => h.ptrs x (by omega), h.mem, h.gused, h.calls⟩

theorem bump_left {t : ℕ} {σ ρ : State} (h : Agree t σ ρ) (w : ℕ) : Agree t (bump σ w) ρ :=
  ⟨h.regs, h.ptrs, h.mem, h.gused, h.calls⟩

theorem re {t : ℕ} {σ ρ : State} (h : Agree t σ ρ) (ht : 500 ≤ t) (e : RE) (he : e.ok 0)
    (ev : ℕ → ℕ) : e.den σ ev = e.den ρ ev ∧ e.cost σ ev = e.cost ρ ev :=
  RE.den_congr (fun x hx => h.regs x (by omega)) (fun p hp => h.ptrs p (by omega)) h.mem e 0 ev he

theorem ne {t : ℕ} {σ ρ : State} (h : Agree t σ ρ) (ht : 500 ≤ t) (i : NE) (hi : i.ok 0)
    (ev : ℕ → ℕ) : i.den σ ev = i.den ρ ev ∧ i.cost σ ev = i.cost ρ ev :=
  NE.den_congr (fun p hp => h.ptrs p (by omega)) 0 ev i hi

end Agree

theorem bv0 (rv ev : ℕ → ℕ) (t : ℕ) (σ : State) : BV 0 rv ev t σ :=
  fun i hi => absurd hi (Nat.not_lt_zero _)

/-- Statements. Loop counters are user pointer registers. -/
inductive HS : Type
  | skip : HS
  /-- `regs x := e`. -/
  | rset : ℕ → RE → HS
  /-- `ptrs p := e`. -/
  | pset : ℕ → NE → HS
  /-- `(region j)[i] := e`. -/
  | aset : ℕ → NE → RE → HS
  /-- `mem[i] := e` (a cell `≥ 0`). -/
  | cset : NE → RE → HS
  /-- `ptrs p := −1 − max (ptrs q) 0`. -/
  | negp : ℕ → ℕ → HS
  /-- `ptrs p := ⌈e⌉₊`. -/
  | ceil : ℕ → RE → HS
  /-- `regs x :=` the next Gaussian of the tape. -/
  | gauss : ℕ → HS
  /-- A call to channel `j` with its block at `ptrs p`. -/
  | orc : ℕ → ℕ → HS
  | seq : HS → HS → HS
  /-- `if c ≤ 0 then a else b`. -/
  | ifle : RE → HS → HS → HS
  /-- `if i ≤ j then a else b`. -/
  | ifn : NE → NE → HS → HS → HS
  /-- `for ptrs p := 0, …, n − 1 do a`. -/
  | loop : ℕ → NE → HS → HS

namespace HS

/-- The empty environment of bound variables. -/
def ev0 : ℕ → ℕ := fun _ => 0

/-- One round of a loop: the body, then the counter is incremented. -/
def loopStep (f : State → State) (p : ℕ) (τ : State) : State :=
  { f τ with ptrs := Function.update (f τ).ptrs p ((f τ).ptrs p + 1) }

/-- The state after `N` rounds of a loop with counter `p`. -/
def loopIt (f : State → State) (p N : ℕ) (σ : State) : State :=
  (loopStep f p)^[N] { σ with ptrs := Function.update σ.ptrs p 0 }

/-- The state at the end of a loop: the counter is reset to `0`. -/
def loopEnd (f : State → State) (p N : ℕ) (σ : State) : State :=
  { loopIt f p N σ with ptrs := Function.update (loopIt f p N σ).ptrs p 0 }

/-- Denotation. -/
def den (E : Env) : HS → State → State
  | .skip, σ => σ
  | .rset x e, σ => { σ with regs := Function.update σ.regs x (e.den σ ev0) }
  | .pset p e, σ => { σ with ptrs := Function.update σ.ptrs p (e.den σ ev0 : ℤ) }
  | .aset j i e, σ =>
      { σ with mem := Function.update σ.mem (cell (σ.ptrs PB) j (i.den σ ev0)) (e.den σ ev0) }
  | .cset i e, σ => { σ with mem := Function.update σ.mem (i.den σ ev0 : ℤ) (e.den σ ev0) }
  | .negp p q, σ => { σ with ptrs := Function.update σ.ptrs p (-1 - ((σ.ptrs q).toNat : ℤ)) }
  | .ceil p e, σ => { σ with ptrs := Function.update σ.ptrs p (⌈e.den σ ev0⌉₊ : ℤ) }
  | .gauss x, σ =>
      { σ with
        regs := Function.update σ.regs x (E.gtape σ.gused)
        gused := σ.gused + 1 }
  | .orc j p, σ =>
      { σ with
        mem := writeBlock σ.mem (σ.ptrs p) (E.chan j).outDim
          ((E.chan j).answer (σ.calls j)
            (fun i => if i < (E.chan j).inDim then σ.mem (σ.ptrs p + i) else 0))
        calls := Function.update σ.calls j (σ.calls j + 1) }
  | .seq a b, σ => b.den E (a.den E σ)
  | .ifle c a b, σ => if c.den σ ev0 ≤ 0 then a.den E σ else b.den E σ
  | .ifn i j a b, σ => if i.den σ ev0 ≤ j.den σ ev0 then a.den E σ else b.den E σ
  | .loop p n a, σ => loopEnd (a.den E) p (n.den σ ev0) σ

/-- Exact work of the compiled code. -/
def cost (E : Env) : HS → State → ℕ
  | .skip, _ => 1
  | .rset _ e, σ => e.cost σ ev0
  | .pset _ e, σ => e.cost σ ev0
  | .aset j i e, σ => i.cost σ ev0 + e.cost σ ev0 + (i.den σ ev0 * (RR + 4) + j + 4) + 1
  | .cset i e, σ => i.cost σ ev0 + e.cost σ ev0 + 1
  | .negp _ q, σ => (if σ.ptrs q ≤ 0 then 3 else 4) + (4 * (σ.ptrs q).toNat + 3)
  | .ceil _ e, σ => e.cost σ ev0 + (4 + 4 * ⌈e.den σ ev0⌉₊ + 1)
  | .gauss _, _ => 1
  | .orc j _, _ => 1 + (E.chan j).cost + (E.chan j).outDim
  | .seq a b, σ => a.cost E σ + b.cost E (a.den E σ)
  | .ifle c a b, σ => c.cost σ ev0 + (if c.den σ ev0 ≤ 0 then a.cost E σ + 1 else b.cost E σ + 2)
  | .ifn i j a b, σ => i.cost σ ev0 + j.cost σ ev0 +
      (if i.den σ ev0 ≤ j.den σ ev0 then a.cost E σ + 1 else b.cost E σ + 2)
  | .loop p n a, σ => n.cost σ ev0 + 1 +
      (∑ j ∈ Finset.range (n.den σ ev0), (a.cost E (loopIt (a.den E) p j σ) + 3)) + 2

/-- Temporaries needed above the base. -/
def need : HS → ℕ
  | .skip => 0
  | .rset _ e => e.need
  | .pset _ e => e.need
  | .aset _ i e => max i.need e.need + 1
  | .cset i e => max i.need e.need + 1
  | .negp _ _ => 1
  | .ceil _ e => e.need + 1
  | .gauss _ => 0
  | .orc _ _ => 0
  | .seq a b => max a.need b.need
  | .ifle c a b => max c.need (max a.need b.need) + 1
  | .ifn i j a b => max (max i.need j.need) (max a.need b.need) + 2
  | .loop _ n a => max n.need a.need + 1

/-- The statement never writes pointer register `q`. -/
def PW (q : ℕ) : HS → Prop
  | .skip => True
  | .rset _ _ => True
  | .pset p _ => p ≠ q
  | .aset _ _ _ => True
  | .cset _ _ => True
  | .negp p _ => p ≠ q
  | .ceil p _ => p ≠ q
  | .gauss _ => True
  | .orc _ _ => True
  | .seq a b => a.PW q ∧ b.PW q
  | .ifle _ a b => a.PW q ∧ b.PW q
  | .ifn _ _ a b => a.PW q ∧ b.PW q
  | .loop p _ a => p ≠ q ∧ a.PW q

/-- Well-formedness: user registers only, loop bodies keep their counter. -/
def ok : HS → Prop
  | .skip => True
  | .rset x e => x < 500 ∧ e.ok 0
  | .pset p e => p < 500 ∧ e.ok 0
  | .aset j i e => j < RR ∧ i.ok 0 ∧ e.ok 0
  | .cset i e => i.ok 0 ∧ e.ok 0
  | .negp p q => p < 500 ∧ q < 500
  | .ceil p e => p < 500 ∧ e.ok 0
  | .gauss x => x < 500
  | .orc _ p => p < 500
  | .seq a b => a.ok ∧ b.ok
  | .ifle c a b => c.ok 0 ∧ a.ok ∧ b.ok
  | .ifn i j a b => i.ok 0 ∧ j.ok 0 ∧ a.ok ∧ b.ok
  | .loop p n a => p < 500 ∧ n.ok 0 ∧ a.ok ∧ a.PW p

/-- No oracle call. -/
def NoOrc : HS → Prop
  | .orc _ _ => False
  | .seq a b => a.NoOrc ∧ b.NoOrc
  | .ifle _ a b => a.NoOrc ∧ b.NoOrc
  | .ifn _ _ a b => a.NoOrc ∧ b.NoOrc
  | .loop _ _ a => a.NoOrc
  | _ => True

/-- The compiled code, with temporaries `≥ t`. -/
def comp : HS → ℕ → Stmt
  | .skip, _ => Stmt.skip
  | .rset x e, t => e.comp x t ev0
  | .pset p e, t => e.comp p t ev0
  | .aset j i e, t => .seq (i.comp t (t + 1) ev0) (.seq (e.comp t (t + 1) ev0) (st j t t))
  | .cset i e, t =>
      .seq (i.comp t (t + 1) ev0) (.seq (e.comp t (t + 1) ev0) (.ins (.core (.store t t))))
  | .negp p q, t => .seq (pnat t q) (pneg p t)
  | .ceil p e, t => .seq (e.comp t (t + 1) ev0) (ceilM p t)
  | .gauss x, _ => .ins (.gauss x)
  | .orc j p, _ => .ins (.oracle j p)
  | .seq a b, t => .seq (a.comp t) (b.comp t)
  | .ifle c a b, t => .seq (c.comp t (t + 1) ev0) (.ifr t (a.comp (t + 1)) (b.comp (t + 1)))
  | .ifn i j a b, t => .seq (i.comp t (t + 2) ev0) (.seq (j.comp (t + 1) (t + 2) ev0)
      (.ifp t (t + 1) (a.comp (t + 2)) (b.comp (t + 2))))
  | .loop p n a, t => .seq (n.comp t (t + 1) ev0)
      (.seq (forN p t (a.comp (t + 1))) (.ins (.core (.pset p 0))))

end HS

namespace HS

theorem ok_pw : ∀ (s : HS), s.ok → ∀ q, 500 ≤ q → s.PW q := by
  intro s
  induction s with
  | skip => intro _ _ _; trivial
  | rset x e => intro _ _ _; trivial
  | pset p e => intro h q hq; simp only [ok] at h; simp only [PW]; omega
  | aset j i e => intro _ _ _; trivial
  | cset i e => intro _ _ _; trivial
  | negp p r => intro h q hq; simp only [ok] at h; simp only [PW]; omega
  | ceil p e => intro h q hq; simp only [ok] at h; simp only [PW]; omega
  | gauss x => intro _ _ _; trivial
  | orc j p => intro _ _ _; trivial
  | seq a b iha ihb => intro h q hq; exact ⟨iha h.1 q hq, ihb h.2 q hq⟩
  | ifle c a b iha ihb => intro h q hq; exact ⟨iha h.2.1 q hq, ihb h.2.2 q hq⟩
  | ifn i j a b iha ihb => intro h q hq; exact ⟨iha h.2.2.1 q hq, ihb h.2.2.2 q hq⟩
  | loop p n a iha => intro h q hq; exact ⟨by have := h.1; omega, iha h.2.2.1 q hq⟩

theorem pw_den (E : Env) : ∀ (s : HS) (q : ℕ), s.PW q → ∀ σ, (s.den E σ).ptrs q = σ.ptrs q := by
  intro s
  induction s with
  | skip => intro _ _ _; rfl
  | rset x e => intro _ _ _; rfl
  | pset p e => intro q h σ; simp only [PW] at h; simp [den, Function.update_of_ne (Ne.symm h)]
  | aset j i e => intro _ _ _; rfl
  | cset i e => intro _ _ _; rfl
  | negp p r => intro q h σ; simp only [PW] at h; simp [den, Function.update_of_ne (Ne.symm h)]
  | ceil p e => intro q h σ; simp only [PW] at h; simp [den, Function.update_of_ne (Ne.symm h)]
  | gauss x => intro _ _ _; rfl
  | orc j p => intro _ _ _; rfl
  | seq a b iha ihb => intro q h σ; simp only [den]; rw [ihb q h.2, iha q h.1]
  | ifle c a b iha ihb =>
    intro q h σ; simp only [den]; split_ifs
    · exact iha q h.1 σ
    · exact ihb q h.2 σ
  | ifn i j a b iha ihb =>
    intro q h σ; simp only [den]; split_ifs
    · exact iha q h.1 σ
    · exact ihb q h.2 σ
  | loop p n a iha =>
    intro q h σ
    simp only [den]
    have key : ∀ k, (loopIt (a.den E) p k σ).ptrs q = σ.ptrs q := by
      intro k
      induction k with
      | zero => simp [loopIt, Function.update_of_ne (Ne.symm h.1)]
      | succ k ih =>
        rw [loopIt, Function.iterate_succ_apply']
        simp only [loopStep]
        rw [Function.update_of_ne (Ne.symm h.1), iha q h.2]
        exact ih
    simp only [loopEnd]
    rw [Function.update_of_ne (Ne.symm h.1)]
    exact key _

theorem den_congr (E : Env) : ∀ (s : HS), s.ok → ∀ (t : ℕ), 500 ≤ t → ∀ (σ ρ : State),
    Agree t σ ρ → Agree t (s.den E σ) (s.den E ρ) ∧ s.cost E σ = s.cost E ρ := by
  intro s
  induction s with
  | skip => intro _ t ht σ ρ h; exact ⟨h, rfl⟩
  | rset x e =>
    intro hok t ht σ ρ h
    obtain ⟨he1, he2⟩ := h.re ht e hok.2 ev0
    refine ⟨⟨fun y hy => ?_, h.ptrs, h.mem, h.gused, h.calls⟩, he2⟩
    simp only [den]
    by_cases hyx : y = x
    · subst hyx; simp [he1]
    · simp [Function.update_of_ne hyx, h.regs y hy]
  | pset p e =>
    intro hok t ht σ ρ h
    obtain ⟨he1, he2⟩ := h.ne ht e hok.2 ev0
    refine ⟨⟨h.regs, fun y hy => ?_, h.mem, h.gused, h.calls⟩, he2⟩
    simp only [den]
    by_cases hyp : y = p
    · subst hyp; simp [he1]
    · simp [Function.update_of_ne hyp, h.ptrs y hy]
  | aset j i e =>
    intro hok t ht σ ρ h
    obtain ⟨hi1, hi2⟩ := h.ne ht i hok.2.1 ev0
    obtain ⟨he1, he2⟩ := h.re ht e hok.2.2 ev0
    have hPB : σ.ptrs PB = ρ.ptrs PB := h.ptrs PB (by unfold PB; omega)
    refine ⟨⟨h.regs, h.ptrs, ?_, h.gused, h.calls⟩, ?_⟩
    · simp [den, hi1, he1, hPB, h.mem]
    · simp [cost, hi1, hi2, he2]
  | cset i e =>
    intro hok t ht σ ρ h
    obtain ⟨hi1, hi2⟩ := h.ne ht i hok.1 ev0
    obtain ⟨he1, he2⟩ := h.re ht e hok.2 ev0
    refine ⟨⟨h.regs, h.ptrs, ?_, h.gused, h.calls⟩, ?_⟩
    · simp [den, hi1, he1, h.mem]
    · simp [cost, hi2, he2]
  | negp p q =>
    intro hok t ht σ ρ h
    have hq : σ.ptrs q = ρ.ptrs q := h.ptrs q (by have := hok.2; omega)
    refine ⟨⟨h.regs, fun y hy => ?_, h.mem, h.gused, h.calls⟩, by simp [cost, hq]⟩
    simp only [den]
    by_cases hyp : y = p
    · subst hyp; simp [hq]
    · simp [Function.update_of_ne hyp, h.ptrs y hy]
  | ceil p e =>
    intro hok t ht σ ρ h
    obtain ⟨he1, he2⟩ := h.re ht e hok.2 ev0
    refine ⟨⟨h.regs, fun y hy => ?_, h.mem, h.gused, h.calls⟩, by simp [cost, he1, he2]⟩
    simp only [den]
    by_cases hyp : y = p
    · subst hyp; simp [he1]
    · simp [Function.update_of_ne hyp, h.ptrs y hy]
  | gauss x =>
    intro hok t ht σ ρ h
    refine ⟨⟨fun y hy => ?_, h.ptrs, h.mem, by simp [den, h.gused], h.calls⟩, rfl⟩
    simp only [den]
    by_cases hyx : y = x
    · subst hyx; simp [h.gused]
    · simp [Function.update_of_ne hyx, h.regs y hy]
  | orc j p =>
    intro hok t ht σ ρ h
    have hp : σ.ptrs p = ρ.ptrs p := h.ptrs p (by simp only [ok] at hok; omega)
    exact ⟨⟨h.regs, h.ptrs, by simp [den, hp, h.mem, h.calls], h.gused, by simp [den, h.calls]⟩, rfl⟩
  | seq a b iha ihb =>
    intro hok t ht σ ρ h
    obtain ⟨h1, h2⟩ := iha hok.1 t ht σ ρ h
    obtain ⟨h3, h4⟩ := ihb hok.2 t ht _ _ h1
    exact ⟨h3, by simp only [cost]; rw [h2, h4]⟩
  | ifle c a b iha ihb =>
    intro hok t ht σ ρ h
    obtain ⟨hc1, hc2⟩ := h.re ht c hok.1 ev0
    obtain ⟨h1, h2⟩ := iha hok.2.1 t ht σ ρ h
    obtain ⟨h3, h4⟩ := ihb hok.2.2 t ht σ ρ h
    by_cases hcv : c.den σ ev0 ≤ 0
    · have hcv' : c.den ρ ev0 ≤ 0 := hc1 ▸ hcv
      exact ⟨by simp only [den, if_pos hcv, if_pos hcv']; exact h1,
        by simp only [cost, if_pos hcv, if_pos hcv']; rw [hc2, h2]⟩
    · have hcv' : ¬ c.den ρ ev0 ≤ 0 := hc1 ▸ hcv
      exact ⟨by simp only [den, if_neg hcv, if_neg hcv']; exact h3,
        by simp only [cost, if_neg hcv, if_neg hcv']; rw [hc2, h4]⟩
  | ifn i j a b iha ihb =>
    intro hok t ht σ ρ h
    obtain ⟨hi1, hi2⟩ := h.ne ht i hok.1 ev0
    obtain ⟨hj1, hj2⟩ := h.ne ht j hok.2.1 ev0
    obtain ⟨h1, h2⟩ := iha hok.2.2.1 t ht σ ρ h
    obtain ⟨h3, h4⟩ := ihb hok.2.2.2 t ht σ ρ h
    by_cases hcv : i.den σ ev0 ≤ j.den σ ev0
    · have hcv' : i.den ρ ev0 ≤ j.den ρ ev0 := by rw [← hi1, ← hj1]; exact hcv
      exact ⟨by simp only [den, if_pos hcv, if_pos hcv']; exact h1,
        by simp only [cost, if_pos hcv, if_pos hcv']; rw [hi2, hj2, h2]⟩
    · have hcv' : ¬ i.den ρ ev0 ≤ j.den ρ ev0 := by rw [← hi1, ← hj1]; exact hcv
      exact ⟨by simp only [den, if_neg hcv, if_neg hcv']; exact h3,
        by simp only [cost, if_neg hcv, if_neg hcv']; rw [hi2, hj2, h4]⟩
  | loop p n a iha =>
    intro hok t ht σ ρ h
    obtain ⟨hp, hn, ha, hpw⟩ := hok
    obtain ⟨hn1, hn2⟩ := h.ne ht n hn ev0
    have hstep : ∀ X Y, Agree t X Y →
        Agree t (loopStep (a.den E) p X) (loopStep (a.den E) p Y) := by
      intro X Y hXY
      have h1 := (iha ha t ht X Y hXY).1
      refine ⟨h1.regs, fun y hy => ?_, h1.mem, h1.gused, h1.calls⟩
      simp only [loopStep]
      by_cases hyp : y = p
      · subst hyp; simp [h1.ptrs y hy]
      · simp [Function.update_of_ne hyp, h1.ptrs y hy]
    have h0 : Agree t { σ with ptrs := Function.update σ.ptrs p 0 }
        { ρ with ptrs := Function.update ρ.ptrs p 0 } := by
      refine ⟨h.regs, fun y hy => ?_, h.mem, h.gused, h.calls⟩
      by_cases hyp : y = p
      · subst hyp; simp
      · simp [Function.update_of_ne hyp, h.ptrs y hy]
    have key : ∀ k, Agree t (loopIt (a.den E) p k σ) (loopIt (a.den E) p k ρ) := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [loopIt, loopIt, Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hstep _ _ ih
    refine ⟨?_, ?_⟩
    · simp only [den]; rw [hn1]
      have hk := key (n.den ρ ev0)
      refine ⟨hk.regs, fun y hy => ?_, hk.mem, hk.gused, hk.calls⟩
      simp only [loopEnd]
      by_cases hyp : y = p
      · subst hyp; simp
      · rw [Function.update_of_ne hyp, Function.update_of_ne hyp]; exact hk.ptrs y hy
    · simp only [cost]
      rw [hn1, hn2]
      have : ∑ k ∈ Finset.range (n.den ρ ev0), (a.cost E (loopIt (a.den E) p k σ) + 3) =
          ∑ k ∈ Finset.range (n.den ρ ev0), (a.cost E (loopIt (a.den E) p k ρ) + 3) :=
        Finset.sum_congr rfl fun k _ => by rw [(iha ha t ht _ _ (key k)).2]
      rw [this]

end HS

namespace HS

theorem comp_pfree : ∀ (s : HS) (t q : ℕ), q < t → q < 1000 → s.PW q → (s.comp t).PFree q := by
  intro s
  induction s with
  | skip => intro t q _ hq _; simp [comp, Stmt.skip, PFree, wp, TS]; omega
  | rset x e => intro t q hqt hq _; exact RE.comp_pfree e x t ev0 q hqt hq
  | pset p e => intro t q hqt hq h; exact NE.comp_pfree e p t ev0 q hqt (Ne.symm h) hq
  | aset j i e =>
    intro t q hqt hq _
    exact ⟨NE.comp_pfree i t (t + 1) ev0 q (by omega) (by omega) hq,
      RE.comp_pfree e t (t + 1) ev0 q (by omega) hq,
      addr_pfree T0 j t q hq (by unfold T0; omega), by simp [PFree, wp]⟩
  | cset i e =>
    intro t q hqt hq _
    exact ⟨NE.comp_pfree i t (t + 1) ev0 q (by omega) (by omega) hq,
      RE.comp_pfree e t (t + 1) ev0 q (by omega) hq, by simp [PFree, wp]⟩
  | negp p r =>
    intro t q hqt hq h
    simp only [PW] at h
    simp [comp, pnat, pneg, forN, PFree, wp, TZ, T2]; omega
  | ceil p e =>
    intro t q hqt hq h
    simp only [PW] at h
    refine ⟨RE.comp_pfree e t (t + 1) ev0 q (by omega) hq, ?_⟩
    simp [ceilM, PFree, wp]; omega
  | gauss x => intro _ _ _ _ _; simp [comp, PFree, wp]
  | orc j p => intro _ _ _ _ _; simp [comp, PFree, wp]
  | seq a b iha ihb => intro t q hqt hq h; exact ⟨iha t q hqt hq h.1, ihb t q hqt hq h.2⟩
  | ifle c a b iha ihb =>
    intro t q hqt hq h
    exact ⟨RE.comp_pfree c t (t + 1) ev0 q (by omega) hq, iha (t + 1) q (by omega) hq h.1,
      ihb (t + 1) q (by omega) hq h.2⟩
  | ifn i j a b iha ihb =>
    intro t q hqt hq h
    exact ⟨NE.comp_pfree i t (t + 2) ev0 q (by omega) (by omega) hq,
      NE.comp_pfree j (t + 1) (t + 2) ev0 q (by omega) (by omega) hq,
      iha (t + 2) q (by omega) hq h.1, ihb (t + 2) q (by omega) hq h.2⟩
  | loop p n a iha =>
    intro t q hqt hq h
    exact ⟨NE.comp_pfree n t (t + 1) ev0 q (by omega) (by omega) hq,
      ⟨by simp [PFree, wp]; exact h.1, h.1, iha (t + 1) q (by omega) hq h.2⟩,
      by simp [PFree, wp]; exact h.1⟩

theorem comp_wf : ∀ (s : HS) (t : ℕ), s.ok → t + s.need ≤ 1000 → 500 ≤ t → (s.comp t).WF := by
  intro s
  induction s with
  | skip => intro _ _ _ _; trivial
  | rset x e =>
    intro t h hn ht; exact RE.comp_wf e x t ev0 hn (by have := h.1; omega)
  | pset p e =>
    intro t h hn ht; exact NE.comp_wf e p t ev0 hn (by have := h.1; omega)
  | aset j i e =>
    intro t h hn ht
    simp only [need] at hn
    exact ⟨NE.comp_wf i t (t + 1) ev0 (by omega) (by omega),
      RE.comp_wf e t (t + 1) ev0 (by omega) (by omega),
      addr_wf T0 j t (by unfold T0 T1; omega) (by unfold T0 TS; omega) (by unfold T0; omega)
        (by omega), trivial⟩
  | cset i e =>
    intro t h hn ht
    simp only [need] at hn
    exact ⟨NE.comp_wf i t (t + 1) ev0 (by omega) (by omega),
      RE.comp_wf e t (t + 1) ev0 (by omega) (by omega), trivial⟩
  | negp p r =>
    intro t h hn ht
    simp only [ok] at h; simp only [need] at hn
    simp [comp, pnat, pneg, forN, WF, PFree, wp, Plain, TZ, T2]; omega
  | ceil p e =>
    intro t h hn ht
    simp only [need] at hn
    refine ⟨RE.comp_wf e t (t + 1) ev0 (by omega) (by omega), ?_⟩
    simp [ceilM, WF, Plain]
  | gauss x => intro _ _ _ _; trivial
  | orc j p => intro _ _ _ _; trivial
  | seq a b iha ihb =>
    intro t h hn ht
    simp only [need] at hn
    exact ⟨iha t h.1 (by omega) ht, ihb t h.2 (by omega) ht⟩
  | ifle c a b iha ihb =>
    intro t h hn ht
    simp only [need] at hn
    exact ⟨RE.comp_wf c t (t + 1) ev0 (by omega) (by omega), iha (t + 1) h.2.1 (by omega) (by omega),
      ihb (t + 1) h.2.2 (by omega) (by omega)⟩
  | ifn i j a b iha ihb =>
    intro t h hn ht
    simp only [need] at hn
    exact ⟨NE.comp_wf i t (t + 2) ev0 (by omega) (by omega),
      NE.comp_wf j (t + 1) (t + 2) ev0 (by omega) (by omega),
      iha (t + 2) h.2.2.1 (by omega) (by omega), ihb (t + 2) h.2.2.2 (by omega) (by omega)⟩
  | loop p n a iha =>
    intro t h hn ht
    obtain ⟨hp, hn', ha, hpw⟩ := h
    simp only [need] at hn
    exact ⟨NE.comp_wf n t (t + 1) ev0 (by omega) (by omega), ⟨trivial,
      iha (t + 1) ha (by omega) (by omega), by omega,
      comp_pfree a (t + 1) p (by omega) (by omega) hpw,
      comp_pfree a (t + 1) t (by omega) (by omega) (ok_pw a ha t ht)⟩, trivial⟩

theorem comp_adm : ∀ (s : HS) (t : ℕ), (s.comp t).Adm := by
  intro s
  induction s with
  | skip => intro _; simp [comp, Stmt.skip, Adm]
  | rset x e => intro t; exact RE.comp_adm e x t ev0
  | pset p e => intro t; exact NE.comp_adm e p t ev0
  | aset j i e =>
    intro t
    exact ⟨NE.comp_adm i t (t + 1) ev0, RE.comp_adm e t (t + 1) ev0, addr_adm T0 j t,
      by simp [Adm]⟩
  | cset i e =>
    intro t
    exact ⟨NE.comp_adm i t (t + 1) ev0, RE.comp_adm e t (t + 1) ev0, by simp [Adm]⟩
  | negp p r => intro t; simp [comp, pnat, pneg, forN, Adm]
  | ceil p e =>
    intro t
    refine ⟨RE.comp_adm e t (t + 1) ev0, ?_⟩
    simp [ceilM, Adm]
    first
      | exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
      | exact ⟨0, by simp⟩
      | skip
  | gauss x => intro _; simp [comp, Adm]
  | orc j p => intro _; simp [comp, Adm]
  | seq a b iha ihb => intro t; exact ⟨iha t, ihb t⟩
  | ifle c a b iha ihb => intro t; exact ⟨RE.comp_adm c t (t + 1) ev0, iha _, ihb _⟩
  | ifn i j a b iha ihb =>
    intro t
    exact ⟨NE.comp_adm i t (t + 2) ev0, NE.comp_adm j (t + 1) (t + 2) ev0, iha _, ihb _⟩
  | loop p n a iha =>
    intro t
    exact ⟨NE.comp_adm n t (t + 1) ev0, ⟨by simp [Adm], iha _⟩, by simp [Adm]⟩

theorem comp_ofree : ∀ (s : HS) (t : ℕ), s.NoOrc → (s.comp t).OFree := by
  intro s
  induction s with
  | skip => intro _ _; simp [comp, Stmt.skip, OFree]
  | rset x e => intro t _; exact RE.comp_ofree e x t ev0
  | pset p e => intro t _; exact NE.comp_ofree e p t ev0
  | aset j i e =>
    intro t _
    exact ⟨NE.comp_ofree i t (t + 1) ev0, RE.comp_ofree e t (t + 1) ev0, addr_ofree T0 j t,
      by simp [OFree]⟩
  | cset i e =>
    intro t _
    exact ⟨NE.comp_ofree i t (t + 1) ev0, RE.comp_ofree e t (t + 1) ev0, by simp [OFree]⟩
  | negp p r => intro t _; simp [comp, pnat, pneg, forN, OFree]
  | ceil p e => intro t _; exact ⟨RE.comp_ofree e t (t + 1) ev0, by simp [ceilM, OFree]⟩
  | gauss x => intro _ _; simp [comp, OFree]
  | orc j p => intro _ h; exact h.elim
  | seq a b iha ihb => intro t h; exact ⟨iha t h.1, ihb t h.2⟩
  | ifle c a b iha ihb => intro t h; exact ⟨RE.comp_ofree c t (t + 1) ev0, iha _ h.1, ihb _ h.2⟩
  | ifn i j a b iha ihb =>
    intro t h
    exact ⟨NE.comp_ofree i t (t + 2) ev0, NE.comp_ofree j (t + 1) (t + 2) ev0, iha _ h.1,
      ihb _ h.2⟩
  | loop p n a iha =>
    intro t h
    exact ⟨NE.comp_ofree n t (t + 1) ev0, ⟨by simp [OFree], iha _ h⟩, by simp [OFree]⟩

end HS

namespace HS

/-- Correctness of the compiled code. -/
def Spec (E : Env) (s : HS) : Prop :=
  ∀ (t : ℕ) (σ : State), s.ok → t + s.need ≤ 1000 → 500 ≤ t →
    Agree t ((s.comp t).eval E σ) (s.den E σ) ∧
    ((s.comp t).eval E σ).work = σ.work + s.cost E σ ∧ (s.comp t).Fits E σ

theorem st_noW (j t : ℕ) : (st j t t).NoW := ⟨addr_noW _ _ _, trivial⟩

theorem comp_spec (E : Env) : ∀ s : HS, Spec E s := by
  intro s
  induction s with
  | skip =>
    intro t σ _ _ _
    refine ⟨?_, ?_, trivial⟩
    · rw [show (HS.skip.comp t) = Stmt.skip from rfl, eval_skip]; exact (Agree.refl t σ).bump_left 1
    · rw [show (HS.skip.comp t) = Stmt.skip from rfl, eval_skip]; simp [bump, cost]
  | rset x e =>
    intro t σ hok hneed ht
    obtain ⟨hx, he⟩ := hok
    have h := RE.comp_spec E e 0 t x ev0 ev0 σ he hneed (by omega) ht (bv0 _ _ _ _)
    refine ⟨⟨fun y hy => ?_, fun y hy => h.ptrs_eq y hy, h.mem_eq, h.gused_eq, h.calls_eq⟩,
      h.work_eq, Stmt.fits_of_noW E _ (RE.comp_noW _ _ _ _) σ⟩
    simp only [den]
    by_cases hyx : y = x
    · subst hyx; rw [Function.update_self]; exact h.dst_eq
    · rw [Function.update_of_ne hyx]; exact h.regs_eq y hy hyx
  | pset p e =>
    intro t σ hok hneed ht
    obtain ⟨hp, he⟩ := hok
    have h := NE.comp_spec E e 0 t p ev0 ev0 σ he hneed (by omega) ht (bv0 _ _ _ _)
    refine ⟨⟨fun y hy => h.regs_eq y hy, fun y hy => ?_, h.mem_eq, h.gused_eq, h.calls_eq⟩,
      h.work_eq, Stmt.fits_of_noW E _ (NE.comp_noW _ _ _ _) σ⟩
    simp only [den]
    by_cases hyp : y = p
    · subst hyp; rw [Function.update_self]; exact h.dst_eq
    · rw [Function.update_of_ne hyp]; exact h.ptrs_eq y hy hyp
  | aset j i e =>
    intro t σ hok hneed ht
    obtain ⟨hj, hi, he⟩ := hok
    simp only [need] at hneed
    have hI := NE.comp_spec E i 0 (t + 1) t ev0 ev0 σ hi (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₁ := (i.comp t (t + 1) ev0).eval E σ with hσ₁
    have hE := RE.comp_spec E e 0 (t + 1) t ev0 ev0 σ₁ he (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₂ := (e.comp t (t + 1) ev0).eval E σ₁ with hσ₂
    have hc := RE.den_congr (σ := σ₁) (τ := σ) (fun x hx => hI.regs_eq x (by omega))
      (fun x hx => hI.ptrs_eq x (by omega) (by omega)) hI.mem_eq e 0 ev0 he
    have h2t : σ₂.ptrs t = (i.den σ ev0 : ℤ) := by
      rw [hE.ptrs_eq t (by omega)]; exact hI.dst_eq
    have hS := eval_st E j t t (by omega) σ₂ (by rw [h2t]; positivity)
    have hPB : σ₂.ptrs PB = σ.ptrs PB := by
      rw [hE.ptrs_eq PB (by unfold PB; omega)]
      exact hI.ptrs_eq PB (by unfold PB; omega) (by unfold PB; omega)
    have hcomp : (HS.aset j i e).comp t = .seq (i.comp t (t + 1) ev0)
        (.seq (e.comp t (t + 1) ev0) (st j t t)) := rfl
    have hev : ((HS.aset j i e).comp t).eval E σ = (st j t t).eval E σ₂ := by
      rw [hcomp]; rfl
    rw [hev, hS]
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [addrRes, den]
      rw [hE.regs_eq y (by omega) (by omega), hI.regs_eq y (by omega)]
    · simp only [addrRes, den]
      rw [Function.update_of_ne (show y ≠ T1 by unfold T1; omega),
        Function.update_of_ne (show y ≠ T0 by unfold T0; omega),
        hE.ptrs_eq y (by omega), hI.ptrs_eq y (by omega) (by omega)]
    · simp only [den]
      rw [hPB, h2t, hE.dst_eq, hc.1, hE.mem_eq, hI.mem_eq]
      simp
    · simp only [addrRes, den]; rw [hE.gused_eq, hI.gused_eq]
    · simp only [addrRes, den]; rw [hE.calls_eq, hI.calls_eq]
    · simp only [addrRes, cost]
      rw [hE.work_eq, hI.work_eq, h2t, hc.2]
      simp; ring
    · exact Stmt.fits_of_noW E _ (show ((HS.aset j i e).comp t).NoW from
        ⟨NE.comp_noW _ _ _ _, RE.comp_noW _ _ _ _, st_noW j t⟩) σ
  | cset i e =>
    intro t σ hok hneed ht
    obtain ⟨hi, he⟩ := hok
    simp only [need] at hneed
    have hI := NE.comp_spec E i 0 (t + 1) t ev0 ev0 σ hi (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₁ := (i.comp t (t + 1) ev0).eval E σ with hσ₁
    have hE := RE.comp_spec E e 0 (t + 1) t ev0 ev0 σ₁ he (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₂ := (e.comp t (t + 1) ev0).eval E σ₁ with hσ₂
    have hc := RE.den_congr (σ := σ₁) (τ := σ) (fun x hx => hI.regs_eq x (by omega))
      (fun x hx => hI.ptrs_eq x (by omega) (by omega)) hI.mem_eq e 0 ev0 he
    have h2t : σ₂.ptrs t = (i.den σ ev0 : ℤ) := by
      rw [hE.ptrs_eq t (by omega)]; exact hI.dst_eq
    have hev : ((HS.cset i e).comp t).eval E σ = exec E (.core (.store t t)) σ₂ := rfl
    rw [hev]
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [exec, den]
      rw [hE.regs_eq y (by omega) (by omega), hI.regs_eq y (by omega)]
    · simp only [exec, den]
      rw [hE.ptrs_eq y (by omega), hI.ptrs_eq y (by omega) (by omega)]
    · simp only [exec, den]
      rw [h2t, hE.dst_eq, hc.1, hE.mem_eq, hI.mem_eq]
    · simp only [exec, den]; rw [hE.gused_eq, hI.gused_eq]
    · simp only [exec, den]; rw [hE.calls_eq, hI.calls_eq]
    · simp only [exec, cost]
      rw [hE.work_eq, hI.work_eq, hc.2]; ring
    · exact Stmt.fits_of_noW E _ (show ((HS.cset i e).comp t).NoW from
        ⟨NE.comp_noW _ _ _ _, RE.comp_noW _ _ _ _, trivial⟩) σ
  | negp p q =>
    intro t σ hok hneed ht
    obtain ⟨hp, hq⟩ := hok
    simp only [need] at hneed
    have h1 := eval_pnat E t q (by omega) (by omega) σ
    set σ₁ := (pnat t q).eval E σ with hσ₁
    have h1t : σ₁.ptrs t = ((σ.ptrs q).toNat : ℤ) := by
      rw [h1]; simp
    have h2 := eval_pneg E p t (by omega) (by omega) (by omega) σ₁ (by rw [h1t]; positivity)
    have hev : ((HS.negp p q).comp t).eval E σ = (pneg p t).eval E σ₁ := rfl
    rw [hev, h2]
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [den]; rw [h1]
    · simp only [den]
      rw [Function.update_of_ne (show y ≠ T2 by unfold T2; omega)]
      by_cases hyp : y = p
      · subst hyp; rw [Function.update_self, Function.update_self, h1t]
      · rw [Function.update_of_ne hyp, Function.update_of_ne hyp, h1]
        simp only
        rw [Function.update_of_ne (show y ≠ t by omega),
          Function.update_of_ne (show y ≠ TZ by unfold TZ; omega)]
    · simp only [den]; rw [h1]
    · simp only [den]; rw [h1]
    · simp only [den]; rw [h1]
    · have hw1 : σ₁.work = σ.work + (if σ.ptrs q ≤ 0 then 3 else 4) := by rw [h1]
      simp only [cost]; rw [h1t, Int.toNat_natCast, hw1]; ring
    · exact Stmt.fits_of_noW E _ (show ((HS.negp p q).comp t).NoW from
        ⟨⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩) σ
  | ceil p e =>
    intro t σ hok hneed ht
    obtain ⟨hp, he⟩ := hok
    simp only [need] at hneed
    have hE := RE.comp_spec E e 0 (t + 1) t ev0 ev0 σ he (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₁ := (e.comp t (t + 1) ev0).eval E σ with hσ₁
    obtain ⟨hC, hF⟩ := eval_ceilM E p t (by omega) (by omega) σ₁
    have hev : ((HS.ceil p e).comp t).eval E σ = (ceilM p t).eval E σ₁ := rfl
    rw [hev, hC]
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, ?_, ?_, ?_⟩, ?_, ⟨Stmt.fits_of_noW E _
      (RE.comp_noW _ _ _ _) σ, hF⟩⟩
    · simp only [bump, ceilSt, den]
      rw [Function.update_of_ne (show y ≠ R1 by unfold R1; omega),
        Function.update_of_ne (show y ≠ RA by unfold RA; omega),
        Function.update_of_ne (show y ≠ RZ by unfold RZ; omega)]
      exact hE.regs_eq y (by omega) (by omega)
    · simp only [bump, ceilSt, den]
      by_cases hyp : y = p
      · subst hyp; rw [Function.update_self, Function.update_self, hE.dst_eq]
      · rw [Function.update_of_ne hyp, Function.update_of_ne hyp]
        exact hE.ptrs_eq y (by omega)
    · simp only [bump, ceilSt, den]; exact hE.mem_eq
    · simp only [bump, ceilSt, den]; exact hE.gused_eq
    · simp only [bump, ceilSt, den]; exact hE.calls_eq
    · simp only [bump, ceilSt, cost]; rw [hE.work_eq, hE.dst_eq]; ring
  | gauss x =>
    intro t σ hok _ _
    refine ⟨⟨fun y hy => rfl, fun y hy => rfl, rfl, rfl, rfl⟩, rfl, trivial⟩
  | orc j p =>
    intro t σ hok _ _
    refine ⟨⟨fun y hy => rfl, fun y hy => rfl, rfl, rfl, rfl⟩, ?_, trivial⟩
    show (exec E (.oracle j p) σ).work = _
    simp [exec, cost]; ring
  | seq a b iha ihb =>
    intro t σ hok hneed ht
    simp only [need] at hneed
    obtain ⟨h1, h2, h3⟩ := iha t σ hok.1 (by omega) ht
    obtain ⟨h4, h5, h6⟩ := ihb t ((a.comp t).eval E σ) hok.2 (by omega) ht
    obtain ⟨h7, h8⟩ := den_congr E b hok.2 t ht _ _ h1
    refine ⟨h4.trans h7, ?_, ⟨h3, h6⟩⟩
    show ((b.comp t).eval E ((a.comp t).eval E σ)).work = _
    rw [h5, h2, h8]; simp only [cost]; ring
  | ifle c a b iha ihb =>
    intro t σ hok hneed ht
    obtain ⟨hc, ha, hb⟩ := hok
    simp only [need] at hneed
    have hC := RE.comp_spec E c 0 (t + 1) t ev0 ev0 σ hc (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₁ := (c.comp t (t + 1) ev0).eval E σ with hσ₁
    have hcc := RE.den_congr (σ := σ₁) (τ := σ) (fun x hx => hC.regs_eq x (by omega) (by omega))
      (fun x hx => hC.ptrs_eq x (by omega)) hC.mem_eq c 0 ev0 hc
    have hag : Agree t (bump σ₁ 1) σ :=
      ⟨fun y hy => hC.regs_eq y (by omega) (by omega), fun y hy => hC.ptrs_eq y (by omega),
        hC.mem_eq, hC.gused_eq, hC.calls_eq⟩
    have hev : ((HS.ifle c a b).comp t).eval E σ =
        (Stmt.ifr t (a.comp (t + 1)) (b.comp (t + 1))).eval E σ₁ := rfl
    rw [hev]
    by_cases hcv : c.den σ ev0 ≤ 0
    · have h' : σ₁.regs t ≤ 0 := by rw [hC.dst_eq]; exact hcv
      have hE : (Stmt.ifr t (a.comp (t + 1)) (b.comp (t + 1))).eval E σ₁ =
          (a.comp (t + 1)).eval E (bump σ₁ 1) := by
        show (if _ ≤ 0 then _ else _) = _
        rw [if_pos h']
      rw [hE]
      obtain ⟨h1, h2, h3⟩ := iha (t + 1) (bump σ₁ 1) ha (by omega) (by omega)
      obtain ⟨h4, h5⟩ := den_congr E a ha t ht _ _ hag
      refine ⟨?_, ?_, ?_⟩
      · simp only [den, if_pos hcv]; exact (h1.mono (by omega)).trans h4
      · rw [h2, h5]; simp only [bump, cost, if_pos hcv]; rw [hC.work_eq]; ring
      · refine ⟨Stmt.fits_of_noW E _ (RE.comp_noW _ _ _ _) σ, ?_⟩
        show (if _ ≤ 0 then _ else _)
        rw [if_pos h']; exact h3
    · have h' : ¬ σ₁.regs t ≤ 0 := by rw [hC.dst_eq]; exact hcv
      have hE : (Stmt.ifr t (a.comp (t + 1)) (b.comp (t + 1))).eval E σ₁ =
          bump ((b.comp (t + 1)).eval E (bump σ₁ 1)) 1 := by
        show (if _ ≤ 0 then _ else _) = _
        rw [if_neg h']
      rw [hE]
      obtain ⟨h1, h2, h3⟩ := ihb (t + 1) (bump σ₁ 1) hb (by omega) (by omega)
      obtain ⟨h4, h5⟩ := den_congr E b hb t ht _ _ hag
      refine ⟨?_, ?_, ?_⟩
      · simp only [den, if_neg hcv]; exact ((h1.mono (by omega)).bump_left 1).trans h4
      · rw [bump_work, h2, h5]; simp only [bump, cost, if_neg hcv]; rw [hC.work_eq]; ring
      · refine ⟨Stmt.fits_of_noW E _ (RE.comp_noW _ _ _ _) σ, ?_⟩
        show (if _ ≤ 0 then _ else _)
        rw [if_neg h']; exact h3
  | ifn i j a b iha ihb =>
    intro t σ hok hneed ht
    obtain ⟨hi, hj, ha, hb⟩ := hok
    simp only [need] at hneed
    have hI := NE.comp_spec E i 0 (t + 2) t ev0 ev0 σ hi (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₁ := (i.comp t (t + 2) ev0).eval E σ with hσ₁
    have hJ := NE.comp_spec E j 0 (t + 2) (t + 1) ev0 ev0 σ₁ hj (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₂ := (j.comp (t + 1) (t + 2) ev0).eval E σ₁ with hσ₂
    have hcj := NE.den_congr (σ := σ₁) (τ := σ) (fun x hx => hI.ptrs_eq x (by omega) (by omega))
      0 ev0 j hj
    have h2t : σ₂.ptrs t = i.den σ ev0 := by
      rw [hJ.ptrs_eq t (by omega) (by omega)]; exact hI.dst_eq
    have h2t1 : σ₂.ptrs (t + 1) = j.den σ ev0 := by rw [hJ.dst_eq, hcj.1]
    have hag : Agree t (bump σ₂ 1) σ :=
      ⟨fun y hy => by
          show σ₂.regs y = σ.regs y
          rw [hJ.regs_eq y (by omega), hI.regs_eq y (by omega)],
        fun y hy => by
          show σ₂.ptrs y = σ.ptrs y
          rw [hJ.ptrs_eq y (by omega) (by omega), hI.ptrs_eq y (by omega) (by omega)],
        by show σ₂.mem = σ.mem; rw [hJ.mem_eq, hI.mem_eq],
        by show σ₂.gused = σ.gused; rw [hJ.gused_eq, hI.gused_eq],
        by show σ₂.calls = σ.calls; rw [hJ.calls_eq, hI.calls_eq]⟩
    have hw2 : σ₂.work = σ.work + i.cost σ ev0 + j.cost σ ev0 := by
      rw [hJ.work_eq, hI.work_eq, hcj.2]
    have hev : ((HS.ifn i j a b).comp t).eval E σ =
        (Stmt.ifp t (t + 1) (a.comp (t + 2)) (b.comp (t + 2))).eval E σ₂ := rfl
    rw [hev]
    have hfit0 : (i.comp t (t + 2) ev0).Fits E σ ∧ (j.comp (t + 1) (t + 2) ev0).Fits E σ₁ :=
      ⟨Stmt.fits_of_noW E _ (NE.comp_noW _ _ _ _) σ, Stmt.fits_of_noW E _ (NE.comp_noW _ _ _ _) σ₁⟩
    by_cases hcv : i.den σ ev0 ≤ j.den σ ev0
    · have h' : σ₂.ptrs t ≤ σ₂.ptrs (t + 1) := by rw [h2t, h2t1]; exact_mod_cast hcv
      have hE : (Stmt.ifp t (t + 1) (a.comp (t + 2)) (b.comp (t + 2))).eval E σ₂ =
          (a.comp (t + 2)).eval E (bump σ₂ 1) := by
        show (if _ ≤ _ then _ else _) = _
        rw [if_pos h']
      rw [hE]
      obtain ⟨h1, h2, h3⟩ := iha (t + 2) (bump σ₂ 1) ha (by omega) (by omega)
      obtain ⟨h4, h5⟩ := den_congr E a ha t ht _ _ hag
      refine ⟨?_, ?_, ?_⟩
      · simp only [den, if_pos hcv]; exact (h1.mono (by omega)).trans h4
      · rw [h2, h5]; simp only [bump, cost, if_pos hcv]; rw [hw2]; ring
      · refine ⟨hfit0.1, hfit0.2, ?_⟩
        show (if _ ≤ _ then _ else _)
        rw [if_pos h']; exact h3
    · have h' : ¬ σ₂.ptrs t ≤ σ₂.ptrs (t + 1) := by rw [h2t, h2t1]; exact_mod_cast hcv
      have hE : (Stmt.ifp t (t + 1) (a.comp (t + 2)) (b.comp (t + 2))).eval E σ₂ =
          bump ((b.comp (t + 2)).eval E (bump σ₂ 1)) 1 := by
        show (if _ ≤ _ then _ else _) = _
        rw [if_neg h']
      rw [hE]
      obtain ⟨h1, h2, h3⟩ := ihb (t + 2) (bump σ₂ 1) hb (by omega) (by omega)
      obtain ⟨h4, h5⟩ := den_congr E b hb t ht _ _ hag
      refine ⟨?_, ?_, ?_⟩
      · simp only [den, if_neg hcv]; exact ((h1.mono (by omega)).bump_left 1).trans h4
      · rw [bump_work, h2, h5]; simp only [bump, cost, if_neg hcv]; rw [hw2]; ring
      · refine ⟨hfit0.1, hfit0.2, ?_⟩
        show (if _ ≤ _ then _ else _)
        rw [if_neg h']; exact h3
  | loop p n a iha =>
    intro t σ hok hneed ht
    obtain ⟨hp, hn, ha, hpw⟩ := hok
    simp only [need] at hneed
    have hN := NE.comp_spec E n 0 (t + 1) t ev0 ev0 σ hn (by omega) (by omega) (by omega)
      (bv0 _ _ _ _)
    set σ₁ := (n.comp t (t + 1) ev0).eval E σ with hσ₁
    set it : ℕ → State := fun k => loopIt (a.den E) p k σ with hit
    have hpf1 : (a.comp (t + 1)).PFree p := comp_pfree a (t + 1) p (by omega) (by omega) hpw
    have hpf2 : (a.comp (t + 1)).PFree t :=
      comp_pfree a (t + 1) t (by omega) (by omega) (ok_pw a ha t ht)
    obtain ⟨τ, hP, hτp, hτt, hfor⟩ := eval_forN E p t (a.comp (t + 1)) (by omega) hpf1 hpf2 σ₁
      (fun k τ => Agree t τ (it k) ∧
        τ.work = σ₁.work + 1 + ∑ i ∈ Finset.range k, (a.cost E (it i) + 3))
      (by
        refine ⟨⟨fun y hy => ?_, fun y hy => ?_, hN.mem_eq, hN.gused_eq, hN.calls_eq⟩, ?_⟩
        · show σ₁.regs y = σ.regs y; exact hN.regs_eq y (by omega)
        · show Function.update σ₁.ptrs p 0 y = Function.update σ.ptrs p 0 y
          by_cases hyp : y = p
          · subst hyp; simp
          · rw [Function.update_of_ne hyp, Function.update_of_ne hyp]
            exact hN.ptrs_eq y (by omega) (by omega)
        · simp [bump])
      (by
        intro k τ hk hP hτp hτt
        obtain ⟨hA, hW⟩ := hP
        obtain ⟨h1, h2, _⟩ := iha (t + 1) (bump τ 1) ha (by omega) (by omega)
        obtain ⟨h4, h5⟩ := den_congr E a ha t ht _ _ (hA.bump_left 1)
        have hA' := (h1.mono (Nat.le_succ t)).trans h4
        have hit1 : it (k + 1) = loopStep (a.den E) p (it k) := by
          simp only [hit, loopIt]; exact Function.iterate_succ_apply' _ _ _
        rw [hit1]
        refine ⟨⟨fun y hy => hA'.regs y hy, fun y hy => ?_, hA'.mem, hA'.gused, hA'.calls⟩, ?_⟩
        · simp only [loopIter, loopStep]
          by_cases hyp : y = p
          · subst hyp; rw [Function.update_self, Function.update_self, hA'.ptrs y hy]
          · rw [Function.update_of_ne hyp, Function.update_of_ne hyp]; exact hA'.ptrs y hy
        · show ((a.comp (t + 1)).eval E (bump τ 1)).work + 2 = _
          rw [h2, h5, Finset.sum_range_succ, bump_work, hW]; ring)
    have hNv : σ₁.ptrs t = (n.den σ ev0 : ℤ) := hN.dst_eq
    rw [hNv] at hP
    simp only [Int.toNat_natCast] at hP
    have hev : ((HS.loop p n a).comp t).eval E σ =
        exec E (.core (.pset p 0)) ((forN p t (a.comp (t + 1))).eval E σ₁) := rfl
    rw [hev, hfor]
    refine ⟨?_, ?_, ?_⟩
    · have hk := hP.1
      refine ⟨hk.regs, fun y hy => ?_, hk.mem, hk.gused, hk.calls⟩
      simp only [exec, bump_ptrs, den, loopEnd]
      by_cases hyp : y = p
      · subst hyp; simp
      · rw [Function.update_of_ne hyp, Function.update_of_ne hyp]; exact hk.ptrs y hy
    · simp only [exec, bump_work]; rw [hP.2]; simp only [cost]; rw [hN.work_eq]; ring
    · refine ⟨Stmt.fits_of_noW E _ (NE.comp_noW _ _ _ _) σ, ⟨trivial, fun k _ => ?_⟩, trivial⟩
      exact (iha (t + 1) _ ha (by omega) (by omega)).2.2

end HS

namespace HS

/-- The machine program of a statement. -/
def program (s : HS) : Program := prog (s.comp 500)

theorem program_run (E : Env) (s : HS) (hok : s.ok) (hneed : 500 + s.need ≤ 1000) (σ : State)
    (hσ : σ.pc = 0) :
    Agree 500 (final s.program E σ) (s.den E σ) ∧
      HaltsWithin s.program E σ ((σ.work + s.cost E σ : ℕ) + 1) := by
  obtain ⟨h1, h2, h3⟩ := comp_spec E s 500 σ hok hneed le_rfl
  obtain ⟨hf, hh⟩ := prog_final E (s.comp 500) (comp_wf s 500 hok hneed le_rfl) σ hσ h3
  refine ⟨?_, ?_⟩
  · unfold program; rw [hf]; exact ⟨h1.regs, h1.ptrs, h1.mem, h1.gused, h1.calls⟩
  · unfold program; rw [h2] at hh; exact_mod_cast hh

theorem program_admissible (s : HS) : Admissible s.program :=
  prog_admissible _ (comp_adm s 500)

theorem program_oracleFree (s : HS) (h : s.NoOrc) : OracleFree s.program :=
  prog_oracleFree _ (comp_ofree s 500 h)

end HS

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Den` -/

section

/-!
# Reasoning about denotations: array fills

Most loops of the programs fill a block of a scratch region (or of the description cells)
with the values of an expression that does not read that region. Their denotation is a plain
memory update, computed here once and for all.
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt

/-! ### Expressions that ignore a pointer register or a region -/

namespace NE

/-- The expression does not read pointer register `p`. -/
def NoVar (p : ℕ) : NE → Prop
  | lit _ => True
  | var q => q ≠ p
  | bv _ => True
  | add a b => a.NoVar p ∧ b.NoVar p
  | mul a b => a.NoVar p ∧ b.NoVar p

theorem den_noVar {p : ℕ} {σ τ : State} (h : ∀ q, q ≠ p → σ.ptrs q = τ.ptrs q) (ev : ℕ → ℕ) :
    ∀ e : NE, e.NoVar p → e.den σ ev = e.den τ ev := by
  intro e
  induction e with
  | lit c => intro _; rfl
  | var q => intro hq; simp only [NoVar] at hq; simp [den, h q hq]
  | bv i => intro _; rfl
  | add a b iha ihb => intro hh; simp [den, iha hh.1, ihb hh.2]
  | mul a b iha ihb => intro hh; simp [den, iha hh.1, ihb hh.2]

theorem den_ptrs {σ τ : State} (h : σ.ptrs = τ.ptrs) (ev : ℕ → ℕ) (e : NE) :
    e.den σ ev = e.den τ ev := by
  induction e with
  | lit c => rfl
  | var q => simp [den, h]
  | bv i => rfl
  | add a b iha ihb => simp [den, iha, ihb]
  | mul a b iha ihb => simp [den, iha, ihb]

end NE

namespace RE

/-- The expression reads neither region `j` nor the cells `−1, −2, …`. -/
def NoRd (j : ℕ) : RE → Prop
  | lit _ => True
  | var _ => True
  | arr j' _ => j' ≠ j
  | cel _ => True
  | pt _ => False
  | nat _ => True
  | add a b => a.NoRd j ∧ b.NoRd j
  | sub a b => a.NoRd j ∧ b.NoRd j
  | mul a b => a.NoRd j ∧ b.NoRd j
  | div a b => a.NoRd j ∧ b.NoRd j
  | sqrt a => a.NoRd j
  | exp a => a.NoRd j
  | log a => a.NoRd j
  | ifle c a b => c.NoRd j ∧ a.NoRd j ∧ b.NoRd j
  | ifn _ _ a b => a.NoRd j ∧ b.NoRd j
  | sum _ b => b.NoRd j

/-- Memory `m` and `m'` agree outside region `j` of base `B`. -/
def OffReg (B : ℤ) (j : ℕ) (m m' : ℤ → ℝ) : Prop := ∀ z, (∀ i, z ≠ cell B j i) → m z = m' z

theorem den_offReg (j : ℕ) (hj : j < RR) {σ τ : State} (hr : ∀ x < 500, σ.regs x = τ.regs x)
    (hp : ∀ q < 500, σ.ptrs q = τ.ptrs q) (hB : σ.ptrs PB < 0)
    (hm : OffReg (σ.ptrs PB) j σ.mem τ.mem) :
    ∀ (e : RE) (n : ℕ) (ev : ℕ → ℕ), e.ok n → e.NoRd j →
      e.den σ ev = e.den τ ev ∧ e.cost σ ev = e.cost τ ev := by
  have hPB : σ.ptrs PB = τ.ptrs PB := hp PB (by unfold PB; omega)
  intro e
  induction e with
  | lit q => intro _ _ _ _; exact ⟨rfl, rfl⟩
  | var x => intro n ev h _; simp only [ok] at h; simp [den, cost, hr x h]
  | arr j' i =>
    intro n ev h hn
    simp only [ok] at h; simp only [NoRd] at hn
    obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h.2
    have hz : σ.mem (cell (σ.ptrs PB) j' (i.den σ ev)) = τ.mem (cell (σ.ptrs PB) j' (i.den σ ev)) :=
      hm _ fun i' => cell_ne_of_ne h.1 hj hn
    refine ⟨?_, ?_⟩
    · simp only [den]; rw [← hPB, ← h1, hz]
    · simp [cost, h1, h2]
  | cel i =>
    intro n ev h _
    simp only [ok] at h
    obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h
    have hz : σ.mem (i.den σ ev : ℤ) = τ.mem (i.den σ ev : ℤ) := by
      apply hm; intro i' heq
      have := cell_le (σ.ptrs PB) j i'
      omega
    refine ⟨?_, ?_⟩
    · simp only [den]; rw [← h1, hz]
    · simp [cost, h2]
  | pt i => intro _ _ _ hn; exact hn.elim
  | nat i =>
    intro n ev h _
    obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h
    simp [den, cost, h1, h2]
  | add a b iha ihb =>
    intro n ev h hn; obtain ⟨h1, h2⟩ := iha n ev h.1 hn.1; obtain ⟨h3, h4⟩ := ihb n ev h.2 hn.2
    simp [den, cost, h1, h2, h3, h4]
  | sub a b iha ihb =>
    intro n ev h hn; obtain ⟨h1, h2⟩ := iha n ev h.1 hn.1; obtain ⟨h3, h4⟩ := ihb n ev h.2 hn.2
    simp [den, cost, h1, h2, h3, h4]
  | mul a b iha ihb =>
    intro n ev h hn; obtain ⟨h1, h2⟩ := iha n ev h.1 hn.1; obtain ⟨h3, h4⟩ := ihb n ev h.2 hn.2
    simp [den, cost, h1, h2, h3, h4]
  | div a b iha ihb =>
    intro n ev h hn; obtain ⟨h1, h2⟩ := iha n ev h.1 hn.1; obtain ⟨h3, h4⟩ := ihb n ev h.2 hn.2
    simp [den, cost, h1, h2, h3, h4]
  | sqrt a iha => intro n ev h hn; obtain ⟨h1, h2⟩ := iha n ev h hn; simp [den, cost, h1, h2]
  | exp a iha => intro n ev h hn; obtain ⟨h1, h2⟩ := iha n ev h hn; simp [den, cost, h1, h2]
  | log a iha => intro n ev h hn; obtain ⟨h1, h2⟩ := iha n ev h hn; simp [den, cost, h1, h2]
  | ifle c a b ihc iha ihb =>
    intro n ev h hn
    obtain ⟨h1, h2⟩ := ihc n ev h.1 hn.1; obtain ⟨h3, h4⟩ := iha n ev h.2.1 hn.2.1
    obtain ⟨h5, h6⟩ := ihb n ev h.2.2 hn.2.2
    simp [den, cost, h1, h2, h3, h4, h5, h6]
  | ifn i j' a b iha ihb =>
    intro n ev h hn
    obtain ⟨h1, h2⟩ := NE.den_congr hp n ev i h.1
    obtain ⟨h3, h4⟩ := NE.den_congr hp n ev j' h.2.1
    obtain ⟨h5, h6⟩ := iha n ev h.2.2.1 hn.1; obtain ⟨h7, h8⟩ := ihb n ev h.2.2.2 hn.2
    simp [den, cost, h1, h2, h3, h4, h5, h6, h7, h8]
  | sum m b ihb =>
    intro n ev h hn
    obtain ⟨h1, h2⟩ := NE.den_congr hp n ev m h.1
    refine ⟨?_, ?_⟩
    · simp only [den]; rw [h1]
      exact Finset.sum_congr rfl fun v _ => (ihb (n + 1) (cons v ev) h.2 hn).1
    · simp only [cost]; rw [h1, h2]
      have : ∑ v ∈ Finset.range (NE.den τ ev m), (cost σ b (cons v ev) + 4) =
          ∑ v ∈ Finset.range (NE.den τ ev m), (cost τ b (cons v ev) + 4) :=
        Finset.sum_congr rfl fun v _ => by rw [(ihb (n + 1) (cons v ev) h.2 hn).2]
      rw [this]

end RE

/-! ### Iterated memory updates -/

/-- Memory `m` with cells `f 0, …, f (N − 1)` set to `v 0, …, v (N − 1)`. -/
def fillR (m : ℤ → ℝ) (f : ℕ → ℤ) (v : ℕ → ℝ) : ℕ → ℤ → ℝ
  | 0 => m
  | N + 1 => Function.update (fillR m f v N) (f N) (v N)

theorem fillR_other (m : ℤ → ℝ) (f : ℕ → ℤ) (v : ℕ → ℝ) (z : ℤ) :
    ∀ N, (∀ c < N, z ≠ f c) → fillR m f v N z = m z := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ N ih =>
    intro h
    simp only [fillR]
    rw [Function.update_of_ne (h N (by omega)), ih fun c hc => h c (by omega)]

theorem fillR_get (m : ℤ → ℝ) (f : ℕ → ℤ) (v : ℕ → ℝ) (N : ℕ)
    (hf : ∀ c < N, ∀ c' < N, f c = f c' → c = c') : ∀ c < N, fillR m f v N (f c) = v c := by
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
    intro c hc
    simp only [fillR]
    by_cases hcN : c = N
    · subst hcN; simp
    · rw [Function.update_of_ne (fun h => hcN (hf c hc N (by omega) h))]
      exact ih (fun a ha b hb => hf a (by omega) b (by omega)) c (by omega)

/-- Two-dimensional fills: rows `0, …, N₁ − 1`, each of `N₂` cells. -/
def fillR2 (m : ℤ → ℝ) (f : ℕ → ℕ → ℤ) (v : ℕ → ℕ → ℝ) (N₂ : ℕ) : ℕ → ℤ → ℝ
  | 0 => m
  | a + 1 => fillR (fillR2 m f v N₂ a) (f a) (v a) N₂

theorem fillR2_other (m : ℤ → ℝ) (f : ℕ → ℕ → ℤ) (v : ℕ → ℕ → ℝ) (N₂ : ℕ) (z : ℤ) :
    ∀ N₁, (∀ a < N₁, ∀ c < N₂, z ≠ f a c) → fillR2 m f v N₂ N₁ z = m z := by
  intro N₁
  induction N₁ with
  | zero => intro _; rfl
  | succ N ih =>
    intro h
    simp only [fillR2]
    rw [fillR_other _ _ _ _ _ (h N (by omega)), ih fun a ha c hc => h a (by omega) c hc]

theorem fillR2_get (m : ℤ → ℝ) (f : ℕ → ℕ → ℤ) (v : ℕ → ℕ → ℝ) (N₂ : ℕ) (N₁ : ℕ)
    (hf : ∀ a < N₁, ∀ c < N₂, ∀ a' < N₁, ∀ c' < N₂, f a c = f a' c' → a = a' ∧ c = c') :
    ∀ a < N₁, ∀ c < N₂, fillR2 m f v N₂ N₁ (f a c) = v a c := by
  induction N₁ with
  | zero => intro a ha; omega
  | succ N ih =>
    intro a ha c hc
    simp only [fillR2]
    by_cases haN : a = N
    · subst haN
      exact fillR_get _ _ _ _ (fun c hc c' hc' h => (hf a (by omega) c hc a (by omega) c' hc' h).2)
        c hc
    · rw [fillR_other _ _ _ _ _ fun c' hc' h => haN (hf a ha c hc N (by omega) c' hc' h).1]
      exact ih (fun a ha c hc a' ha' c' hc' h => hf a (by omega) c hc a' (by omega) c' hc' h)
        a (by omega) c hc

theorem fillR_offReg (m : ℤ → ℝ) (B : ℤ) (j : ℕ) (g : ℕ → ℕ) (v : ℕ → ℝ) (N : ℕ) :
    RE.OffReg B j m (fillR m (fun c => cell B j (g c)) v N) := fun z hz =>
  (fillR_other m _ v z N fun c _ => hz (g c)).symm

theorem fillR2_offReg (m : ℤ → ℝ) (B : ℤ) (j : ℕ) (g : ℕ → ℕ → ℕ) (v : ℕ → ℕ → ℝ) (N₂ N₁ : ℕ) :
    RE.OffReg B j m (fillR2 m (fun a c => cell B j (g a c)) v N₂ N₁) := fun z hz =>
  (fillR2_other m _ v N₂ z N₁ fun a _ c _ => hz (g a c)).symm

theorem OffReg.trans {B : ℤ} {j : ℕ} {m₁ m₂ m₃ : ℤ → ℝ} (h₁ : RE.OffReg B j m₁ m₂)
    (h₂ : RE.OffReg B j m₂ m₃) : RE.OffReg B j m₁ m₃ := fun z hz => (h₁ z hz).trans (h₂ z hz)

theorem OffReg.symm {B : ℤ} {j : ℕ} {m₁ m₂ : ℤ → ℝ} (h : RE.OffReg B j m₁ m₂) :
    RE.OffReg B j m₂ m₁ := fun z hz => (h z hz).symm

/-! ### Fill loops -/

namespace HS

theorem loopIt_zero (f : State → State) (p : ℕ) (σ : State) :
    loopIt f p 0 σ = { σ with ptrs := Function.update σ.ptrs p 0 } := rfl

theorem loopIt_succ (f : State → State) (p c : ℕ) (σ : State) :
    loopIt f p (c + 1) σ = loopStep f p (loopIt f p c σ) := by
  simp only [loopIt]; exact Function.iterate_succ_apply' _ _ _

/-- A one-dimensional fill of region `j`: entries `O + c`, `c < N`. -/
theorem den_fill1 (E : Env) (p j : ℕ) (n off : NE) (e : RE) (σ : State)
    (hpB : p ≠ PB) (hσp : σ.ptrs p = 0) (hoff : off.NoVar p) (hj : j < RR)
    (hind : ∀ c < n.den σ ev0, ∀ m' : ℤ → ℝ, RE.OffReg (σ.ptrs PB) j σ.mem m' →
      e.den { σ with ptrs := Function.update σ.ptrs p c, mem := m' } ev0 =
        e.den { σ with ptrs := Function.update σ.ptrs p c } ev0) :
    (HS.loop p n (HS.aset j (NE.add off (NE.var p)) e)).den E σ =
      { σ with
        mem := fillR σ.mem (fun c => cell (σ.ptrs PB) j (off.den σ ev0 + c))
          (fun c => e.den { σ with ptrs := Function.update σ.ptrs p c } ev0) (n.den σ ev0) } := by
  set B := σ.ptrs PB with hB
  set O := off.den σ ev0 with hO
  set N := n.den σ ev0 with hN
  set v : ℕ → ℝ := fun c => e.den { σ with ptrs := Function.update σ.ptrs p c } ev0 with hv
  set f : ℕ → ℤ := fun c => cell B j (O + c) with hf
  have key : ∀ c ≤ N, loopIt ((HS.aset j (NE.add off (NE.var p)) e).den E) p c σ =
      { σ with ptrs := Function.update σ.ptrs p c, mem := fillR σ.mem f v c } := by
    intro c
    induction c with
    | zero => intro _; rw [loopIt_zero]; rfl
    | succ c ih =>
      intro hc
      rw [loopIt_succ, ih (by omega)]
      set τc : State := { σ with ptrs := Function.update σ.ptrs p c, mem := fillR σ.mem f v c }
        with hτc
      have hPB : τc.ptrs PB = B := by
        simp only [hτc]; rw [Function.update_of_ne hpB.symm]
      have hoffc : off.den τc ev0 = O :=
        NE.den_noVar (fun q hq => by simp [hτc, Function.update_of_ne hq]) ev0 off hoff
      have hpc : (τc.ptrs p).toNat = c := by simp [hτc]
      have hval : e.den τc ev0 = v c :=
        hind c (by omega) _ (fillR_offReg σ.mem B j (fun c => O + c) v c)
      have hden : (HS.aset j (NE.add off (NE.var p)) e).den E τc =
          { τc with mem := Function.update τc.mem (f c) (v c) } := by
        have h1 : cell (τc.ptrs PB) j ((NE.add off (NE.var p)).den τc ev0) = f c := by
          simp only [NE.den, hPB, hoffc, hpc, hf]
        show { τc with mem := Function.update τc.mem (cell (τc.ptrs PB) j ((NE.add off (NE.var p)).den τc ev0)) (e.den τc ev0) } = _
        rw [h1, hval]
      simp only [loopStep]
      rw [hden]
      apply State.ext' <;> simp [hτc, fillR]
  rw [show (HS.loop p n (HS.aset j (NE.add off (NE.var p)) e)).den E σ =
    loopEnd ((HS.aset j (NE.add off (NE.var p)) e).den E) p N σ from rfl]
  simp only [loopEnd]
  rw [key N le_rfl]
  apply State.ext' <;> simp [hσp]

end HS

theorem fillR_congr (m : ℤ → ℝ) {f f' : ℕ → ℤ} {v v' : ℕ → ℝ} (N : ℕ)
    (hf : ∀ c < N, f c = f' c) (hv : ∀ c < N, v c = v' c) : fillR m f v N = fillR m f' v' N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [fillR]
    rw [ih (fun c hc => hf c (by omega)) (fun c hc => hv c (by omega)), hf N (by omega),
      hv N (by omega)]

namespace HS

/-- A two-dimensional fill of region `j`: entries `O + a S + c`, `a < N₁`, `c < N₂`. -/
theorem den_fill2 (E : Env) (p₁ p₂ j : ℕ) (n₁ n₂ off str : NE) (e : RE) (σ : State)
    (h12 : p₁ ≠ p₂) (hp1B : p₁ ≠ PB) (hp2B : p₂ ≠ PB) (hσ1 : σ.ptrs p₁ = 0) (hσ2 : σ.ptrs p₂ = 0)
    (hoff1 : off.NoVar p₁) (hoff2 : off.NoVar p₂) (hstr1 : str.NoVar p₁) (hstr2 : str.NoVar p₂)
    (hn2 : n₂.NoVar p₁) (hj : j < RR)
    (hind : ∀ a < n₁.den σ ev0, ∀ c < n₂.den σ ev0, ∀ m' : ℤ → ℝ,
      RE.OffReg (σ.ptrs PB) j σ.mem m' →
      e.den { σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c, mem := m' } ev0 =
        e.den { σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c } ev0) :
    (HS.loop p₁ n₁ (HS.loop p₂ n₂
      (HS.aset j (NE.add (NE.add off (NE.mul (NE.var p₁) str)) (NE.var p₂)) e))).den E σ =
      { σ with
        mem := fillR2 σ.mem
          (fun a c => cell (σ.ptrs PB) j (off.den σ ev0 + a * str.den σ ev0 + c))
          (fun a c => e.den
            { σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c } ev0)
          (n₂.den σ ev0) (n₁.den σ ev0) } := by
  set B := σ.ptrs PB with hB
  set O := off.den σ ev0 with hO
  set S := str.den σ ev0 with hS
  set N₁ := n₁.den σ ev0 with hN₁
  set N₂ := n₂.den σ ev0 with hN₂
  set v : ℕ → ℕ → ℝ := fun a c => e.den
    { σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c } ev0 with hv
  set f : ℕ → ℕ → ℤ := fun a c => cell B j (O + a * S + c) with hf
  set inner := HS.loop p₂ n₂ (HS.aset j (NE.add (NE.add off (NE.mul (NE.var p₁) str))
    (NE.var p₂)) e) with hinner
  have key : ∀ a ≤ N₁, loopIt (inner.den E) p₁ a σ =
      { σ with ptrs := Function.update σ.ptrs p₁ a, mem := fillR2 σ.mem f v N₂ a } := by
    intro a
    induction a with
    | zero => intro _; rw [loopIt_zero]; rfl
    | succ a ih =>
      intro ha
      rw [loopIt_succ, ih (by omega)]
      set τa : State := { σ with ptrs := Function.update σ.ptrs p₁ a, mem := fillR2 σ.mem f v N₂ a } with hτa
      have hPB : τa.ptrs PB = B := by simp only [hτa]; rw [Function.update_of_ne hp1B.symm]
      have hτ2 : τa.ptrs p₂ = 0 := by simp only [hτa]; rw [Function.update_of_ne h12.symm, hσ2]
      have hptr : ∀ q, q ≠ p₁ → τa.ptrs q = σ.ptrs q := fun q hq => by
        simp only [hτa]; rw [Function.update_of_ne hq]
      have hn2a : n₂.den τa ev0 = N₂ := NE.den_noVar hptr ev0 n₂ hn2
      have hoffa : (NE.add off (NE.mul (NE.var p₁) str)).den τa ev0 = O + a * S := by
        simp only [NE.den]
        rw [NE.den_noVar hptr ev0 off hoff1, NE.den_noVar hptr ev0 str hstr1]
        simp [hτa]
        rfl
      have hmem : RE.OffReg B j σ.mem τa.mem := fillR2_offReg σ.mem B j _ v N₂ a
      have hupd : ∀ (c : ℕ) (m' : ℤ → ℝ), { τa with ptrs := Function.update τa.ptrs p₂ c, mem := m' } =
          { σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c, mem := m' } := by
        intro c m'; rfl
      have hin := den_fill1 E p₂ j n₂ (NE.add off (NE.mul (NE.var p₁) str)) e τa hp2B hτ2
        ⟨hoff2, h12, hstr2⟩ hj (by
          intro c hc m' hm'
          rw [hn2a] at hc
          rw [hPB] at hm'
          have e1 := hind a (by omega) c hc m' (OffReg.trans hmem hm')
          have e2 := hind a (by omega) c hc τa.mem hmem
          rw [hupd, e1]
          show _ = e.den { τa with ptrs := Function.update τa.ptrs p₂ c, mem := τa.mem } ev0
          rw [hupd, e2])
      have hvals : ∀ c < N₂, e.den { τa with ptrs := Function.update τa.ptrs p₂ c } ev0 = v a c := by
        intro c hc
        show e.den { τa with ptrs := Function.update τa.ptrs p₂ c, mem := τa.mem } ev0 = _
        rw [hupd]; exact hind a (by omega) c hc τa.mem hmem
      simp only [loopStep]
      rw [show inner.den E τa = _ from hin, hn2a, hPB, hoffa,
        fillR_congr _ N₂ (fun c _ => rfl) hvals]
      apply State.ext' <;> simp [hτa, fillR2, hf]
  rw [show (HS.loop p₁ n₁ inner).den E σ = loopEnd (inner.den E) p₁ N₁ σ from rfl]
  simp only [loopEnd]
  rw [key N₁ le_rfl]
  apply State.ext' <;> simp [hσ1]

/-- A one-dimensional fill of the description cells `O + c`, `c < N`. -/
theorem den_cfill1 (E : Env) (p : ℕ) (n off : NE) (e : RE) (σ : State)
    (hσp : σ.ptrs p = 0) (hoff : off.NoVar p)
    (hind : ∀ c < n.den σ ev0, ∀ m' : ℤ → ℝ, (∀ z : ℤ, z < off.den σ ev0 → m' z = σ.mem z) →
      e.den { σ with ptrs := Function.update σ.ptrs p c, mem := m' } ev0 =
        e.den { σ with ptrs := Function.update σ.ptrs p c } ev0) :
    (HS.loop p n (HS.cset (NE.add off (NE.var p)) e)).den E σ =
      { σ with
        mem := fillR σ.mem (fun c => ((off.den σ ev0 + c : ℕ) : ℤ))
          (fun c => e.den { σ with ptrs := Function.update σ.ptrs p c } ev0) (n.den σ ev0) } := by
  set O := off.den σ ev0 with hO
  set N := n.den σ ev0 with hN
  set v : ℕ → ℝ := fun c => e.den { σ with ptrs := Function.update σ.ptrs p c } ev0 with hv
  set f : ℕ → ℤ := fun c => ((O + c : ℕ) : ℤ) with hf
  have key : ∀ c ≤ N, loopIt ((HS.cset (NE.add off (NE.var p)) e).den E) p c σ =
      { σ with ptrs := Function.update σ.ptrs p c, mem := fillR σ.mem f v c } := by
    intro c
    induction c with
    | zero => intro _; rw [loopIt_zero]; rfl
    | succ c ih =>
      intro hc
      rw [loopIt_succ, ih (by omega)]
      set τc : State := { σ with ptrs := Function.update σ.ptrs p c, mem := fillR σ.mem f v c }
        with hτc
      have hoffc : off.den τc ev0 = O :=
        NE.den_noVar (fun q hq => by simp [hτc, Function.update_of_ne hq]) ev0 off hoff
      have hpc : (τc.ptrs p).toNat = c := by simp [hτc]
      have hval : e.den τc ev0 = v c := by
        refine hind c (by omega) _ fun z hz => fillR_other _ _ _ _ _ fun c' _ => ?_
        simp only [hf]; omega
      have hden : (HS.cset (NE.add off (NE.var p)) e).den E τc =
          { τc with mem := Function.update τc.mem (f c) (v c) } := by
        have h1 : (((NE.add off (NE.var p)).den τc ev0 : ℕ) : ℤ) = f c := by
          simp only [NE.den, hoffc, hpc, hf]
        show { τc with mem := Function.update τc.mem (((NE.add off (NE.var p)).den τc ev0 : ℕ) : ℤ) (e.den τc ev0) } = _
        rw [h1, hval]
      simp only [loopStep]
      rw [hden]
      apply State.ext' <;> simp [hτc, fillR]
  rw [show (HS.loop p n (HS.cset (NE.add off (NE.var p)) e)).den E σ =
    loopEnd ((HS.cset (NE.add off (NE.var p)) e).den E) p N σ from rfl]
  simp only [loopEnd]
  rw [key N le_rfl]
  apply State.ext' <;> simp [hσp]

/-- Gaussian draws into region `j`: entry `O + c` receives tape entry `gused + c`. -/
theorem den_gfill (E : Env) (p j x : ℕ) (n off : NE) (σ : State)
    (hpB : p ≠ PB) (hσp : σ.ptrs p = 0) (hoff : off.NoVar p) :
    ∃ r : ℕ → ℝ, (∀ y, y ≠ x → r y = σ.regs y) ∧
    (HS.loop p n (HS.seq (HS.gauss x) (HS.aset j (NE.add off (NE.var p)) (RE.var x)))).den E σ =
      { σ with
        regs := r
        mem := fillR σ.mem (fun c => cell (σ.ptrs PB) j (off.den σ ev0 + c))
          (fun c => E.gtape (σ.gused + c)) (n.den σ ev0)
        gused := σ.gused + n.den σ ev0 } := by
  set B := σ.ptrs PB with hB
  set O := off.den σ ev0 with hO
  set N := n.den σ ev0 with hN
  set f : ℕ → ℤ := fun c => cell B j (O + c) with hf
  set body := HS.seq (HS.gauss x) (HS.aset j (NE.add off (NE.var p)) (RE.var x)) with hbody
  have key : ∀ c ≤ N, ∃ r : ℕ → ℝ, (∀ y, y ≠ x → r y = σ.regs y) ∧
      loopIt (body.den E) p c σ =
      { σ with regs := r, ptrs := Function.update σ.ptrs p c, mem := fillR σ.mem f (fun c => E.gtape (σ.gused + c)) c, gused := σ.gused + c } := by
    intro c
    induction c with
    | zero => intro _; exact ⟨σ.regs, fun _ _ => rfl, by rw [loopIt_zero]; rfl⟩
    | succ c ih =>
      intro hc
      obtain ⟨r, hr, hit⟩ := ih (by omega)
      refine ⟨Function.update r x (E.gtape (σ.gused + c)), fun y hy => ?_, ?_⟩
      · rw [Function.update_of_ne hy]; exact hr y hy
      rw [loopIt_succ, hit]
      have hoffc : ∀ (τ : State), (∀ q, q ≠ p → τ.ptrs q = σ.ptrs q) → off.den τ ev0 = O :=
        fun τ hτ => NE.den_noVar hτ ev0 off hoff
      simp only [loopStep, hbody, den, NE.den, RE.den]
      rw [hoffc _ (fun q hq => by simp [Function.update_of_ne hq])]
      have hPBc : Function.update σ.ptrs p (c : ℤ) PB = B := by
        rw [Function.update_of_ne hpB.symm]
      apply State.ext'
      · rfl
      · rfl
      · simp
      · simp only [hPBc, Function.update_self, Int.toNat_natCast, fillR, hf]
      · show σ.gused + c + 1 = σ.gused + (c + 1); omega
      · rfl
      · rfl
  obtain ⟨r, hr, hit⟩ := key N le_rfl
  refine ⟨r, hr, ?_⟩
  rw [show (HS.loop p n body).den E σ = loopEnd (body.den E) p N σ from rfl]
  simp only [loopEnd]
  rw [hit]
  apply State.ext' <;> simp [hσp]

end HS

/-! ### Frames: what a statement leaves unchanged -/

namespace HS

/-- Real register `x` is never written. -/
def RW (x : ℕ) : HS → Prop
  | .rset y _ => y ≠ x
  | .gauss y => y ≠ x
  | .seq a b => a.RW x ∧ b.RW x
  | .ifle _ a b => a.RW x ∧ b.RW x
  | .ifn _ _ a b => a.RW x ∧ b.RW x
  | .loop _ _ a => a.RW x
  | _ => True

/-- Region `j` is never written, and there is no oracle call. -/
def MW (j : ℕ) : HS → Prop
  | .aset j' _ _ => j' ≠ j
  | .orc _ _ => False
  | .seq a b => a.MW j ∧ b.MW j
  | .ifle _ a b => a.MW j ∧ b.MW j
  | .ifn _ _ a b => a.MW j ∧ b.MW j
  | .loop _ _ a => a.MW j
  | _ => True

/-- No description cell is written, and there is no oracle call. -/
def CW : HS → Prop
  | .cset _ _ => False
  | .orc _ _ => False
  | .seq a b => a.CW ∧ b.CW
  | .ifle _ a b => a.CW ∧ b.CW
  | .ifn _ _ a b => a.CW ∧ b.CW
  | .loop _ _ a => a.CW
  | _ => True

/-- No Gaussian draw. -/
def NoG : HS → Prop
  | .gauss _ => False
  | .seq a b => a.NoG ∧ b.NoG
  | .ifle _ a b => a.NoG ∧ b.NoG
  | .ifn _ _ a b => a.NoG ∧ b.NoG
  | .loop _ _ a => a.NoG
  | _ => True

/-- Pointer register `q` is written at most as a loop counter (which is reset to `0`). -/
def PZ (q : ℕ) : HS → Prop
  | .pset p _ => p ≠ q
  | .negp p _ => p ≠ q
  | .ceil p _ => p ≠ q
  | .seq a b => a.PZ q ∧ b.PZ q
  | .ifle _ a b => a.PZ q ∧ b.PZ q
  | .ifn _ _ a b => a.PZ q ∧ b.PZ q
  | .loop _ _ a => a.PZ q
  | _ => True

theorem loopIt_induct (f : State → State) (p : ℕ) (σ : State) (P : State → Prop)
    (h0 : P { σ with ptrs := Function.update σ.ptrs p 0 }) (hs : ∀ τ, P τ → P (loopStep f p τ)) :
    ∀ c, P (loopIt f p c σ) := by
  intro c
  induction c with
  | zero => exact h0
  | succ c ih => rw [loopIt_succ]; exact hs _ ih

theorem den_regs (E : Env) (x : ℕ) : ∀ (s : HS), s.RW x → ∀ σ, (s.den E σ).regs x = σ.regs x := by
  intro s
  induction s with
  | rset y e => intro h σ; simp only [RW] at h; simp [den, Function.update_of_ne (Ne.symm h)]
  | gauss y => intro h σ; simp only [RW] at h; simp [den, Function.update_of_ne (Ne.symm h)]
  | seq a b iha ihb => intro h σ; simp only [den]; rw [ihb h.2, iha h.1]
  | ifle c a b iha ihb =>
    intro h σ; simp only [den]; split_ifs
    · exact iha h.1 σ
    · exact ihb h.2 σ
  | ifn i j a b iha ihb =>
    intro h σ; simp only [den]; split_ifs
    · exact iha h.1 σ
    · exact ihb h.2 σ
  | loop p n a iha =>
    intro h σ
    have := loopIt_induct (a.den E) p σ (fun τ => τ.regs x = σ.regs x) rfl
      (fun τ hτ => by simp only [loopStep]; rw [iha h τ, hτ]) (n.den σ ev0)
    exact this
  | skip => intro _ _; rfl
  | pset _ _ => intro _ _; rfl
  | aset _ _ _ => intro _ _; rfl
  | cset _ _ => intro _ _; rfl
  | negp _ _ => intro _ _; rfl
  | ceil _ _ => intro _ _; rfl
  | orc _ _ => intro _ _; rfl

theorem den_gused (E : Env) : ∀ (s : HS), s.NoG → ∀ σ, (s.den E σ).gused = σ.gused := by
  intro s
  induction s with
  | gauss y => intro h; exact h.elim
  | seq a b iha ihb => intro h σ; simp only [den]; rw [ihb h.2, iha h.1]
  | ifle c a b iha ihb =>
    intro h σ; simp only [den]; split_ifs
    · exact iha h.1 σ
    · exact ihb h.2 σ
  | ifn i j a b iha ihb =>
    intro h σ; simp only [den]; split_ifs
    · exact iha h.1 σ
    · exact ihb h.2 σ
  | loop p n a iha =>
    intro h σ
    exact loopIt_induct (a.den E) p σ (fun τ => τ.gused = σ.gused) rfl
      (fun τ hτ => by simp only [loopStep]; rw [iha h τ, hτ]) (n.den σ ev0)
  | skip => intro _ _; rfl
  | rset _ _ => intro _ _; rfl
  | pset _ _ => intro _ _; rfl
  | aset _ _ _ => intro _ _; rfl
  | cset _ _ => intro _ _; rfl
  | negp _ _ => intro _ _; rfl
  | ceil _ _ => intro _ _; rfl
  | orc _ _ => intro _ _; rfl

theorem den_calls (E : Env) : ∀ (s : HS), s.NoOrc → ∀ σ, (s.den E σ).calls = σ.calls := by
  intro s
  induction s with
  | orc _ _ => intro h; exact h.elim
  | seq a b iha ihb => intro h σ; simp only [den]; rw [ihb h.2, iha h.1]
  | ifle c a b iha ihb =>
    intro h σ; simp only [den]; split_ifs
    · exact iha h.1 σ
    · exact ihb h.2 σ
  | ifn i j a b iha ihb =>
    intro h σ; simp only [den]; split_ifs
    · exact iha h.1 σ
    · exact ihb h.2 σ
  | loop p n a iha =>
    intro h σ
    exact loopIt_induct (a.den E) p σ (fun τ => τ.calls = σ.calls) rfl
      (fun τ hτ => by simp only [loopStep]; rw [iha h τ, hτ]) (n.den σ ev0)
  | skip => intro _ _; rfl
  | rset _ _ => intro _ _; rfl
  | pset _ _ => intro _ _; rfl
  | aset _ _ _ => intro _ _; rfl
  | cset _ _ => intro _ _; rfl
  | negp _ _ => intro _ _; rfl
  | ceil _ _ => intro _ _; rfl
  | gauss _ => intro _ _; rfl

/-- A counter that is `0` stays `0`. -/
theorem den_ptrs_zero (E : Env) (q : ℕ) : ∀ (s : HS), s.ok → s.PZ q → ∀ σ, σ.ptrs q = 0 →
    (s.den E σ).ptrs q = 0 := by
  intro s
  induction s with
  | pset p e => intro _ h σ hq; simp only [PZ] at h; simp [den, Function.update_of_ne (Ne.symm h), hq]
  | negp p r => intro _ h σ hq; simp only [PZ] at h; simp [den, Function.update_of_ne (Ne.symm h), hq]
  | ceil p e => intro _ h σ hq; simp only [PZ] at h; simp [den, Function.update_of_ne (Ne.symm h), hq]
  | seq a b iha ihb => intro hok h σ hq; exact ihb hok.2 h.2 _ (iha hok.1 h.1 σ hq)
  | ifle c a b iha ihb =>
    intro hok h σ hq; simp only [den]; split_ifs
    · exact iha hok.2.1 h.1 σ hq
    · exact ihb hok.2.2 h.2 σ hq
  | ifn i j a b iha ihb =>
    intro hok h σ hq; simp only [den]; split_ifs
    · exact iha hok.2.2.1 h.1 σ hq
    · exact ihb hok.2.2.2 h.2 σ hq
  | loop p n a iha =>
    intro hok h σ hq
    simp only [den, loopEnd]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [Function.update_of_ne (Ne.symm hpq)]
      exact loopIt_induct (a.den E) p σ (fun τ => τ.ptrs q = 0)
        (by simp [Function.update_of_ne (Ne.symm hpq), hq])
        (fun τ hτ => by
          simp only [loopStep]
          rw [Function.update_of_ne (Ne.symm hpq)]; exact iha hok.2.2.1 h τ hτ) (n.den σ ev0)
  | skip => intro _ _ _ hq; exact hq
  | rset _ _ => intro _ _ _ hq; exact hq
  | aset _ _ _ => intro _ _ _ hq; exact hq
  | cset _ _ => intro _ _ _ hq; exact hq
  | gauss _ => intro _ _ _ hq; exact hq
  | orc _ _ => intro _ _ _ hq; exact hq

/-- Region `j` is unchanged (the base register is never written and is negative). -/
theorem den_region (E : Env) (j : ℕ) (hj : j < RR) : ∀ (s : HS), s.ok → s.MW j → s.PW PB →
    ∀ σ, σ.ptrs PB < 0 → ∀ i, (s.den E σ).mem (cell (σ.ptrs PB) j i) = σ.mem (cell (σ.ptrs PB) j i) := by
  intro s
  induction s with
  | aset j' i' e =>
    intro hok h _ σ hB i
    simp only [MW] at h; simp only [ok] at hok
    simp only [den]
    rw [Function.update_of_ne (cell_ne_of_ne hj hok.1 (Ne.symm h))]
  | cset i' e =>
    intro _ _ _ σ hB i
    simp only [den]
    rw [Function.update_of_ne]
    have := cell_le (σ.ptrs PB) j i
    omega
  | orc _ _ => intro _ h; exact h.elim
  | seq a b iha ihb =>
    intro hok h hpw σ hB i
    simp only [den]
    have hPB : (a.den E σ).ptrs PB = σ.ptrs PB := pw_den E a PB hpw.1 σ
    have := ihb hok.2 h.2 hpw.2 (a.den E σ) (by rw [hPB]; exact hB) i
    rw [hPB] at this
    rw [this, iha hok.1 h.1 hpw.1 σ hB i]
  | ifle c a b iha ihb =>
    intro hok h hpw σ hB i; simp only [den]; split_ifs
    · exact iha hok.2.1 h.1 hpw.1 σ hB i
    · exact ihb hok.2.2 h.2 hpw.2 σ hB i
  | ifn i' j' a b iha ihb =>
    intro hok h hpw σ hB i; simp only [den]; split_ifs
    · exact iha hok.2.2.1 h.1 hpw.1 σ hB i
    · exact ihb hok.2.2.2 h.2 hpw.2 σ hB i
  | loop p n a iha =>
    intro hok h hpw σ hB i
    simp only [den, loopEnd]
    have hpB : p ≠ PB := hpw.1
    exact loopIt_induct (a.den E) p σ
      (fun τ => τ.ptrs PB = σ.ptrs PB ∧ τ.mem (cell (σ.ptrs PB) j i) = σ.mem (cell (σ.ptrs PB) j i))
      ⟨by simp [Function.update_of_ne hpB.symm], rfl⟩
      (fun τ hτ => by
        have hPB' : (a.den E τ).ptrs PB = τ.ptrs PB := pw_den E a PB hpw.2 τ
        refine ⟨?_, ?_⟩
        · simp only [loopStep]; rw [Function.update_of_ne hpB.symm, hPB', hτ.1]
        · simp only [loopStep]
          have := iha hok.2.2.1 h hpw.2 τ (by rw [hτ.1]; exact hB) i
          rw [hτ.1] at this
          rw [this, hτ.2]) (n.den σ ev0) |>.2
  | skip => intro _ _ _ _ _ _; rfl
  | rset _ _ => intro _ _ _ _ _ _; rfl
  | pset _ _ => intro _ _ _ _ _ _; rfl
  | negp _ _ => intro _ _ _ _ _ _; rfl
  | ceil _ _ => intro _ _ _ _ _ _; rfl
  | gauss _ => intro _ _ _ _ _ _; rfl

/-- Description cells (`≥ 0`) are unchanged. -/
theorem den_cells (E : Env) : ∀ (s : HS), s.CW → s.PW PB → ∀ σ, σ.ptrs PB < 0 →
    ∀ z : ℤ, 0 ≤ z → (s.den E σ).mem z = σ.mem z := by
  intro s
  induction s with
  | aset j' i' e =>
    intro _ _ σ hB z hz
    simp only [den]
    rw [Function.update_of_ne]
    have := cell_le (σ.ptrs PB) j' (i'.den σ ev0)
    omega
  | cset _ _ => intro h; exact h.elim
  | orc _ _ => intro h; exact h.elim
  | seq a b iha ihb =>
    intro h hpw σ hB z hz
    simp only [den]
    have hPB : (a.den E σ).ptrs PB = σ.ptrs PB := pw_den E a PB hpw.1 σ
    rw [ihb h.2 hpw.2 (a.den E σ) (by rw [hPB]; exact hB) z hz, iha h.1 hpw.1 σ hB z hz]
  | ifle c a b iha ihb =>
    intro h hpw σ hB z hz; simp only [den]; split_ifs
    · exact iha h.1 hpw.1 σ hB z hz
    · exact ihb h.2 hpw.2 σ hB z hz
  | ifn i' j' a b iha ihb =>
    intro h hpw σ hB z hz; simp only [den]; split_ifs
    · exact iha h.1 hpw.1 σ hB z hz
    · exact ihb h.2 hpw.2 σ hB z hz
  | loop p n a iha =>
    intro h hpw σ hB z hz
    simp only [den, loopEnd]
    have hpB : p ≠ PB := hpw.1
    exact loopIt_induct (a.den E) p σ (fun τ => τ.ptrs PB = σ.ptrs PB ∧ τ.mem z = σ.mem z)
      ⟨by simp [Function.update_of_ne hpB.symm], rfl⟩
      (fun τ hτ => by
        have hPB' : (a.den E τ).ptrs PB = τ.ptrs PB := pw_den E a PB hpw.2 τ
        refine ⟨?_, ?_⟩
        · simp only [loopStep]; rw [Function.update_of_ne hpB.symm, hPB', hτ.1]
        · simp only [loopStep]
          rw [iha h hpw.2 τ (by rw [hτ.1]; exact hB) z hz, hτ.2]) (n.den σ ev0) |>.2
  | skip => intro _ _ _ _ _ _; rfl
  | rset _ _ => intro _ _ _ _ _ _; rfl
  | pset _ _ => intro _ _ _ _ _ _; rfl
  | negp _ _ => intro _ _ _ _ _ _; rfl
  | ceil _ _ => intro _ _ _ _ _ _; rfl
  | gauss _ => intro _ _ _ _ _ _; rfl

end HS

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Prog` -/

section

/-!
# The programs of Proposition 4.1

`Pc` (construction) and the body of `Ev` (history evaluator), written in the statement language
`HS`. Register map: pointer registers `0, 1, 2` hold `d, k, D` (the evaluator recovers `k, D`
from the footer); the other names below are fixed user registers `< 500`.

Memory: description cells `0, …, F + 4` (`F = D (1 + k · k d)`), the view-pair block at
`OA = F + 5`, scratch regions at negative addresses below `ptrs PB`.
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt NE RE HS

/-! ### Register and region names -/

-- pointer registers
abbrev pd : ℕ := 0
abbrev pk : ℕ := 1
abbrev pD : ℕ := 2
abbrev pN : ℕ := 3
abbrev pF : ℕ := 4
abbrev pOA : ℕ := 5
abbrev pn : ℕ := 6
abbrev ptJ : ℕ := 7
abbrev pm : ℕ := 8
abbrev pH : ℕ := 9
abbrev prp : ℕ := 10
abbrev pNh : ℕ := 11
abbrev pt : ℕ := 12
abbrev pc1 : ℕ := 13
abbrev pc2 : ℕ := 14
abbrev pl : ℕ := 16
abbrev pRP : ℕ := 17
abbrev pRN : ℕ := 18
abbrev pyl : ℕ := 19
abbrev pyr : ℕ := 20
abbrev pyn : ℕ := 21
abbrev pit : ℕ := 22
abbrev pP : ℕ := 23
abbrev pQ : ℕ := 24
abbrev pa : ℕ := 25
abbrev pb : ℕ := 26
abbrev pix : ℕ := 27
abbrev pcnt : ℕ := 28
abbrev pz : ℕ := 30
abbrev pq : ℕ := 31

-- real registers
abbrev rv : ℕ := 0
abbrev rtau : ℕ := 1
abbrev rxi : ℕ := 2
abbrev rdel : ℕ := 3
abbrev rs2 : ℕ := 4
abbrev rsg : ℕ := 5
abbrev rT : ℕ := 6
abbrev rS2 : ℕ := 7
abbrev reps : ℕ := 8
abbrev rL : ℕ := 9
abbrev rth : ℕ := 10
abbrev rAL : ℕ := 11
abbrev rLEV : ℕ := 12
abbrev rPV : ℕ := 13
abbrev rg : ℕ := 14
abbrev rbest : ℕ := 15
abbrev rc : ℕ := 16
abbrev rs : ℕ := 17
abbrev rtheta : ℕ := 18
abbrev rtt : ℕ := 19

-- regions
abbrev RG : ℕ := 0
abbrev RX : ℕ := 1
abbrev RCP : ℕ := 2
abbrev RCC : ℕ := 3
abbrev RYP : ℕ := 4
abbrev RYC : ℕ := 5
abbrev RZ1 : ℕ := 6
abbrev RZ2 : ℕ := 7
abbrev RPS : ℕ := 8
abbrev RS : ℕ := 9
abbrev RV : ℕ := 10
abbrev RJ : ℕ := 11
abbrev RT : ℕ := 12

attribute [simp] pd pk pD pN pF pOA pn ptJ pm pH prp pNh pt pc1 pc2 pl pRP pRN pyl pyr pyn pit pP pQ pa pb pix pcnt pz pq rv rtau rxi rdel rs2 rsg rT rS2 reps rL rth rAL rLEV rPV rg rbest rc rs rtheta rtt RG RX RCP RCC RYP RYC RZ1 RZ2 RPS RS RV RJ RT

/-! ### Expression helpers -/

/-- `seq` of a list of statements. -/
def seqs : List HS → HS
  | [] => .skip
  | [a] => a
  | a :: l => .seq a (seqs l)

/-- `a · s + b`. -/
def ix (a s b : NE) : NE := .add (.mul a s) b

/-- The 2D fill index `0 + a · s + b` (the form of `den_fill2`). -/
def ix2 (a s b : NE) : NE := .add (.add (.lit 0) (.mul a s)) b

/-- The first cell of the block of stage `l + 1`: `l · (1 + k · N)`. -/
def blk (l : NE) : NE := .mul l (.add (.lit 1) (.mul (.var pk) (.var pN)))

/-- Cell `U_{l+1}[a][c d + i]` of the description (`l` is the stage index minus one). -/
def ucell (l a c i : NE) : RE :=
  .cel (.add (.add (.add (blk l) (.lit 1)) (.mul a (.var pN))) (ix c (.var pd) i))

/-- View `ℓ`, coordinate `i`. -/
def xv (ℓ i : NE) : RE := .arr RX (ix ℓ (.var pd) i)

/-- `[i = j] · e`. -/
def eqv (i j : NE) (e : RE) : RE := .ifn i j (.ifn j i e (.lit 0)) (.lit 0)

/-- `clip_L(y) = max(−L, min(L, y))`. -/
def clip (y : RE) : RE :=
  .ifle (.sub y (.var rL)) (.ifle (.add y (.var rL)) (.sub (.lit 0) (.var rL)) y) (.var rL)

/-- Matrix entry `(a, b)` of a region with stride `N`. -/
def mat (j : ℕ) (a b : NE) : RE := .arr j (ix a (.var pN) b)

/-! ### Shared pieces -/

/-- Draw `m d` Gaussians into region `RG`. -/
def gfill : HS :=
  .loop pc1 (.mul (.var pm) (.var pd)) (.seq (.gauss rg) (.aset RG (.add (.lit 0) (.var pc1)) (.var rg)))

/-- The view expression: `A_i + σ (γ_{ℓ i} − γ̄_i)` with `ℓ = pc1`, `i = pc2`. -/
def xexpr (Ai : RE) : RE :=
  .add Ai (.mul (.var rsg)
    (.sub (.arr RG (ix (.var pc1) (.var pd) (.var pc2)))
      (.div (.sum (.var pm) (.arr RG (ix (.bv 0) (.var pd) (.var pc2)))) (.nat (.var pm)))))

/-- Fill the views `x_ℓ`, `ℓ < m`. -/
def xfill (Ai : RE) : HS :=
  .loop pc1 (.var pm) (.loop pc2 (.var pd) (.aset RX (ix2 (.var pc1) (.var pd) (.var pc2)) (xexpr Ai)))

/-- `P_l = tr(C_l) (‖x_l‖² + d σ²)`. -/
def pexpr : RE :=
  .mul (.sum (.var pRP) (.arr RCP (ix (.bv 0) (.var pk) (.bv 0))))
    (.add (.sum (.var pd) (.mul (xv (.var pl) (.bv 0)) (xv (.var pl) (.bv 0))))
      (.mul (.nat (.var pd)) (.var rs2)))

/-- `C_{l+1}[a][a'] = Σ U[a][c d + i] U[a'][c' d + i'] C_l[c][c'] (x_i x_{i'} + σ² [i = i'])`,
`a = pc1`, `a' = pc2`; bound variables `c = 3, i = 2, c' = 1, i' = 0`. -/
def cexpr : RE :=
  .sum (.var pRP) (.sum (.var pd) (.sum (.var pRP) (.sum (.var pd)
    (.mul (.mul (.mul (ucell (.var pl) (.var pc1) (.bv 3) (.bv 2))
        (ucell (.var pl) (.var pc2) (.bv 1) (.bv 0)))
        (.arr RCP (ix (.bv 3) (.var pk) (.bv 1))))
      (.add (.mul (xv (.var pl) (.bv 2)) (xv (.var pl) (.bv 0)))
        (eqv (.bv 2) (.bv 0) (.var rs2)))))))

/-- One level of the gate. -/
def gateBody : HS := seqs [
  .rset rPV pexpr,
  .rset rAL (.ifle (.sub (.var rPV) (.var rT)) (.var rAL) (.lit 0)),
  .rset rLEV (.add (.var rLEV) (.var rAL)),
  .ceil pRN (.cel (blk (.var pl))),
  .loop pc1 (.var pRN) (.loop pc2 (.var pRN)
    (.aset RCC (ix2 (.var pc1) (.var pk) (.var pc2)) cexpr)),
  .loop pc1 (.var pRN) (.loop pc2 (.var pRN)
    (.aset RCP (ix2 (.var pc1) (.var pk) (.var pc2)) (.arr RCC (ix (.var pc1) (.var pk) (.var pc2))))),
  .pset pRP (.var pRN)]

/-- The gate over levels `l < H`: `rAL = 1` iff all `P_l ≤ T`, `rLEV` = number of consecutive
passes. -/
def gate (H : NE) : HS := seqs [
  .rset rAL (.lit 1), .rset rLEV (.lit 0),
  .aset RCP (.lit 0) (.lit 1), .pset pRP (.lit 1),
  .loop pl H gateBody]

/-! ### The construction -/

/-- `ŷ_{l}[a] = Σ U_l[a][c d + i] ŷ_{l−1}[c] x_{o + l − 1}[i]`, `a = pc1`, `l − 1 = pyl`. -/
def yexpr (o : ℕ) : RE :=
  .sum (.var pyr) (.sum (.var pd)
    (.mul (.mul (ucell (.var pyl) (.var pc1) (.bv 1) (.bv 0)) (.arr RYP (.bv 1)))
      (xv (.add (.mul (.lit o) (.var pD)) (.var pyl)) (.bv 0))))

/-- One step of the estimator chain. -/
def ychainBody (o : ℕ) : HS := seqs [
  .ceil pyn (.cel (blk (.var pyl))),
  .loop pc1 (.var pyn) (.aset RYC (.add (.lit 0) (.var pc1)) (yexpr o)),
  .loop pc1 (.var pyn) (.aset RYP (.add (.lit 0) (.var pc1)) (.arr RYC (.var pc1))),
  .pset pyr (.var pyn)]

/-- `ẑ[c d + i] = ŷ[c] x_{o D + H}[i]`. -/
def zexpr (o : ℕ) : RE := .mul (.arr RYP (.var pc1)) (xv (.add (.mul (.lit o) (.var pD)) (.var pH)) (.var pc2))

/-- The estimator chain on views `o D, …` written to region `Z` at `t N + c d + i`. -/
def ychain (o Z : ℕ) : HS := seqs [
  .aset RYP (.lit 0) (.lit 1), .pset pyr (.lit 1),
  .loop pyl (.var pH) (ychainBody o),
  .loop pc1 (.var pyr) (.loop pc2 (.var pd)
    (.aset Z (.add (.add (.mul (.var pt) (.var pN)) (.mul (.var pc1) (.var pd))) (.var pc2)) (zexpr o)))]

/-- One sample of stage `h = pH + 1`. -/
def sampleBody : HS := seqs [
  .orc 0 pOA,
  gfill,
  xfill (.cel (.add (.var pOA) (.var pc2))),
  gate (.add (.var pH) (.lit 1)),
  .aset RPS (.var pt) (.var rAL),
  ychain 1 RZ1,
  ychain 2 RZ2]

/-- `Z(t, b)` of region `Z` (bound variable `t = 0`). -/
def zv (Z : ℕ) (b : NE) : RE := .arr Z (.add (.mul (.bv 0) (.var pN)) b)

/-- The symmetrized clipped moment `S[b][b']`, `b = pc1`, `b' = pc2`. -/
def sexpr : RE :=
  .div (.sum (.var pn) (.mul (.arr RPS (.bv 0))
      (.add (clip (.mul (zv RZ1 (.var pc1)) (zv RZ2 (.var pc2))))
        (clip (.mul (zv RZ1 (.var pc2)) (zv RZ2 (.var pc1)))))))
    (.mul (.lit 2) (.nat (.var pn)))

/-- A fill of an `N_h × N_h` matrix region (stride `N`). -/
def mfill (j : ℕ) (e : RE) : HS :=
  .loop pc1 (.var pNh) (.loop pc2 (.var pNh) (.aset j (ix2 (.var pc1) (.var pN) (.var pc2)) e))

/-- The pivot search: the first pair `a < b` (lexicographic) maximizing `S[a][b]²`. -/
def pivot : HS := seqs [
  .rset rbest (.lit 0), .pset pP (.lit 0), .pset pQ (.lit 1),
  .loop pa (.var pNh) (.loop pb (.var pNh)
    (.ifn (.var pb) (.var pa) .skip
      (.ifle (.sub (.mul (mat RS (.var pa) (.var pb)) (mat RS (.var pa) (.var pb))) (.var rbest))
        .skip
        (seqs [.rset rbest (.mul (mat RS (.var pa) (.var pb)) (mat RS (.var pa) (.var pb))),
          .pset pP (.var pa), .pset pQ (.var pb)]))))]

/-- The rotation parameters `c, s` zeroing `S[P][Q]` (identity if `S[P][Q] = 0`). -/
def rotParams : HS :=
  .ifle (.mul (mat RS (.var pP) (.var pQ)) (mat RS (.var pP) (.var pQ)))
    (.seq (.rset rc (.lit 1)) (.rset rs (.lit 0)))
    (seqs [
      .rset rtheta (.div (.sub (mat RS (.var pQ) (.var pQ)) (mat RS (.var pP) (.var pP)))
        (.mul (.lit 2) (mat RS (.var pP) (.var pQ)))),
      .rset rtt (.sub (.sqrt (.add (.mul (.var rtheta) (.var rtheta)) (.lit 1))) (.var rtheta)),
      .rset rc (.div (.lit 1) (.sqrt (.add (.lit 1) (.mul (.var rtt) (.var rtt))))),
      .rset rs (.mul (.var rtt) (.var rc))])

/-- The rotation `J[a][e]`, `a = pc1`, `e = pc2`: `J_PP = J_QQ = c`, `J_PQ = −s`, `J_QP = s`. -/
def jexpr : RE :=
  .add (.add
    (eqv (.var pc1) (.var pc2)
      (.add (.lit 1) (.add (eqv (.var pc1) (.var pP) (.sub (.var rc) (.lit 1)))
        (eqv (.var pc1) (.var pQ) (.sub (.var rc) (.lit 1))))))
    (eqv (.var pc1) (.var pP) (eqv (.var pc2) (.var pQ) (.sub (.lit 0) (.var rs)))))
    (eqv (.var pc1) (.var pQ) (eqv (.var pc2) (.var pP) (.var rs)))

/-- `Σ_e A[a][e] B[e][b]` (`a = pc1`, `b = pc2`). -/
def mmul (A B : ℕ) : RE := .sum (.var pNh) (.mul (mat A (.var pc1) (.bv 0)) (mat B (.bv 0) (.var pc2)))

/-- `Σ_e A[a][e] B[b][e]`. -/
def mmulT (A B : ℕ) : RE := .sum (.var pNh) (.mul (mat A (.var pc1) (.bv 0)) (mat B (.var pc2) (.bv 0)))

/-- One Jacobi rotation: `S ← J S Jᵀ`, `V ← J V`. -/
def jacobiStep : HS := seqs [
  pivot, rotParams,
  mfill RJ jexpr,
  mfill RT (mmul RJ RS), mfill RS (mmulT RT RJ),
  mfill RT (mmul RJ RV), mfill RV (mat RT (.var pc1) (.var pc2))]

/-- Selection of the rows `i` with `S[i][i] > θ₀` (at most `k`) into block `h = pH + 1`. -/
def select : HS := seqs [
  .pset pcnt (.lit 0),
  .loop pix (.var pNh)
    (.ifle (.sub (mat RS (.var pix) (.var pix)) (.var rth)) .skip
      (.ifn (.var pk) (.var pcnt) .skip
        (.seq (.loop pc1 (.var pNh)
            (.cset (.add (.add (.add (blk (.var pH)) (.lit 1)) (.mul (.var pcnt) (.var pN)))
              (.var pc1)) (mat RV (.var pix) (.var pc1))))
          (.pset pcnt (.add (.var pcnt) (.lit 1)))))),
  .cset (blk (.var pH)) (.nat (.var pcnt)),
  .pset prp (.var pcnt)]

/-- One stage `h = pH + 1`. -/
def stageBody : HS := seqs [
  .pset pNh (.mul (.var prp) (.var pd)),
  .loop pt (.var pn) sampleBody,
  mfill RS sexpr,
  mfill RV (eqv (.var pc1) (.var pc2) (.lit 1)),
  .ifn (.var pNh) (.lit 1) .skip (.loop pit (.var ptJ) jacobiStep),
  select]

/-- Initialization: parameters, constants, zeroed description and footer. -/
def pcInit (Γ cE : ℚ) : HS := seqs [
  .rset rv (.cel (.lit 0)), .rset rtau (.cel (.lit 2)), .rset rxi (.cel (.lit 3)),
  .rset rdel (.cel (.lit 4)),
  .pset pN (.mul (.var pk) (.var pd)),
  .pset pF (.mul (.var pD) (.add (.lit 1) (.mul (.var pk) (.var pN)))),
  .pset pOA (.add (.var pF) (.lit 5)),
  .pset pm (.mul (.lit 3) (.var pD)),
  .negp PB pz,
  .rset rs2 (.mul (.mul (.lit 3) (.nat (.var pD))) (.var rv)),
  .rset rsg (.sqrt (.var rs2)),
  .rset rT (.div (.mul (.mul (.nat (.var pD)) (.nat (.var pN)))
      (.exp (.mul (.nat (.var pD)) (.log (.lit Γ))))) (.var rtau)),
  .rset rS2 (.mul (.mul (.lit 4) (.mul (.var rT) (.var rT)))
      (.exp (.mul (.nat (.var pD)) (.log (.lit cE))))),
  .rset reps (.div (.mul (.nat (.var pk)) (.var rxi))
      (.mul (.lit 2) (.mul (.nat (.var pN)) (.nat (.var pN))))),
  .rset rL (.div (.mul (.lit 2) (.var rS2)) (.var reps)),
  .rset rth (.mul (.mul (.lit 3) (.nat (.var pN))) (.var reps)),
  .ceil pn (.mul (.div (.mul (.lit 8) (.mul (.var rL) (.var rL))) (.mul (.var reps) (.var reps)))
      (.log (.div (.mul (.mul (.lit 2) (.mul (.nat (.var pN)) (.nat (.var pN)))) (.nat (.var pD)))
        (.var rdel)))),
  .ceil ptJ (.mul (.mul (.nat (.var pN)) (.nat (.var pN)))
      (.log (.div (.mul (.nat (.var pN)) (.var rL)) (.var reps)))),
  .loop pc1 (.add (.var pF) (.lit 5)) (.cset (.add (.lit 0) (.var pc1)) (.lit 0)),
  .cset (.var pF) (.lit (-5)),
  .cset (.add (.var pF) (.lit 1)) (.nat (.var pk)),
  .cset (.add (.var pF) (.lit 2)) (.nat (.var pD)),
  .cset (.add (.var pF) (.lit 3)) (.var rs2),
  .cset (.add (.var pF) (.lit 4)) (.var rT),
  .pset prp (.lit 1)]

/-- The construction. -/
def pcHS (Γ cE : ℚ) : HS := seqs [
  pcInit Γ cE,
  .loop pH (.var pD) stageBody,
  .pset 0 (.add (.var pF) (.lit 5))]

/-! ### The evaluator (after the footer scan has put the footer position in `pq`) -/

def evHS : HS := seqs [
  .ceil pk (.cel (.add (.var pq) (.lit 1))),
  .ceil pD (.cel (.add (.var pq) (.lit 2))),
  .rset rs2 (.cel (.add (.var pq) (.lit 3))),
  .rset rT (.cel (.add (.var pq) (.lit 4))),
  .rset rsg (.sqrt (.var rs2)),
  .pset pN (.mul (.var pk) (.var pd)),
  .pset pm (.mul (.lit 3) (.var pD)),
  .negp PB pd,
  gfill,
  xfill (.pt (.var pc2)),
  gate (.var pD),
  .ceil 0 (.var rLEV)]

/-! ### Well-formedness -/

theorem pcHS_ok (Γ cE : ℚ) : (pcHS Γ cE).ok := by
  simp [pcHS, pcInit, stageBody, sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk,
    ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, mfill, sexpr, zv, clip, mat, pivot, rotParams, jexpr, mmul,
    mmulT, jacobiStep, select, seqs, HS.ok, HS.PW, RE.ok, NE.ok, PB, RR, pd, pk, pD, pN, pF, pOA, pn, ptJ, pm, pH, prp, pNh, pt, pc1, pc2, pl, pRP, pRN, pyl, pyr, pyn, pit, pP, pQ, pa, pb, pix, pcnt, pz, pq, rv, rtau, rxi, rdel, rs2, rsg, rT, rS2, reps, rL, rth, rAL, rLEV, rPV, rg, rbest, rc, rs, rtheta, rtt, RG, RX, RCP, RCC, RYP, RYC, RZ1, RZ2, RPS, RS, RV, RJ, RT]

theorem evHS_ok : evHS.ok := by
  simp [evHS, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, seqs,
    HS.ok, HS.PW, RE.ok, NE.ok, PB, RR, pd, pk, pD, pN, pF, pOA, pn, ptJ, pm, pH, prp, pNh, pt, pc1, pc2, pl, pRP, pRN, pyl, pyr, pyn, pit, pP, pQ, pa, pb, pix, pcnt, pz, pq, rv, rtau, rxi, rdel, rs2, rsg, rT, rS2, reps, rL, rth, rAL, rLEV, rPV, rg, rbest, rc, rs, rtheta, rtt, RG, RX, RCP, RCC, RYP, RYC, RZ1, RZ2, RPS, RS, RV, RJ, RT]

theorem pcHS_need (Γ cE : ℚ) : 500 + (pcHS Γ cE).need ≤ 1000 := by
  simp [pcHS, pcInit, stageBody, sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk,
    ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, mfill, sexpr, zv, clip, mat, pivot, rotParams, jexpr, mmul,
    mmulT, jacobiStep, select, seqs, HS.need, RE.need, NE.need, pd, pk, pD, pN, pF, pOA, pn, ptJ, pm, pH, prp, pNh, pt, pc1, pc2, pl, pRP, pRN, pyl, pyr, pyn, pit, pP, pQ, pa, pb, pix, pcnt, pz, pq, rv, rtau, rxi, rdel, rs2, rsg, rT, rS2, reps, rL, rth, rAL, rLEV, rPV, rg, rbest, rc, rs, rtheta, rtt, RG, RX, RCP, RCC, RYP, RYC, RZ1, RZ2, RPS, RS, RV, RJ, RT]

theorem evHS_need : 500 + evHS.need ≤ 1000 := by
  simp [evHS, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, seqs,
    HS.need, RE.need, NE.need, pd, pk, pD, pN, pF, pOA, pn, ptJ, pm, pH, prp, pNh, pt, pc1, pc2, pl, pRP, pRN, pyl, pyr, pyn, pit, pP, pQ, pa, pb, pix, pcnt, pz, pq, rv, rtau, rxi, rdel, rs2, rsg, rT, rS2, reps, rL, rth, rAL, rLEV, rPV, rg, rbest, rc, rs, rtheta, rtt, RG, RX, RCP, RCC, RYP, RYC, RZ1, RZ2, RPS, RS, RV, RJ, RT]

theorem evHS_noOrc : evHS.NoOrc := by
  simp [evHS, gfill, xfill, gate, gateBody, seqs, HS.NoOrc]

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem1` -/

section

/-!
# Semantics of the program pieces, part 1: fills, views, gate
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt NE RE HS

/-- Entry `i` of region `j`. -/
def rd (σ : State) (j i : ℕ) : ℝ := σ.mem (cell (σ.ptrs PB) j i)

theorem cell_inj' {B : ℤ} {j j' i i' : ℕ} (h : cell B j i = cell B j' i') :
    i * RR + j = i' * RR + j' := by
  unfold cell at h; omega

theorem cell_inj {B : ℤ} {j : ℕ} {i i' : ℕ} (h : cell B j i = cell B j i') : i = i' := by
  unfold cell at h; simp only [RR] at h; omega

/-! ### Fills without side conditions on the expression's semantics -/

namespace HS

theorem den_fill1' (E : Env) (p j : ℕ) (n off : NE) (e : RE) (σ : State)
    (hpB : p ≠ PB) (hσp : σ.ptrs p = 0) (hoff : off.NoVar p) (hj : j < RR)
    (hok : e.ok 0) (hrd : e.NoRd j) (hB : σ.ptrs PB < 0) :
    (HS.loop p n (HS.aset j (NE.add off (NE.var p)) e)).den E σ =
      { σ with
        mem := fillR σ.mem (fun c => cell (σ.ptrs PB) j (off.den σ ev0 + c))
          (fun c => e.den { σ with ptrs := Function.update σ.ptrs p c } ev0) (n.den σ ev0) } := by
  refine den_fill1 E p j n off e σ hpB hσp hoff hj fun c _ m' hm' => ?_
  have hPB : ({ σ with ptrs := Function.update σ.ptrs p c } : State).ptrs PB = σ.ptrs PB := by
    simp [Function.update_of_ne hpB.symm]
  exact (RE.den_offReg j hj (σ := { σ with ptrs := Function.update σ.ptrs p c })
    (τ := { σ with ptrs := Function.update σ.ptrs p c, mem := m' })
    (fun _ _ => rfl) (fun _ _ => rfl) (by rw [hPB]; exact hB) (by rw [hPB]; exact hm')
    e 0 ev0 hok hrd).1.symm

theorem den_fill2' (E : Env) (p₁ p₂ j : ℕ) (n₁ n₂ off str : NE) (e : RE) (σ : State)
    (h12 : p₁ ≠ p₂) (hp1B : p₁ ≠ PB) (hp2B : p₂ ≠ PB) (hσ1 : σ.ptrs p₁ = 0) (hσ2 : σ.ptrs p₂ = 0)
    (hoff1 : off.NoVar p₁) (hoff2 : off.NoVar p₂) (hstr1 : str.NoVar p₁) (hstr2 : str.NoVar p₂)
    (hn2 : n₂.NoVar p₁) (hj : j < RR) (hok : e.ok 0) (hrd : e.NoRd j) (hB : σ.ptrs PB < 0) :
    (HS.loop p₁ n₁ (HS.loop p₂ n₂
      (HS.aset j (NE.add (NE.add off (NE.mul (NE.var p₁) str)) (NE.var p₂)) e))).den E σ =
      { σ with
        mem := fillR2 σ.mem
          (fun a c => cell (σ.ptrs PB) j (off.den σ ev0 + a * str.den σ ev0 + c))
          (fun a c => e.den
            { σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c } ev0)
          (n₂.den σ ev0) (n₁.den σ ev0) } := by
  refine den_fill2 E p₁ p₂ j n₁ n₂ off str e σ h12 hp1B hp2B hσ1 hσ2 hoff1 hoff2 hstr1 hstr2 hn2 hj
    fun a _ c _ m' hm' => ?_
  have hPB : ({ σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c } : State).ptrs PB
      = σ.ptrs PB := by
    simp [Function.update_of_ne hp1B.symm, Function.update_of_ne hp2B.symm]
  exact (RE.den_offReg j hj
    (σ := { σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c })
    (τ := { σ with ptrs := Function.update (Function.update σ.ptrs p₁ a) p₂ c, mem := m' })
    (fun _ _ => rfl) (fun _ _ => rfl) (by rw [hPB]; exact hB) (by rw [hPB]; exact hm')
    e 0 ev0 hok hrd).1.symm

end HS

/-! ### Reading after fills -/

theorem rd_fillR_same (σ : State) (j : ℕ) (g : ℕ → ℕ) (v : ℕ → ℝ) (N : ℕ)
    (hg : ∀ c < N, ∀ c' < N, g c = g c' → c = c') (c : ℕ) (hc : c < N) :
    rd { σ with mem := fillR σ.mem (fun c => cell (σ.ptrs PB) j (g c)) v N } j (g c) = v c := by
  unfold rd
  exact fillR_get σ.mem _ v N (fun a ha b hb h => hg a ha b hb (cell_inj h)) c hc

theorem rd_fillR_other (σ : State) (j j' : ℕ) (hj : j < RR) (hj' : j' < RR) (hjj : j ≠ j')
    (g : ℕ → ℕ) (v : ℕ → ℝ) (N i : ℕ) :
    rd { σ with mem := fillR σ.mem (fun c => cell (σ.ptrs PB) j (g c)) v N } j' i = rd σ j' i := by
  unfold rd
  exact fillR_other σ.mem _ v _ N fun c _ h => cell_ne_of_ne hj' hj (Ne.symm hjj) h

theorem mem_fillR_cell (σ : State) (j : ℕ) (hB : σ.ptrs PB < 0) (g : ℕ → ℕ) (v : ℕ → ℝ) (N : ℕ)
    (z : ℤ) (hz : 0 ≤ z) : fillR σ.mem (fun c => cell (σ.ptrs PB) j (g c)) v N z = σ.mem z :=
  fillR_other σ.mem _ v z N fun c _ h => by
    have := cell_le (σ.ptrs PB) j (g c)
    omega

theorem rd_fillR2_same (σ : State) (j : ℕ) (g : ℕ → ℕ → ℕ) (v : ℕ → ℕ → ℝ) (N₂ N₁ : ℕ)
    (hg : ∀ a < N₁, ∀ c < N₂, ∀ a' < N₁, ∀ c' < N₂, g a c = g a' c' → a = a' ∧ c = c')
    (a c : ℕ) (ha : a < N₁) (hc : c < N₂) :
    rd { σ with mem := fillR2 σ.mem (fun a c => cell (σ.ptrs PB) j (g a c)) v N₂ N₁ } j (g a c) =
      v a c := by
  unfold rd
  exact fillR2_get σ.mem _ v N₂ N₁ (fun a ha c hc a' ha' c' hc' h => hg a ha c hc a' ha' c' hc'
    (cell_inj h)) a ha c hc

theorem rd_fillR2_other (σ : State) (j j' : ℕ) (hj : j < RR) (hj' : j' < RR) (hjj : j ≠ j')
    (g : ℕ → ℕ → ℕ) (v : ℕ → ℕ → ℝ) (N₂ N₁ i : ℕ) :
    rd { σ with mem := fillR2 σ.mem (fun a c => cell (σ.ptrs PB) j (g a c)) v N₂ N₁ } j' i =
      rd σ j' i := by
  unfold rd
  exact fillR2_other σ.mem _ v N₂ _ N₁ fun a _ c _ h => cell_ne_of_ne hj' hj (Ne.symm hjj) h

theorem mem_fillR2_cell (σ : State) (j : ℕ) (hB : σ.ptrs PB < 0) (g : ℕ → ℕ → ℕ)
    (v : ℕ → ℕ → ℝ) (N₂ N₁ : ℕ) (z : ℤ) (hz : 0 ≤ z) :
    fillR2 σ.mem (fun a c => cell (σ.ptrs PB) j (g a c)) v N₂ N₁ z = σ.mem z :=
  fillR2_other σ.mem _ v N₂ z N₁ fun a _ c _ h => by
    have := cell_le (σ.ptrs PB) j (g a c)
    omega

/-- Index injectivity for row-major layouts. -/
theorem ix_inj {S N₁ N₂ : ℕ} (hS : N₂ ≤ S) :
    ∀ a < N₁, ∀ c < N₂, ∀ a' < N₁, ∀ c' < N₂, 0 + a * S + c = 0 + a' * S + c' → a = a' ∧ c = c' := by
  intro a _ c hc a' _ c' hc' h
  simp only [zero_add] at h
  have h1 : a = a' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : (a + 1) * S ≤ a' * S := Nat.mul_le_mul_right S hlt
      nlinarith
    · have : (a' + 1) * S ≤ a * S := Nat.mul_le_mul_right S hlt
      nlinarith
  subst h1
  exact ⟨rfl, by omega⟩


/-! ### The gate: model -/

/-- Row count `r_l` read from the description (`r_0 = 1`). -/
def gRows (cellR : ℕ → ℝ) (k N : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => ⌈cellR (l * (1 + k * N))⌉₊

/-- The gate matrices `C_l` (entries `a, a' < r_l`). -/
def gC (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ _ => 1
  | l + 1 => fun a a' => ∑ c ∈ Finset.range (gRows cellR k N l), ∑ i ∈ Finset.range d,
      ∑ c' ∈ Finset.range (gRows cellR k N l), ∑ i' ∈ Finset.range d,
        cellR (l * (1 + k * N) + 1 + a * N + (c * d + i)) *
          cellR (l * (1 + k * N) + 1 + a' * N + (c' * d + i')) * gC cellR X d k N s2 l c c' *
          (X (l * d + i) * X (l * d + i') + (if i ≤ i' then (if i' ≤ i then s2 else 0) else 0))

/-- `P_l = tr(C_l) (‖x_l‖² + d σ²)`. -/
def gP (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l : ℕ) : ℝ :=
  (∑ a ∈ Finset.range (gRows cellR k N l), gC cellR X d k N s2 l a a) *
    (∑ i ∈ Finset.range d, X (l * d + i) * X (l * d + i) + (d : ℝ) * s2)

/-- `1` iff `P_{l'} ≤ T` for all `l' < l`. -/
def gAL (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => if gP cellR X d k N s2 l - T ≤ 0 then gAL cellR X d k N s2 T l else 0

/-- The number of consecutive passes among the first `l` levels. -/
def gLEV (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => gLEV cellR X d k N s2 T l + gAL cellR X d k N s2 T (l + 1)

/-! ### Syntactic frames -/

/-- Pointer-register values of the expressions' evaluation states. -/
theorem upd_ne {α : Type} (f : ℕ → α) (p q : ℕ) (v : α) (h : q ≠ p) :
    Function.update f p v q = f q := Function.update_of_ne h _ _


/-! ### Evaluation of the gate expressions -/

theorem pexpr_den (τ : State) (d k rp l : ℕ) (hd : τ.ptrs pd = d) (hk : τ.ptrs pk = k)
    (hrp : τ.ptrs pRP = rp) (hl : τ.ptrs pl = l) :
    pexpr.den τ ev0 = (∑ a ∈ Finset.range rp, rd τ RCP (a * k + a)) *
      (∑ i ∈ Finset.range d, rd τ RX (l * d + i) * rd τ RX (l * d + i) + (d : ℝ) * τ.regs rs2) := by
  simp [pexpr, RE.den, NE.den, xv, ix, hd, hk, hrp, hl, rd, cons]

theorem cexpr_den (τ : State) (d k N rp l a a' : ℕ) (hd : τ.ptrs pd = d) (hk : τ.ptrs pk = k)
    (hN : τ.ptrs pN = N) (hrp : τ.ptrs pRP = rp) (hl : τ.ptrs pl = l) (ha : τ.ptrs pc1 = a)
    (ha' : τ.ptrs pc2 = a') :
    cexpr.den τ ev0 = ∑ c ∈ Finset.range rp, ∑ i ∈ Finset.range d,
      ∑ c' ∈ Finset.range rp, ∑ i' ∈ Finset.range d,
        τ.mem ((l * (1 + k * N) + 1 + a * N + (c * d + i) : ℕ) : ℤ) *
          τ.mem ((l * (1 + k * N) + 1 + a' * N + (c' * d + i') : ℕ) : ℤ) * rd τ RCP (c * k + c') *
          (rd τ RX (l * d + i) * rd τ RX (l * d + i') +
            (if i ≤ i' then (if i' ≤ i then τ.regs rs2 else 0) else 0)) := by
  simp [cexpr, RE.den, NE.den, ucell, blk, xv, ix, eqv, hd, hk, hN, hrp, hl, ha, ha', rd, cons]


/-! ### Loop invariants -/

theorem loopIt_inv (f : State → State) (p : ℕ) (σ : State) (I : ℕ → State → Prop) (N : ℕ)
    (h0 : I 0 { σ with ptrs := Function.update σ.ptrs p 0 })
    (hs : ∀ c < N, ∀ τ, I c τ → I (c + 1) (HS.loopStep f p τ)) :
    ∀ c ≤ N, I c (HS.loopIt f p c σ) := by
  intro c
  induction c with
  | zero => intro _; exact h0
  | succ c ih => intro hc; rw [HS.loopIt_succ]; exact hs c (by omega) _ (ih (by omega))

@[simp] theorem rd_ptrs_upd (τ : State) (p : ℕ) (v : ℤ) (hp : p ≠ PB) (j i : ℕ) :
    rd { τ with ptrs := Function.update τ.ptrs p v } j i = rd τ j i := by
  simp [rd, Function.update_of_ne hp.symm]

@[simp] theorem rd_regs_upd (τ : State) (r : ℕ → ℝ) (j i : ℕ) :
    rd { τ with regs := r } j i = rd τ j i := rfl

theorem rd_fill2_lit0 (σ : State) (j S : ℕ) (v : ℕ → ℕ → ℝ) (N₂ N₁ : ℕ) (hS : N₂ ≤ S)
    (a c : ℕ) (ha : a < N₁) (hc : c < N₂) :
    rd { σ with mem := fillR2 σ.mem (fun a c => cell (σ.ptrs PB) j (0 + a * S + c)) v N₂ N₁ } j
      (a * S + c) = v a c := by
  have := rd_fillR2_same σ j (fun a c => 0 + a * S + c) v N₂ N₁ (ix_inj hS) a c ha hc
  simpa using this

/-! ### The gate: semantics -/

/-- The gate invariant after `c` levels (`σ` is the state at the gate's entry). -/
structure GateInv (σ : State) (d k N c : ℕ) (τ : State) : Prop where
  rows : τ.ptrs pRP = gRows (fun z : ℕ => σ.mem z) k N c
  cmat : ∀ a < gRows (fun z : ℕ => σ.mem z) k N c, ∀ a' < gRows (fun z : ℕ => σ.mem z) k N c,
    rd τ RCP (a * k + a') = gC (fun z : ℕ => σ.mem z) (rd σ RX) d k N (σ.regs rs2) c a a'
  al : τ.regs rAL = gAL (fun z : ℕ => σ.mem z) (rd σ RX) d k N (σ.regs rs2) (σ.regs rT) c
  lev : τ.regs rLEV = gLEV (fun z : ℕ => σ.mem z) (rd σ RX) d k N (σ.regs rs2) (σ.regs rT) c
  pB : τ.ptrs PB = σ.ptrs PB
  pd' : τ.ptrs pd = d
  pk' : τ.ptrs pk = k
  pN' : τ.ptrs pN = N
  c1 : τ.ptrs pc1 = 0
  c2 : τ.ptrs pc2 = 0
  s2 : τ.regs rs2 = σ.regs rs2
  T : τ.regs rT = σ.regs rT
  X : ∀ i, rd τ RX i = rd σ RX i
  cells : ∀ z : ℤ, 0 ≤ z → τ.mem z = σ.mem z

theorem gateBody_step (E : Env) (σ τ : State) (d k N c : ℕ) (hB : σ.ptrs PB < 0)
    (hI : GateInv σ d k N c τ) (hl : τ.ptrs pl = c)
    (hrows : gRows (fun z : ℕ => σ.mem z) k N (c + 1) ≤ k) :
    GateInv σ d k N (c + 1) (gateBody.den E τ) ∧ (gateBody.den E τ).ptrs pl = c := by
  set cellR : ℕ → ℝ := fun z : ℕ => σ.mem z with hcellR
  set X : ℕ → ℝ := rd σ RX with hX
  set RN := gRows cellR k N (c + 1) with hRN
  have hBτ : τ.ptrs PB < 0 := by rw [hI.pB]; exact hB
  -- the scalar steps
  set τ1 : State := { τ with regs := Function.update τ.regs rPV (pexpr.den τ ev0) } with hτ1
  set v2 := (RE.ifle (.sub (.var rPV) (.var rT)) (.var rAL) (.lit 0)).den τ1 ev0 with hv2
  set τ2 : State := { τ1 with regs := Function.update τ1.regs rAL v2 } with hτ2
  set v3 := (RE.add (.var rLEV) (.var rAL)).den τ2 ev0 with hv3
  set τ3 : State := { τ2 with regs := Function.update τ2.regs rLEV v3 } with hτ3
  set v4 : ℤ := (⌈(RE.cel (blk (.var pl))).den τ3 ev0⌉₊ : ℤ) with hv4
  set τ4 : State := { τ3 with ptrs := Function.update τ3.ptrs pRN v4 } with hτ4
  have hP : pexpr.den τ ev0 = gP cellR X d k N (σ.regs rs2) c := by
    rw [pexpr_den τ d k (gRows cellR k N c) c hI.pd' hI.pk' hI.rows hl, gP]
    congr 1
    · exact Finset.sum_congr rfl fun a ha => by
        rw [Finset.mem_range] at ha; exact hI.cmat a ha a ha
    · simp only [hI.X, hI.s2, hX]
  have hAL3 : τ3.regs rAL = gAL cellR X d k N (σ.regs rs2) (σ.regs rT) (c + 1) := by
    simp only [hτ3, hτ2, hτ1, hv3, hv2, RE.den, gAL]
    simp [Function.update_of_ne, hP, hI.T, hI.al]
    rfl
  have hLEV3 : τ3.regs rLEV = gLEV cellR X d k N (σ.regs rs2) (σ.regs rT) (c + 1) := by
    have h1 : τ3.regs rLEV = τ.regs rLEV + τ3.regs rAL := by
      simp [hτ3, hτ2, hτ1, hv3, hv2, RE.den, Function.update_of_ne]
    rw [h1, hI.lev, hAL3]
    rfl
  have hRN4 : τ4.ptrs pRN = RN := by
    simp only [hτ4, Function.update_self, hRN, gRows, hv4]
    simp only [RE.den, blk, NE.den, hτ3, hτ2, hτ1]
    rw [hl, hI.pk', hI.pN', hI.cells _ (by positivity)]
    simp [hcellR]
  have h4p : ∀ q, q ≠ pRN → τ4.ptrs q = τ.ptrs q := fun q hq => by
    simp [hτ4, hτ3, hτ2, hτ1, Function.update_of_ne hq]
  have h4m : τ4.mem = τ.mem := rfl
  -- the C fill
  have hfill5 := HS.den_fill2' E pc1 pc2 RCC (.var pRN) (.var pRN) (.lit 0) (.var pk) cexpr τ4
    (by decide) (by decide) (by decide) (by rw [h4p _ (by decide)]; exact hI.c1)
    (by rw [h4p _ (by decide)]; exact hI.c2) trivial trivial (by simp [NE.NoVar])
    (by simp [NE.NoVar]) (by simp [NE.NoVar]) (by decide)
    (by simp [cexpr, ucell, blk, xv, ix, eqv, RE.ok, NE.ok, PB, RR])
    (by simp [cexpr, ucell, blk, xv, ix, eqv, RE.NoRd]) (by rw [h4p _ (by decide)]; exact hBτ)
  set τ5 := (HS.loop pc1 (.var pRN) (HS.loop pc2 (.var pRN)
    (HS.aset RCC (ix2 (.var pc1) (.var pk) (.var pc2)) cexpr))).den E τ4 with hτ5
  have hk4 : (τ4.ptrs pk).toNat = k := by rw [h4p _ (by decide), hI.pk']; simp
  have hRN' : (τ4.ptrs pRN).toNat = RN := by rw [hRN4]; simp
  set m5 := fillR2 τ4.mem (fun a c => cell (τ4.ptrs PB) RCC (0 + a * k + c))
    (fun a c => cexpr.den { τ4 with ptrs := Function.update (Function.update τ4.ptrs pc1 a) pc2 c } ev0)
    RN RN with hm5
  have hfill5' : τ5 = { τ4 with mem := m5 } := by
    rw [hτ5]; refine hfill5.trans ?_; simp only [NE.den, hk4, hRN', hm5]
  have hval5 : ∀ a < RN, ∀ a' < RN,
      rd τ5 RCC (a * k + a') = gC cellR X d k N (σ.regs rs2) (c + 1) a a' := by
    intro a ha a' ha'
    rw [hfill5', hm5, rd_fill2_lit0 τ4 RCC k _ RN RN hrows a a' ha ha']
    set τ4' : State := { τ4 with ptrs := Function.update (Function.update τ4.ptrs pc1 a) pc2 a' }
      with hτ4'
    have hp' : ∀ q, q ≠ pc1 → q ≠ pc2 → q ≠ pRN → τ4'.ptrs q = τ.ptrs q := fun q h1 h2 h3 => by
      simp only [hτ4']; rw [Function.update_of_ne h2, Function.update_of_ne h1, h4p q h3]
    have e1 : τ4'.ptrs pd = d := by rw [hp' _ (by decide) (by decide) (by decide)]; exact hI.pd'
    have e2 : τ4'.ptrs pk = k := by rw [hp' _ (by decide) (by decide) (by decide)]; exact hI.pk'
    have e3 : τ4'.ptrs pN = N := by rw [hp' _ (by decide) (by decide) (by decide)]; exact hI.pN'
    have e4 : τ4'.ptrs pRP = gRows cellR k N c := by
      rw [hp' _ (by decide) (by decide) (by decide)]; exact hI.rows
    have e5 : τ4'.ptrs pl = c := by rw [hp' _ (by decide) (by decide) (by decide)]; exact hl
    have e6 : τ4'.ptrs pc1 = a := by simp [hτ4']
    have e7 : τ4'.ptrs pc2 = a' := by simp [hτ4']
    rw [cexpr_den τ4' d k N (gRows cellR k N c) c a a' e1 e2 e3 e4 e5 e6 e7]
    have hrd' : ∀ j i, rd τ4' j i = rd τ j i := fun j i => by
      simp only [rd, hτ4']
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h4p _ (by decide)]
    have hmem' : ∀ z : ℕ, τ4'.mem (z : ℤ) = cellR z := fun z => by
      show τ.mem (z : ℤ) = σ.mem (z : ℤ)
      exact hI.cells _ (by positivity)
    have hs2' : τ4'.regs rs2 = σ.regs rs2 := by
      simp only [hτ4', hτ4, hτ3, hτ2, hτ1]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide)]
      exact hI.s2
    simp only [gC]
    refine Finset.sum_congr rfl fun c₁ hc₁ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun c₂ hc₂ => Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.mem_range] at hc₁ hc₂
    rw [hmem', hmem', hrd', hrd', hrd', hI.cmat c₁ hc₁ c₂ hc₂, hI.X, hI.X, hs2']
  -- the copy fill
  have h5p : τ5.ptrs = τ4.ptrs := by rw [hfill5']
  have h5r : τ5.regs = τ4.regs := by rw [hfill5']
  have hfill6 := HS.den_fill2' E pc1 pc2 RCP (.var pRN) (.var pRN) (.lit 0) (.var pk)
    (.arr RCC (ix (.var pc1) (.var pk) (.var pc2))) τ5
    (by decide) (by decide) (by decide) (by rw [h5p, h4p _ (by decide)]; exact hI.c1)
    (by rw [h5p, h4p _ (by decide)]; exact hI.c2) trivial trivial (by simp [NE.NoVar])
    (by simp [NE.NoVar]) (by simp [NE.NoVar]) (by decide)
    (by simp [ix, RE.ok, NE.ok, RR]) (by simp [ix, RE.NoRd])
    (by rw [h5p, h4p _ (by decide)]; exact hBτ)
  set τ6 := (HS.loop pc1 (.var pRN) (HS.loop pc2 (.var pRN)
    (HS.aset RCP (ix2 (.var pc1) (.var pk) (.var pc2))
      (.arr RCC (ix (.var pc1) (.var pk) (.var pc2)))))).den E τ5 with hτ6
  have hk5 : (τ5.ptrs pk).toNat = k := by rw [h5p]; exact hk4
  have hRN5 : (τ5.ptrs pRN).toNat = RN := by rw [h5p]; exact hRN'
  set m6 := fillR2 τ5.mem (fun a c => cell (τ5.ptrs PB) RCP (0 + a * k + c))
    (fun a c => (RE.arr RCC (ix (.var pc1) (.var pk) (.var pc2))).den
      { τ5 with ptrs := Function.update (Function.update τ5.ptrs pc1 a) pc2 c } ev0) RN RN with hm6
  have hfill6' : τ6 = { τ5 with mem := m6 } := by
    rw [hτ6]; refine hfill6.trans ?_; simp only [NE.den, hk5, hRN5, hm6]
  have hval6 : ∀ a < RN, ∀ a' < RN,
      rd τ6 RCP (a * k + a') = gC cellR X d k N (σ.regs rs2) (c + 1) a a' := by
    intro a ha a' ha'
    rw [hfill6', hm6, rd_fill2_lit0 τ5 RCP k _ RN RN hrows a a' ha ha', ← hval5 a ha a' ha']
    simp only [RE.den, ix, NE.den, rd]
    simp [Function.update_apply, hk5, PB]
  set τ7 : State := { τ6 with ptrs := Function.update τ6.ptrs pRP ((τ6.ptrs pRN).toNat : ℤ) }
    with hτ7
  have hbody : gateBody.den E τ = τ7 := rfl
  have h6p : τ6.ptrs = τ4.ptrs := by rw [hfill6', ← h5p]
  have h6r : τ6.regs = τ4.regs := by rw [hfill6', ← h5r]
  have h7p : ∀ q, q ≠ pRP → q ≠ pRN → τ7.ptrs q = τ.ptrs q := fun q h1 h2 => by
    simp only [hτ7]; rw [Function.update_of_ne h1, h6p, h4p q h2]
  have h7r : τ7.regs = τ3.regs := by simp only [hτ7]; rw [h6r]
  have h7mX : ∀ i, rd τ7 RX i = rd τ RX i := fun i => by
    have e1 : rd τ7 RX i = rd τ6 RX i := by
      simp only [rd, hτ7]; rw [Function.update_of_ne (by decide)]
    rw [e1, hfill6', hm6, rd_fillR2_other τ5 RCP RX (by decide) (by decide) (by decide),
      hfill5', hm5, rd_fillR2_other τ4 RCC RX (by decide) (by decide) (by decide)]
    simp only [rd, h4p PB (by decide)]
    rfl
  have h7c : ∀ z : ℤ, 0 ≤ z → τ7.mem z = τ.mem z := fun z hz => by
    show τ6.mem z = τ.mem z
    rw [hfill6', hm6]
    show fillR2 τ5.mem _ _ RN RN z = τ.mem z
    rw [mem_fillR2_cell τ5 RCP (by rw [h5p, h4p _ (by decide)]; exact hBτ) _ _ RN RN z hz,
      hfill5', hm5]
    show fillR2 τ4.mem _ _ RN RN z = τ.mem z
    rw [mem_fillR2_cell τ4 RCC (by rw [h4p _ (by decide)]; exact hBτ) _ _ RN RN z hz]
  rw [hbody]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [hτ7, Function.update_self]; rw [h6p, hRN4, Int.toNat_natCast]
  · intro a ha a' ha'
    have e1 : rd τ7 RCP (a * k + a') = rd τ6 RCP (a * k + a') := by
      simp only [rd, hτ7]; rw [Function.update_of_ne (by decide)]
    rw [e1]; exact hval6 a ha a' ha'
  · rw [h7r]; exact hAL3
  · rw [h7r]; exact hLEV3
  · rw [h7p _ (by decide) (by decide)]; exact hI.pB
  · rw [h7p _ (by decide) (by decide)]; exact hI.pd'
  · rw [h7p _ (by decide) (by decide)]; exact hI.pk'
  · rw [h7p _ (by decide) (by decide)]; exact hI.pN'
  · rw [h7p _ (by decide) (by decide)]; exact hI.c1
  · rw [h7p _ (by decide) (by decide)]; exact hI.c2
  · rw [h7r]; simp only [hτ3, hτ2, hτ1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hI.s2
  · rw [h7r]; simp only [hτ3, hτ2, hτ1]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hI.T
  · intro i; rw [h7mX]; exact hI.X i
  · intro z hz; rw [h7c z hz]; exact hI.cells z hz
  · rw [h7p _ (by decide) (by decide)]; exact hl


theorem GateInv.upd_ptr {σ τ : State} {d k N c : ℕ} (h : GateInv σ d k N c τ) (p : ℕ) (v : ℤ)
    (hp : p ≠ pRP ∧ p ≠ PB ∧ p ≠ pd ∧ p ≠ pk ∧ p ≠ pN ∧ p ≠ pc1 ∧ p ≠ pc2) :
    GateInv σ d k N c { τ with ptrs := Function.update τ.ptrs p v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  refine ⟨?_, ?_, h.al, h.lev, ?_, ?_, ?_, ?_, ?_, ?_, h.s2, h.T, ?_, h.cells⟩
  · simp only; rw [Function.update_of_ne (Ne.symm h1)]; exact h.rows
  · intro a ha a' ha'; rw [rd_ptrs_upd τ p v h2]; exact h.cmat a ha a' ha'
  · simp only; rw [Function.update_of_ne (Ne.symm h2)]; exact h.pB
  · simp only; rw [Function.update_of_ne (Ne.symm h3)]; exact h.pd'
  · simp only; rw [Function.update_of_ne (Ne.symm h4)]; exact h.pk'
  · simp only; rw [Function.update_of_ne (Ne.symm h5)]; exact h.pN'
  · simp only; rw [Function.update_of_ne (Ne.symm h6)]; exact h.c1
  · simp only; rw [Function.update_of_ne (Ne.symm h7)]; exact h.c2
  · intro i; rw [rd_ptrs_upd τ p v h2]; exact h.X i

theorem gate_den (E : Env) (H : NE) (σ : State) (d k N : ℕ) (hB : σ.ptrs PB < 0)
    (hd : σ.ptrs pd = d) (hk : σ.ptrs pk = k) (hN : σ.ptrs pN = N)
    (hl0 : σ.ptrs pl = 0) (h10 : σ.ptrs pc1 = 0) (h20 : σ.ptrs pc2 = 0) (hH : H.NoVar pRP)
    (hrows : ∀ l ≤ H.den σ ev0, gRows (fun z : ℕ => σ.mem z) k N l ≤ k) :
    GateInv σ d k N (H.den σ ev0) ((gate H).den E σ) ∧ ((gate H).den E σ).ptrs pl = 0 := by
  set σ1 := (HS.pset pRP (.lit 1)).den E ((HS.aset RCP (.lit 0) (.lit 1)).den E
    ((HS.rset rLEV (.lit 0)).den E ((HS.rset rAL (.lit 1)).den E σ))) with hσ1
  have hg : (gate H).den E σ = HS.loopEnd (gateBody.den E) pl (H.den σ1 ev0) σ1 := rfl
  have hHσ : H.den σ1 ev0 = H.den σ ev0 :=
    NE.den_noVar (fun q hq => by simp [hσ1, HS.den, Function.update_of_ne hq]) ev0 H hH
  rw [hHσ] at hg
  set NH := H.den σ ev0 with hNH
  -- the invariant at the start
  have h0 : GateInv σ d k N 0 { σ1 with ptrs := Function.update σ1.ptrs pl 0 } ∧
      ({ σ1 with ptrs := Function.update σ1.ptrs pl 0 } : State).ptrs pl = 0 := by
    have hσ1p : σ1.ptrs = Function.update σ.ptrs pRP 1 := by simp [hσ1, HS.den, NE.den]
    have hσ1r : σ1.regs = Function.update (Function.update σ.regs rAL 1) rLEV 0 := by
      simp [hσ1, HS.den, RE.den]
    have hσ1m : σ1.mem = Function.update σ.mem (cell (σ.ptrs PB) RCP 0) 1 := by
      simp [hσ1, HS.den, RE.den, NE.den]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp⟩
    · simp [hσ1p, gRows]
    · intro a ha a' ha'
      simp only [gRows, Nat.lt_one_iff] at ha ha'
      subst ha; subst ha'
      simp [rd, hσ1p, hσ1m, Function.update_apply, PB, gC]
    · simp [hσ1r, gAL]
    · simp [hσ1r, gLEV]
    · simp [hσ1p, Function.update_apply, PB]
    · simp [hσ1p, Function.update_apply, hd]
    · simp [hσ1p, Function.update_apply, hk]
    · simp [hσ1p, Function.update_apply, hN]
    · simp [hσ1p, Function.update_apply, h10]
    · simp [hσ1p, Function.update_apply, h20]
    · simp [hσ1r, Function.update_apply]
    · simp [hσ1r, Function.update_apply]
    · intro i
      have e1 : (Function.update (Function.update σ.ptrs pRP 1) pl 0) PB = σ.ptrs PB := by
        simp [Function.update_apply, PB]
      simp only [rd, hσ1p, hσ1m, e1]
      rw [Function.update_of_ne]
      intro h
      have := cell_inj' h
      simp [RR] at this
    · intro z hz
      simp only [hσ1m]
      rw [Function.update_of_ne]
      have := cell_le (σ.ptrs PB) RCP 0
      omega
  have hinv := loopIt_inv (gateBody.den E) pl σ1
    (fun c τ => GateInv σ d k N c τ ∧ τ.ptrs pl = c) NH h0 (fun c hc τ hτ => by
      obtain ⟨h1, h2⟩ := gateBody_step E σ τ d k N c hB hτ.1 hτ.2 (hrows (c + 1) (by omega))
      refine ⟨h1.upd_ptr pl _ (by decide), ?_⟩
      simp [HS.loopStep, h2]) NH le_rfl
  rw [hg]
  exact ⟨hinv.1.upd_ptr pl 0 (by decide), by simp [HS.loopEnd]⟩

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem2` -/

section

/-!
# Semantics of the program pieces, part 2: views and the estimator chain
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! ### Views -/

/-- The view `x_ℓ[i] = A_i + σ (G[ℓ d + i] − (1/m) Σ_v G[v d + i])`. -/
def xview (A G : ℕ → ℝ) (sg : ℝ) (m d ℓ i : ℕ) : ℝ :=
  A i + sg * (G (ℓ * d + i) - (∑ v ∈ Finset.range m, G (v * d + i)) / (m : ℝ))

theorem xexpr_den (Ai : RE) (τ : State) (m d ℓ i : ℕ) (hm : τ.ptrs pm = m) (hd : τ.ptrs pd = d)
    (h1 : τ.ptrs pc1 = ℓ) (h2 : τ.ptrs pc2 = i) :
    (xexpr Ai).den τ ev0 = Ai.den τ ev0 + τ.regs rsg *
      (rd τ RG (ℓ * d + i) - (∑ v ∈ Finset.range m, rd τ RG (v * d + i)) / (m : ℝ)) := by
  simp [xexpr, RE.den, NE.den, ix, hm, hd, h1, h2, rd, cons]

theorem rd_fill2_off (σ : State) (j O S : ℕ) (v : ℕ → ℕ → ℝ) (N₂ N₁ : ℕ) (hS : N₂ ≤ S)
    (a c : ℕ) (ha : a < N₁) (hc : c < N₂) :
    rd { σ with mem := fillR2 σ.mem (fun a c => cell (σ.ptrs PB) j (O + a * S + c)) v N₂ N₁ } j
      (O + a * S + c) = v a c := by
  have hinj : ∀ a < N₁, ∀ c < N₂, ∀ a' < N₁, ∀ c' < N₂,
      O + a * S + c = O + a' * S + c' → a = a' ∧ c = c' := by
    intro a ha c hc a' ha' c' hc' h
    have := ix_inj hS a ha c hc a' ha' c' hc' (by omega)
    exact this
  exact rd_fillR2_same σ j (fun a c => O + a * S + c) v N₂ N₁ hinj a c ha hc

/-- The views fill. -/
theorem xfill_den (E : Env) (Ai : RE) (σ : State) (m d : ℕ) (hB : σ.ptrs PB < 0)
    (hm : σ.ptrs pm = m) (hd : σ.ptrs pd = d) (h10 : σ.ptrs pc1 = 0) (h20 : σ.ptrs pc2 = 0)
    (hok : Ai.ok 0) (hrd : Ai.NoRd RX) :
    ∃ mem' : ℤ → ℝ, (xfill Ai).den E σ = { σ with mem := mem' } ∧
      (∀ z : ℤ, 0 ≤ z → mem' z = σ.mem z) ∧
      (∀ j < RR, j ≠ RX → ∀ i, mem' (cell (σ.ptrs PB) j i) = rd σ j i) ∧
      (∀ ℓ < m, ∀ i < d, mem' (cell (σ.ptrs PB) RX (ℓ * d + i)) =
        Ai.den { σ with ptrs := Function.update (Function.update σ.ptrs pc1 ℓ) pc2 i } ev0 +
          σ.regs rsg * (rd σ RG (ℓ * d + i) - (∑ v ∈ Finset.range m, rd σ RG (v * d + i)) / (m : ℝ))) := by
  have hf := HS.den_fill2' E pc1 pc2 RX (.var pm) (.var pd) (.lit 0) (.var pd) (xexpr Ai) σ
    (by decide) (by decide) (by decide) h10 h20 trivial trivial (by simp [NE.NoVar])
    (by simp [NE.NoVar]) (by simp [NE.NoVar]) (by decide)
    (by simp [xexpr, ix, RE.ok, NE.ok, hok, RR]) (by simp [xexpr, ix, RE.NoRd, hrd]) hB
  have hmd : (σ.ptrs pm).toNat = m := by rw [hm]; simp
  have hdd : (σ.ptrs pd).toNat = d := by rw [hd]; simp
  set mem' := fillR2 σ.mem (fun a c => cell (σ.ptrs PB) RX (0 + a * d + c))
    (fun a c => (xexpr Ai).den
      { σ with ptrs := Function.update (Function.update σ.ptrs pc1 a) pc2 c } ev0) d m with hmem'
  refine ⟨mem', ?_, ?_, ?_, ?_⟩
  · exact hf.trans (by simp only [NE.den, hmd, hdd, hmem'])
  · intro z hz; exact mem_fillR2_cell σ RX hB _ _ d m z hz
  · intro j hj hjX i
    have := rd_fillR2_other σ RX j (by decide) hj (Ne.symm hjX) (fun a c => 0 + a * d + c)
      (fun a c => (xexpr Ai).den
        { σ with ptrs := Function.update (Function.update σ.ptrs pc1 a) pc2 c } ev0) d m i
    rw [hmem']
    simpa [rd] using this
  · intro ℓ hℓ i hi
    have := rd_fill2_off σ RX 0 d (fun a c => (xexpr Ai).den
        { σ with ptrs := Function.update (Function.update σ.ptrs pc1 a) pc2 c } ev0) d m le_rfl
        ℓ i hℓ hi
    simp only [rd, zero_add] at this
    rw [hmem']
    simp only [zero_add]
    rw [this]
    rw [xexpr_den Ai _ m d ℓ i (by simp [Function.update_apply, hm])
      (by simp [Function.update_apply, hd]) (by simp [Function.update_apply])
      (by simp)]
    simp [rd, Function.update_apply, PB]

/-! ### The estimator chain: model -/

/-- `ŷ_l` on the views `x_{o D + l'}`, `l' < l` (entries `a < r_l`). -/
def yV (cellR X : ℕ → ℝ) (d k N o D : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | l + 1 => fun a => ∑ c ∈ Finset.range (gRows cellR k N l), ∑ i ∈ Finset.range d,
      cellR (l * (1 + k * N) + 1 + a * N + (c * d + i)) * yV cellR X d k N o D l c *
        X ((o * D + l) * d + i)

theorem yexpr_den (o : ℕ) (τ : State) (d k N D rp l a : ℕ) (hd : τ.ptrs pd = d)
    (hk : τ.ptrs pk = k) (hN : τ.ptrs pN = N) (hD : τ.ptrs pD = D) (hrp : τ.ptrs pyr = rp)
    (hl : τ.ptrs pyl = l) (ha : τ.ptrs pc1 = a) :
    (yexpr o).den τ ev0 = ∑ c ∈ Finset.range rp, ∑ i ∈ Finset.range d,
      τ.mem ((l * (1 + k * N) + 1 + a * N + (c * d + i) : ℕ) : ℤ) * rd τ RYP c *
        rd τ RX ((o * D + l) * d + i) := by
  simp [yexpr, RE.den, NE.den, ucell, blk, xv, ix, hd, hk, hN, hD, hrp, hl, ha, rd, cons]

/-- The chain invariant after `c` steps (`σ` is the state at the chain's entry). -/
structure YInv (σ : State) (o d k N D c : ℕ) (τ : State) : Prop where
  rows : τ.ptrs pyr = gRows (fun z : ℕ => σ.mem z) k N c
  vec : ∀ a < gRows (fun z : ℕ => σ.mem z) k N c,
    rd τ RYP a = yV (fun z : ℕ => σ.mem z) (rd σ RX) d k N o D c a
  pB : τ.ptrs PB = σ.ptrs PB
  pd' : τ.ptrs pd = d
  pk' : τ.ptrs pk = k
  pN' : τ.ptrs pN = N
  pD' : τ.ptrs pD = D
  c1 : τ.ptrs pc1 = 0
  X : ∀ i, rd τ RX i = rd σ RX i
  cells : ∀ z : ℤ, 0 ≤ z → τ.mem z = σ.mem z

theorem ychainBody_step (E : Env) (o : ℕ) (σ τ : State) (d k N D c : ℕ) (hB : σ.ptrs PB < 0)
    (hI : YInv σ o d k N D c τ) (hl : τ.ptrs pyl = c) :
    YInv σ o d k N D (c + 1) ((ychainBody o).den E τ) ∧ ((ychainBody o).den E τ).ptrs pyl = c := by
  set cellR : ℕ → ℝ := fun z : ℕ => σ.mem z with hcellR
  set X : ℕ → ℝ := rd σ RX with hX
  set RN := gRows cellR k N (c + 1) with hRN
  have hBτ : τ.ptrs PB < 0 := by rw [hI.pB]; exact hB
  set v1 : ℤ := (⌈(RE.cel (blk (.var pyl))).den τ ev0⌉₊ : ℤ) with hv1
  set τ1 : State := { τ with ptrs := Function.update τ.ptrs pyn v1 } with hτ1
  have hRN1 : τ1.ptrs pyn = RN := by
    simp only [hτ1, Function.update_self, hRN, gRows, hv1]
    simp only [RE.den, blk, NE.den]
    rw [hl, hI.pk', hI.pN', hI.cells _ (by positivity)]
    simp [hcellR]
  have h1p : ∀ q, q ≠ pyn → τ1.ptrs q = τ.ptrs q := fun q hq => by
    simp [hτ1, Function.update_of_ne hq]
  have hRN' : (τ1.ptrs pyn).toNat = RN := by rw [hRN1]; simp
  -- the new vector
  have hf2 := HS.den_fill1' E pc1 RYC (.var pyn) (.lit 0) (yexpr o) τ1 (by decide)
    (by rw [h1p _ (by decide)]; exact hI.c1) trivial (by decide)
    (by simp [yexpr, ucell, blk, xv, ix, RE.ok, NE.ok, RR]) (by simp [yexpr, ucell, blk, xv, ix, RE.NoRd])
    (by rw [h1p _ (by decide)]; exact hBτ)
  set τ2 := (HS.loop pc1 (.var pyn) (HS.aset RYC (.add (.lit 0) (.var pc1)) (yexpr o))).den E τ1
    with hτ2
  set m2 := fillR τ1.mem (fun a => cell (τ1.ptrs PB) RYC (0 + a))
    (fun a => (yexpr o).den { τ1 with ptrs := Function.update τ1.ptrs pc1 a } ev0) RN with hm2
  have hfill2 : τ2 = { τ1 with mem := m2 } := by
    rw [hτ2]; refine hf2.trans ?_; simp only [NE.den, hRN', hm2]
  have hval2 : ∀ a < RN, rd τ2 RYC a = yV cellR X d k N o D (c + 1) a := by
    intro a ha
    have e0 := rd_fillR_same τ1 RYC (fun a => 0 + a)
      (fun a => (yexpr o).den { τ1 with ptrs := Function.update τ1.ptrs pc1 a } ev0) RN
      (fun a _ b _ h => by omega) a ha
    simp only [zero_add] at e0
    rw [hfill2, hm2]
    simp only [zero_add]
    rw [e0]
    set τ1' : State := { τ1 with ptrs := Function.update τ1.ptrs pc1 a } with hτ1'
    have hp' : ∀ q, q ≠ pc1 → q ≠ pyn → τ1'.ptrs q = τ.ptrs q := fun q h1 h2 => by
      simp only [hτ1']; rw [Function.update_of_ne h1, h1p q h2]
    rw [yexpr_den o τ1' d k N D (gRows cellR k N c) c a
      (by rw [hp' _ (by decide) (by decide)]; exact hI.pd')
      (by rw [hp' _ (by decide) (by decide)]; exact hI.pk')
      (by rw [hp' _ (by decide) (by decide)]; exact hI.pN')
      (by rw [hp' _ (by decide) (by decide)]; exact hI.pD')
      (by rw [hp' _ (by decide) (by decide)]; exact hI.rows)
      (by rw [hp' _ (by decide) (by decide)]; exact hl) (by simp [hτ1'])]
    have hrd' : ∀ j i, rd τ1' j i = rd τ j i := fun j i => by
      simp only [rd, hτ1']
      rw [Function.update_of_ne (by decide), h1p PB (by decide)]
    simp only [yV]
    refine Finset.sum_congr rfl fun c₁ hc₁ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mem_range] at hc₁
    rw [hrd', hrd', hI.vec c₁ hc₁, hI.X]
    have : τ1'.mem ((c * (1 + k * N) + 1 + a * N + (c₁ * d + i) : ℕ) : ℤ) =
        cellR (c * (1 + k * N) + 1 + a * N + (c₁ * d + i)) :=
      hI.cells _ (by positivity)
    rw [this]
  -- the copy
  have h2p : τ2.ptrs = τ1.ptrs := by rw [hfill2]
  have h2r : τ2.regs = τ1.regs := by rw [hfill2]
  have hf3 := HS.den_fill1' E pc1 RYP (.var pyn) (.lit 0) (.arr RYC (.var pc1)) τ2 (by decide)
    (by rw [h2p, h1p _ (by decide)]; exact hI.c1) trivial (by decide)
    (by simp [RE.ok, NE.ok, RR]) (by simp [RE.NoRd])
    (by rw [h2p, h1p _ (by decide)]; exact hBτ)
  set τ3 := (HS.loop pc1 (.var pyn) (HS.aset RYP (.add (.lit 0) (.var pc1))
    (.arr RYC (.var pc1)))).den E τ2 with hτ3
  have hRN2 : (τ2.ptrs pyn).toNat = RN := by rw [h2p]; exact hRN'
  set m3 := fillR τ2.mem (fun a => cell (τ2.ptrs PB) RYP (0 + a))
    (fun a => (RE.arr RYC (.var pc1)).den { τ2 with ptrs := Function.update τ2.ptrs pc1 a } ev0)
    RN with hm3
  have hfill3 : τ3 = { τ2 with mem := m3 } := by
    rw [hτ3]; refine hf3.trans ?_; simp only [NE.den, hRN2, hm3]
  have hval3 : ∀ a < RN, rd τ3 RYP a = yV cellR X d k N o D (c + 1) a := by
    intro a ha
    have e0 := rd_fillR_same τ2 RYP (fun a => 0 + a)
      (fun a => (RE.arr RYC (.var pc1)).den { τ2 with ptrs := Function.update τ2.ptrs pc1 a } ev0)
      RN (fun a _ b _ h => by omega) a ha
    simp only [zero_add] at e0
    rw [hfill3, hm3]
    simp only [zero_add]
    rw [e0, ← hval2 a ha]
    simp only [RE.den, NE.den, rd]
    simp [Function.update_apply, PB]
  set τ4 : State := { τ3 with ptrs := Function.update τ3.ptrs pyr ((τ3.ptrs pyn).toNat : ℤ) }
    with hτ4
  have hbody : (ychainBody o).den E τ = τ4 := rfl
  have h3p : τ3.ptrs = τ1.ptrs := by rw [hfill3, h2p]
  have h3r : τ3.regs = τ.regs := by rw [hfill3, h2r]
  have h4p : ∀ q, q ≠ pyr → q ≠ pyn → τ4.ptrs q = τ.ptrs q := fun q h1 h2 => by
    simp only [hτ4]; rw [Function.update_of_ne h1, h3p, h1p q h2]
  have h4X : ∀ i, rd τ4 RX i = rd τ RX i := fun i => by
    have e1 : rd τ4 RX i = rd τ3 RX i := by
      simp only [rd, hτ4]; rw [Function.update_of_ne (by decide)]
    rw [e1, hfill3, hm3]
    have := rd_fillR_other τ2 RYP RX (by decide) (by decide) (by decide) (fun a => 0 + a)
      (fun a => (RE.arr RYC (.var pc1)).den { τ2 with ptrs := Function.update τ2.ptrs pc1 a } ev0)
      RN i
    rw [this, hfill2, hm2]
    have := rd_fillR_other τ1 RYC RX (by decide) (by decide) (by decide) (fun a => 0 + a)
      (fun a => (yexpr o).den { τ1 with ptrs := Function.update τ1.ptrs pc1 a } ev0) RN i
    rw [this]
    simp only [rd, h1p PB (by decide)]
    rfl
  have h4c : ∀ z : ℤ, 0 ≤ z → τ4.mem z = τ.mem z := fun z hz => by
    show τ3.mem z = τ.mem z
    rw [hfill3, hm3]
    show fillR τ2.mem _ _ RN z = τ.mem z
    rw [mem_fillR_cell τ2 RYP (by rw [h2p, h1p _ (by decide)]; exact hBτ) _ _ RN z hz, hfill2, hm2]
    show fillR τ1.mem _ _ RN z = τ.mem z
    rw [mem_fillR_cell τ1 RYC (by rw [h1p _ (by decide)]; exact hBτ) _ _ RN z hz]
  rw [hbody]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [hτ4, Function.update_self]; rw [h3p, hRN1, Int.toNat_natCast]
  · intro a ha
    have e1 : rd τ4 RYP a = rd τ3 RYP a := by
      simp only [rd, hτ4]; rw [Function.update_of_ne (by decide)]
    rw [e1]; exact hval3 a ha
  · rw [h4p _ (by decide) (by decide)]; exact hI.pB
  · rw [h4p _ (by decide) (by decide)]; exact hI.pd'
  · rw [h4p _ (by decide) (by decide)]; exact hI.pk'
  · rw [h4p _ (by decide) (by decide)]; exact hI.pN'
  · rw [h4p _ (by decide) (by decide)]; exact hI.pD'
  · rw [h4p _ (by decide) (by decide)]; exact hI.c1
  · intro i; rw [h4X]; exact hI.X i
  · intro z hz; rw [h4c z hz]; exact hI.cells z hz
  · rw [h4p _ (by decide) (by decide)]; exact hl


theorem YInv.upd_ptr {σ τ : State} {o d k N D c : ℕ} (h : YInv σ o d k N D c τ) (p : ℕ) (v : ℤ)
    (hp : p ≠ pyr ∧ p ≠ PB ∧ p ≠ pd ∧ p ≠ pk ∧ p ≠ pN ∧ p ≠ pD ∧ p ≠ pc1) :
    YInv σ o d k N D c { τ with ptrs := Function.update τ.ptrs p v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.cells⟩
  · simp only; rw [Function.update_of_ne (Ne.symm h1)]; exact h.rows
  · intro a ha; rw [rd_ptrs_upd τ p v h2]; exact h.vec a ha
  · simp only; rw [Function.update_of_ne (Ne.symm h2)]; exact h.pB
  · simp only; rw [Function.update_of_ne (Ne.symm h3)]; exact h.pd'
  · simp only; rw [Function.update_of_ne (Ne.symm h4)]; exact h.pk'
  · simp only; rw [Function.update_of_ne (Ne.symm h5)]; exact h.pN'
  · simp only; rw [Function.update_of_ne (Ne.symm h6)]; exact h.pD'
  · simp only; rw [Function.update_of_ne (Ne.symm h7)]; exact h.c1
  · intro i; rw [rd_ptrs_upd τ p v h2]; exact h.X i

/-- The estimator chain writes `ŷ_H ⊗ x_{o D + H}` at `t N + c d + i` of region `Z`. -/
theorem ychain_den (E : Env) (o Z : ℕ) (σ : State) (d k N D H t : ℕ) (hB : σ.ptrs PB < 0)
    (hd : σ.ptrs pd = d) (hk : σ.ptrs pk = k) (hN : σ.ptrs pN = N) (hD : σ.ptrs pD = D)
    (hH : σ.ptrs pH = H) (ht : σ.ptrs pt = t)
    (hyl : σ.ptrs pyl = 0) (h10 : σ.ptrs pc1 = 0) (h20 : σ.ptrs pc2 = 0)
    (hZ : Z < RR) (hZ1 : Z ≠ RYP) (hZ2 : Z ≠ RYC) (hZ3 : Z ≠ RX) :
    (∀ a < gRows (fun z : ℕ => σ.mem z) k N H, ∀ i < d,
      rd ((ychain o Z).den E σ) Z (t * N + a * d + i) =
        yV (fun z : ℕ => σ.mem z) (rd σ RX) d k N o D H a * rd σ RX ((o * D + H) * d + i)) ∧
    (∀ j, (∀ a < gRows (fun z : ℕ => σ.mem z) k N H, ∀ c < d, j ≠ t * N + a * d + c) →
      rd ((ychain o Z).den E σ) Z j = rd σ Z j) := by
  set σ1 := (HS.pset pyr (.lit 1)).den E ((HS.aset RYP (.lit 0) (.lit 1)).den E σ) with hσ1
  have hσ1p : σ1.ptrs = Function.update σ.ptrs pyr 1 := by simp [hσ1, HS.den, NE.den]
  have hσ1m : σ1.mem = Function.update σ.mem (cell (σ.ptrs PB) RYP 0) 1 := by
    simp [hσ1, HS.den, RE.den, NE.den]
  have hHσ : (NE.var pH).den σ1 ev0 = H := by simp [NE.den, hσ1p, Function.update_apply, hH]
  have h0 : YInv σ o d k N D 0 { σ1 with ptrs := Function.update σ1.ptrs pyl 0 } ∧
      ({ σ1 with ptrs := Function.update σ1.ptrs pyl 0 } : State).ptrs pyl = 0 := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp⟩
    · simp [hσ1p, gRows]
    · intro a ha
      simp only [gRows, Nat.lt_one_iff] at ha
      subst ha
      simp [rd, hσ1p, hσ1m, Function.update_apply, PB, yV]
    · simp [hσ1p, Function.update_apply, PB]
    · simp [hσ1p, Function.update_apply, hd]
    · simp [hσ1p, Function.update_apply, hk]
    · simp [hσ1p, Function.update_apply, hN]
    · simp [hσ1p, Function.update_apply, hD]
    · simp [hσ1p, Function.update_apply, h10]
    · intro i
      have e1 : (Function.update (Function.update σ.ptrs pyr 1) pyl 0) PB = σ.ptrs PB := by
        simp [Function.update_apply, PB]
      simp only [rd, hσ1p, hσ1m, e1]
      rw [Function.update_of_ne]
      intro h
      have := cell_inj' h
      simp [RR] at this
      omega
    · intro z hz
      simp only [hσ1m]
      rw [Function.update_of_ne]
      have := cell_le (σ.ptrs PB) RYP 0
      omega
  have hinv := loopIt_inv ((ychainBody o).den E) pyl σ1
    (fun c τ => YInv σ o d k N D c τ ∧ τ.ptrs pyl = c) H h0 (fun c _ τ hτ => by
      obtain ⟨h1, h2⟩ := ychainBody_step E o σ τ d k N D c hB hτ.1 hτ.2
      refine ⟨h1.upd_ptr pyl _ (by decide), ?_⟩
      simp [HS.loopStep, h2]) H le_rfl
  set σ2 := HS.loopEnd ((ychainBody o).den E) pyl H σ1 with hσ2
  have hI2 : YInv σ o d k N D H σ2 := hinv.1.upd_ptr pyl 0 (by decide)
  have hσ2' : (HS.loop pyl (.var pH) (ychainBody o)).den E σ1 = σ2 := by
    show HS.loopEnd _ pyl ((NE.var pH).den σ1 ev0) σ1 = σ2
    rw [hHσ]
  -- frame of the loop on the pointers used by the z fill
  have hσ2pt : σ2.ptrs pt = t ∧ σ2.ptrs pH = H ∧ σ2.ptrs pc2 = 0 := by
    have hpw : ∀ q, q ≠ pyl → q ≠ pyr → q ≠ pyn → q ≠ pc1 → σ2.ptrs q = σ.ptrs q := by
      intro q h1 h2 h3 h4
      simp only [pyl, pyr, pyn, pc1] at h1 h2 h3 h4
      rw [← hσ2']
      rw [pw_den E _ q (by simp [ychainBody, seqs, HS.PW]; omega)]
      simp [hσ1p, Function.update_apply, h2]
    exact ⟨by rw [hpw _ (by decide) (by decide) (by decide) (by decide)]; exact ht,
      by rw [hpw _ (by decide) (by decide) (by decide) (by decide)]; exact hH,
      by rw [hpw _ (by decide) (by decide) (by decide) (by decide)]; exact h20⟩
  have hB2 : σ2.ptrs PB < 0 := by rw [hI2.pB]; exact hB
  have hf := HS.den_fill2' E pc1 pc2 Z (.var pyr) (.var pd) (.mul (.var pt) (.var pN)) (.var pd)
    (zexpr o) σ2 (by decide) (by decide) (by decide) hI2.c1 hσ2pt.2.2
    (by simp [NE.NoVar]) (by simp [NE.NoVar]) (by simp [NE.NoVar]) (by simp [NE.NoVar])
    (by simp [NE.NoVar]) hZ (by simp [zexpr, xv, ix, RE.ok, NE.ok, RR])
    (by simp only [RYP, RX] at hZ1 hZ3; simp [zexpr, xv, ix, RE.NoRd]; omega) hB2
  have hfin : (ychain o Z).den E σ = (HS.loop pc1 (.var pyr) (HS.loop pc2 (.var pd)
      (HS.aset Z (.add (.add (.mul (.var pt) (.var pN)) (.mul (.var pc1) (.var pd))) (.var pc2))
        (zexpr o)))).den E σ2 := by
    show (HS.loop pc1 (.var pyr) _).den E
      ((HS.loop pyl (.var pH) (ychainBody o)).den E σ1) = _
    rw [hσ2']
  have hrows2 : (σ2.ptrs pyr).toNat = gRows (fun z : ℕ => σ.mem z) k N H := by rw [hI2.rows]; simp
  have hd2 : (σ2.ptrs pd).toNat = d := by rw [hI2.pd']; simp
  have hO : (NE.mul (.var pt) (.var pN)).den σ2 ev0 = t * N := by
    simp [NE.den, hσ2pt.1, hI2.pN']
  simp only [NE.den] at hO
  refine ⟨fun a ha i hi => ?_, fun j hj => ?_⟩
  swap
  · rw [hfin, hf]
    simp only [NE.den, hrows2, hd2, hO]
    have e0 : fillR2 σ2.mem (fun a c => cell (σ2.ptrs PB) Z (t * N + a * d + c))
        (fun a c => (zexpr o).den
          { σ2 with ptrs := Function.update (Function.update σ2.ptrs pc1 a) pc2 c } ev0) d
        (gRows (fun z : ℕ => σ.mem z) k N H) (cell (σ2.ptrs PB) Z j) = σ2.mem (cell (σ2.ptrs PB) Z j) :=
      fillR2_other _ _ _ _ _ _ fun a ha c hc h => hj a ha c hc (cell_inj h)
    show fillR2 σ2.mem _ _ _ _ (cell (σ2.ptrs PB) Z j) = _
    rw [e0, hI2.pB]
    have hok1 : (HS.loop pyl (.var pH) (ychainBody o)).ok := by
      simp [ychainBody, seqs, yexpr, ucell, blk, xv, ix, HS.ok, HS.PW, RE.ok, NE.ok, RR]
    have hmw : (HS.loop pyl (.var pH) (ychainBody o)).MW Z := by
      simp only [RYP, RYC] at hZ1 hZ2
      simp [ychainBody, seqs, HS.MW]; omega
    have hpw : (HS.loop pyl (.var pH) (ychainBody o)).PW PB := by
      simp [ychainBody, seqs, HS.PW, PB]
    have hB1 : σ1.ptrs PB < 0 := by
      rw [hσ1p, Function.update_of_ne (by decide)]; exact hB
    have e1 := den_region E Z hZ _ hok1 hmw hpw σ1 hB1 j
    have e2 : σ1.ptrs PB = σ.ptrs PB := by rw [hσ1p, Function.update_of_ne (by decide)]
    rw [e2] at e1
    rw [← hσ2']
    simp only [rd]
    rw [e1, hσ1m, Function.update_of_ne]
    intro h
    have := cell_inj' h
    simp only [RYP, RR] at this hZ1 hZ
    omega
  rw [hfin, hf]
  simp only [NE.den, hrows2, hd2, hO]
  rw [rd_fill2_off σ2 Z (t * N) d _ d _ le_rfl a i ha hi]
  simp only [zexpr, xv, ix, RE.den, NE.den]
  have e1 : ∀ j i', rd { σ2 with ptrs := Function.update (Function.update σ2.ptrs pc1 a) pc2 i } j i'
      = rd σ2 j i' := fun j i' => by
    simp [rd, Function.update_apply, PB]
  simp only [Function.update_apply]
  simp [hσ2pt.2.1, hI2.pD', hI2.pd', PB]
  have e2 : σ2.mem (cell (σ2.ptrs 499) 4 a) =
      yV (fun z : ℕ => σ.mem z) (rd σ RX) d k N o D H a := hI2.vec a ha
  have e3 : σ2.mem (cell (σ2.ptrs 499) 1 ((o * D + H) * d + i)) = rd σ RX ((o * D + H) * d + i) :=
    hI2.X _
  rw [e2, e3]


/-! ### Congruence: the models read only the description blocks and the relevant views -/

theorem gRows_congr {cellR cellR' : ℕ → ℝ} {k N H : ℕ}
    (hc : ∀ z < H * (1 + k * N), cellR z = cellR' z) :
    ∀ l ≤ H, gRows cellR k N l = gRows cellR' k N l := by
  intro l hl
  cases l with
  | zero => rfl
  | succ l =>
    simp only [gRows]
    rw [hc]
    have : l * (1 + k * N) < (l + 1) * (1 + k * N) := by nlinarith
    calc l * (1 + k * N) < (l + 1) * (1 + k * N) := this
      _ ≤ H * (1 + k * N) := Nat.mul_le_mul_right _ hl

theorem blk_idx_lt {k d N l a c i : ℕ} (hN : N = k * d) (ha : a < k) (hc : c < k) (hi : i < d) :
    l * (1 + k * N) + 1 + a * N + (c * d + i) < (l + 1) * (1 + k * N) := by
  have h1 : c * d + i < N := by
    rw [hN]; calc c * d + i < c * d + d := by omega
      _ = (c + 1) * d := by ring
      _ ≤ k * d := Nat.mul_le_mul_right _ hc
  have h2 : a * N + N ≤ k * N := by
    calc a * N + N = (a + 1) * N := by ring
      _ ≤ k * N := Nat.mul_le_mul_right _ ha
  nlinarith

theorem gC_congr {cellR cellR' X X' : ℕ → ℝ} {d k N : ℕ} {s2 : ℝ} {H : ℕ} (hN : N = k * d)
    (hrows : ∀ l ≤ H, gRows cellR k N l ≤ k)
    (hc : ∀ z < H * (1 + k * N), cellR z = cellR' z) (hX : ∀ j < H * d, X j = X' j) :
    ∀ l ≤ H, ∀ a < k, ∀ a' < k,
      gC cellR X d k N s2 l a a' = gC cellR' X' d k N s2 l a a' := by
  intro l
  induction l with
  | zero => intro _ _ _ _ _; rfl
  | succ l ih =>
    intro hl a ha a' ha'
    simp only [gC]
    rw [← gRows_congr hc l (by omega)]
    refine Finset.sum_congr rfl fun c hc' => Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl fun c' hc'' => Finset.sum_congr rfl fun i' hi' => ?_
    rw [Finset.mem_range] at hc' hi hc'' hi'
    have hr := hrows l (by omega)
    have hb : (l + 1) * (1 + k * N) ≤ H * (1 + k * N) := Nat.mul_le_mul_right _ hl
    rw [hc _ (lt_of_lt_of_le (blk_idx_lt hN ha (by omega) hi) hb),
      hc _ (lt_of_lt_of_le (blk_idx_lt hN ha' (by omega) hi') hb),
      ih (by omega) c (by omega) c' (by omega)]
    have hx : ∀ i < d, l * d + i < H * d := fun i hi => by
      have := Nat.mul_le_mul_right d hl
      nlinarith
    rw [hX _ (hx i hi), hX _ (hx i' hi')]

theorem gP_congr {cellR cellR' X X' : ℕ → ℝ} {d k N : ℕ} {s2 : ℝ} {H : ℕ} (hN : N = k * d)
    (hrows : ∀ l ≤ H, gRows cellR k N l ≤ k)
    (hc : ∀ z < H * (1 + k * N), cellR z = cellR' z) (hX : ∀ j < (H + 1) * d, X j = X' j) :
    ∀ l ≤ H, gP cellR X d k N s2 l = gP cellR' X' d k N s2 l := by
  intro l hl
  have hX' : ∀ j < H * d, X j = X' j := fun j hj => hX j (by nlinarith)
  simp only [gP]
  rw [← gRows_congr hc l hl]
  congr 1
  · exact Finset.sum_congr rfl fun a ha => by
      rw [Finset.mem_range] at ha
      exact gC_congr hN hrows hc hX' l hl a (lt_of_lt_of_le ha (hrows l hl)) a
        (lt_of_lt_of_le ha (hrows l hl))
  · congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [Finset.mem_range] at hi
      have : l * d + i < (H + 1) * d := by nlinarith
      rw [hX _ this]

theorem gAL_congr {cellR cellR' X X' : ℕ → ℝ} {d k N : ℕ} {s2 T : ℝ} {H : ℕ} (hN : N = k * d)
    (hrows : ∀ l ≤ H, gRows cellR k N l ≤ k)
    (hc : ∀ z < H * (1 + k * N), cellR z = cellR' z) (hX : ∀ j < (H + 1) * d, X j = X' j) :
    ∀ l ≤ H + 1, gAL cellR X d k N s2 T l = gAL cellR' X' d k N s2 T l := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hl
    simp only [gAL]
    rw [gP_congr hN hrows hc hX l (by omega), ih (by omega)]

theorem gLEV_congr {cellR cellR' X X' : ℕ → ℝ} {d k N : ℕ} {s2 T : ℝ} {H : ℕ} (hN : N = k * d)
    (hrows : ∀ l ≤ H, gRows cellR k N l ≤ k)
    (hc : ∀ z < H * (1 + k * N), cellR z = cellR' z) (hX : ∀ j < (H + 1) * d, X j = X' j) :
    ∀ l ≤ H + 1, gLEV cellR X d k N s2 T l = gLEV cellR' X' d k N s2 T l := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hl
    simp only [gLEV]
    rw [ih (by omega), gAL_congr hN hrows hc hX (l + 1) hl]

theorem yV_congr {cellR cellR' X X' : ℕ → ℝ} {d k N o D : ℕ} {H : ℕ} (hN : N = k * d)
    (hrows : ∀ l ≤ H, gRows cellR k N l ≤ k)
    (hc : ∀ z < H * (1 + k * N), cellR z = cellR' z)
    (hX : ∀ l < H, ∀ i < d, X ((o * D + l) * d + i) = X' ((o * D + l) * d + i)) :
    ∀ l ≤ H, ∀ a < k, yV cellR X d k N o D l a = yV cellR' X' d k N o D l a := by
  intro l
  induction l with
  | zero => intro _ _ _; rfl
  | succ l ih =>
    intro hl a ha
    simp only [yV]
    rw [← gRows_congr hc l (by omega)]
    refine Finset.sum_congr rfl fun c hc' => Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hc' hi
    have hr := hrows l (by omega)
    have hb : (l + 1) * (1 + k * N) ≤ H * (1 + k * N) := Nat.mul_le_mul_right _ hl
    rw [hc _ (lt_of_lt_of_le (blk_idx_lt hN ha (by omega) hi) hb),
      ih (by omega) c (by omega), hX l (by omega) i hi]

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem3` -/

section

/-!
# Semantics of the program pieces, part 3: one sample
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS


/-! ### Helpers -/

/-- The views as a function of the flat index `ℓ d + i`. -/
def vX (A G : ℕ → ℝ) (sg : ℝ) (m d : ℕ) (j : ℕ) : ℝ := xview A G sg m d (j / d) (j % d)

theorem vX_idx (A G : ℕ → ℝ) (sg : ℝ) (m d ℓ i : ℕ) (hi : i < d) :
    vX A G sg m d (ℓ * d + i) = xview A G sg m d ℓ i := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hi
  have e1 : (ℓ * d + i) / d = ℓ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi, zero_add]
  have e2 : (ℓ * d + i) % d = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  simp only [vX, e1, e2]

/-- The answer of the current call to channel `0` (the input block is read at `pOA`). -/
def oAns (E : Env) (τ : State) : ℕ → ℝ :=
  (E.chan 0).answer (τ.calls 0)
    (fun i => if i < (E.chan 0).inDim then τ.mem (τ.ptrs pOA + i) else 0)

theorem rd_den_region (E : Env) (s : HS) (j : ℕ) (hj : j < RR) (hok : s.ok) (hmw : s.MW j)
    (hpw : s.PW PB) (σ : State) (hB : σ.ptrs PB < 0) (i : ℕ) : rd (s.den E σ) j i = rd σ j i := by
  simp only [rd, pw_den E s PB hpw σ]
  exact den_region E j hj s hok hmw hpw σ hB i

theorem rd_upd_cell (τ : State) (j i : ℕ) (v : ℝ) (j' i' : ℕ) (hj : j < RR) (hj' : j' < RR) :
    rd { τ with mem := Function.update τ.mem (cell (τ.ptrs PB) j i) v } j' i' =
      if j' = j ∧ i' = i then v else rd τ j' i' := by
  simp only [rd]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [Function.update_of_ne]
    intro hc
    exact h (Stmt.cell_inj hj' hj hc)

theorem mem_upd_cell (τ : State) (j i : ℕ) (v : ℝ) (hB : τ.ptrs PB < 0) (z : ℤ) (hz : 0 ≤ z) :
    Function.update τ.mem (cell (τ.ptrs PB) j i) v z = τ.mem z := by
  rw [Function.update_of_ne]
  have := cell_le (τ.ptrs PB) j i
  omega

/-! ### One sample -/

theorem sampleBody_den (E : Env) (τ : State) (d k N D m H t OA : ℕ)
    (hB : τ.ptrs PB < 0) (hd : τ.ptrs pd = d) (hk : τ.ptrs pk = k) (hN : τ.ptrs pN = N)
    (hD : τ.ptrs pD = D) (hm : τ.ptrs pm = m) (hH : τ.ptrs pH = H) (ht : τ.ptrs pt = t)
    (hOA : τ.ptrs pOA = OA) (h10 : τ.ptrs pc1 = 0) (h20 : τ.ptrs pc2 = 0) (hl0 : τ.ptrs pl = 0)
    (hyl : τ.ptrs pyl = 0) (hNkd : N = k * d) (hm3 : m = 3 * D) (hHD : H < D)
    (hOAb : (H + 1) * (1 + k * N) ≤ OA)
    (hrows : ∀ l ≤ H + 1, gRows (fun z : ℕ => τ.mem z) k N l ≤ k)
    (hout : d ≤ (E.chan 0).outDim) :
    rd (sampleBody.den E τ) RPS t = gAL (fun z : ℕ => τ.mem z)
        (vX (oAns E τ) (fun c => E.gtape (τ.gused + c)) (τ.regs rsg) m d) d k N
        (τ.regs rs2) (τ.regs rT) (H + 1) ∧
    (∀ c < gRows (fun z : ℕ => τ.mem z) k N H, ∀ i < d,
      rd (sampleBody.den E τ) RZ1 (t * N + c * d + i) =
        yV (fun z : ℕ => τ.mem z) (vX (oAns E τ) (fun c => E.gtape (τ.gused + c)) (τ.regs rsg) m d)
          d k N 1 D H c *
          vX (oAns E τ) (fun c => E.gtape (τ.gused + c)) (τ.regs rsg) m d ((1 * D + H) * d + i)) ∧
    (∀ c < gRows (fun z : ℕ => τ.mem z) k N H, ∀ i < d,
      rd (sampleBody.den E τ) RZ2 (t * N + c * d + i) =
        yV (fun z : ℕ => τ.mem z) (vX (oAns E τ) (fun c => E.gtape (τ.gused + c)) (τ.regs rsg) m d)
          d k N 2 D H c *
          vX (oAns E τ) (fun c => E.gtape (τ.gused + c)) (τ.regs rsg) m d ((2 * D + H) * d + i)) ∧
    (∀ t', t' ≠ t → rd (sampleBody.den E τ) RPS t' = rd τ RPS t') ∧
    (∀ j, (j < t * N ∨ (t + 1) * N ≤ j) → rd (sampleBody.den E τ) RZ1 j = rd τ RZ1 j) ∧
    (∀ j, (j < t * N ∨ (t + 1) * N ≤ j) → rd (sampleBody.den E τ) RZ2 j = rd τ RZ2 j) ∧
    (∀ j < RR, j ≠ RG → j ≠ RX → j ≠ RCP → j ≠ RCC → j ≠ RPS → j ≠ RYP → j ≠ RYC → j ≠ RZ1 →
      j ≠ RZ2 → ∀ i, rd (sampleBody.den E τ) j i = rd τ j i) ∧
    (∀ z : ℤ, 0 ≤ z → z < OA → (sampleBody.den E τ).mem z = τ.mem z) ∧
    (∀ q, q ≠ pc1 → q ≠ pc2 → q ≠ pl → q ≠ pRP → q ≠ pRN → q ≠ pyl → q ≠ pyr → q ≠ pyn →
      (sampleBody.den E τ).ptrs q = τ.ptrs q) ∧
    (sampleBody.den E τ).ptrs pc1 = 0 ∧ (sampleBody.den E τ).ptrs pc2 = 0 ∧
    (sampleBody.den E τ).ptrs pl = 0 ∧ (sampleBody.den E τ).ptrs pyl = 0 ∧
    (∀ x, x ≠ rg → x ≠ rPV → x ≠ rAL → x ≠ rLEV → (sampleBody.den E τ).regs x = τ.regs x) ∧
    (sampleBody.den E τ).gused = τ.gused + m * d ∧
    (sampleBody.den E τ).calls = Function.update τ.calls 0 (τ.calls 0 + 1) := by
  set A := oAns E τ with hA
  set G : ℕ → ℝ := fun c => E.gtape (τ.gused + c) with hG
  set sg := τ.regs rsg with hsg
  set X := vX A G sg m d with hX
  set cellR : ℕ → ℝ := fun z : ℕ => τ.mem z with hcellR
  have hmD : H + 1 ≤ m := by omega
  -- step 1: the oracle call
  set τ1 := (HS.orc 0 pOA).den E τ with hτ1
  have h1p : τ1.ptrs = τ.ptrs := rfl
  have h1r : τ1.regs = τ.regs := rfl
  have h1g : τ1.gused = τ.gused := rfl
  have h1c : τ1.calls = Function.update τ.calls 0 (τ.calls 0 + 1) := rfl
  have h1m : ∀ z : ℤ, z < OA → τ1.mem z = τ.mem z := fun z hz => by
    show writeBlock _ _ _ _ z = _
    simp only [writeBlock, hOA]
    rw [if_neg (by omega)]
  have h1A : ∀ i < d, τ1.mem ((OA : ℤ) + i) = A i := fun i hi => by
    show writeBlock _ _ _ _ _ = _
    simp only [writeBlock, hOA]
    rw [if_pos (by constructor <;> omega)]
    simp [hA, oAns, hOA]
  have h1rd : ∀ j i, rd τ1 j i = rd τ j i := fun j i => by
    simp only [rd, h1p]; apply h1m; have := cell_le (τ.ptrs PB) j i; omega
  -- step 2: Gaussians
  obtain ⟨r2, hr2, hτ2⟩ := HS.den_gfill E pc1 RG rg (.mul (.var pm) (.var pd)) (.lit 0) τ1
    (by decide) (by rw [h1p]; exact h10) (by simp [NE.NoVar])
  set τ2 := gfill.den E τ1 with hτ2def
  have hmd : (NE.mul (.var pm) (.var pd)).den τ1 ev0 = m * d := by simp [NE.den, h1p, hm, hd]
  have hO0 : (NE.lit 0).den τ1 ev0 = 0 := rfl
  rw [hmd, hO0] at hτ2
  set mem2 := fillR τ1.mem (fun c => cell (τ1.ptrs PB) RG (0 + c)) (fun c => E.gtape (τ1.gused + c))
    (m * d) with hmem2
  have hτ2' : τ2 = { τ1 with regs := r2, mem := mem2, gused := τ1.gused + m * d } := hτ2
  have h2p : τ2.ptrs = τ.ptrs := by rw [hτ2']; rfl
  have h2r : ∀ y, y ≠ rg → τ2.regs y = τ.regs y := fun y hy => by rw [hτ2']; exact hr2 y hy
  have h2g : τ2.gused = τ.gused + m * d := by rw [hτ2']; rfl
  have h2c : τ2.calls = τ1.calls := by rw [hτ2']
  have h2m : ∀ z : ℤ, 0 ≤ z → τ2.mem z = τ1.mem z := fun z hz => by
    rw [hτ2']; exact mem_fillR_cell τ1 RG (by rw [h1p]; exact hB) _ _ _ z hz
  have h2G : ∀ c < m * d, rd τ2 RG c = G c := fun c hc => by
    have := rd_fillR_same τ1 RG (fun c => 0 + c) (fun c => E.gtape (τ1.gused + c)) (m * d)
      (fun a _ b _ h => by omega) c hc
    rw [hτ2']
    simp only [hmem2]
    simpa [rd, hG, h1g] using this
  have h2rd : ∀ j < RR, j ≠ RG → ∀ i, rd τ2 j i = rd τ1 j i := fun j hj hjG i => by
    rw [hτ2']
    have := rd_fillR_other τ1 RG j (by decide) hj (Ne.symm hjG) (fun c => 0 + c)
      (fun c => E.gtape (τ1.gused + c)) (m * d) i
    simp only [hmem2]
    simpa [rd] using this
  -- step 3: views
  obtain ⟨mem3, hτ3, h3m, h3o, h3X⟩ := xfill_den E (.cel (.add (.var pOA) (.var pc2))) τ2 m d
    (by rw [h2p]; exact hB) (by rw [h2p]; exact hm) (by rw [h2p]; exact hd)
    (by rw [h2p]; exact h10) (by rw [h2p]; exact h20) (by simp [RE.ok, NE.ok]) (by simp [RE.NoRd])
  set τ3 := (xfill (.cel (.add (.var pOA) (.var pc2)))).den E τ2 with hτ3def
  have h3p : τ3.ptrs = τ.ptrs := by rw [hτ3, h2p]
  have h3r : ∀ y, y ≠ rg → τ3.regs y = τ.regs y := fun y hy => by rw [hτ3]; exact h2r y hy
  have h3c : ∀ z : ℤ, 0 ≤ z → z < OA → τ3.mem z = τ.mem z := fun z hz hz' => by
    rw [hτ3]; show mem3 z = _; rw [h3m z hz, h2m z hz, h1m z hz']
  have h3rd : ∀ j < RR, j ≠ RX → ∀ i, rd τ3 j i = rd τ2 j i := fun j hj hjX i => by
    rw [hτ3]; show mem3 (cell (τ2.ptrs PB) j i) = _; exact h3o j hj hjX i
  have h3Xv : ∀ j < m * d, rd τ3 RX j = X j := by
    intro j hj
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hj
      · exact h
    have hj' : j = j / d * d + j % d := (Nat.div_add_mod' j d).symm
    have hℓ : j / d < m := by
      rw [Nat.div_lt_iff_lt_mul hd0]; exact hj
    have hi : j % d < d := Nat.mod_lt _ hd0
    rw [hj', hX, vX_idx _ _ _ _ _ _ _ hi]
    rw [hτ3]
    show mem3 (cell (τ2.ptrs PB) RX _) = _
    rw [h3X _ hℓ _ hi]
    have eA : (RE.cel (.add (.var pOA) (.var pc2))).den
        { τ2 with ptrs := Function.update (Function.update τ2.ptrs pc1 (j / d : ℕ)) pc2 (j % d : ℕ) } ev0
        = A (j % d) := by
      simp only [RE.den, NE.den]
      rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_self, h2p, hOA]
      simp only [Int.toNat_natCast]
      rw [show (((OA + j % d : ℕ)) : ℤ) = (OA : ℤ) + ((j % d : ℕ) : ℤ) by push_cast; ring]
      rw [h2m _ (by positivity), h1A _ hi]
    rw [eA, h2r rsg (by decide)]
    simp only [xview, hsg]
    have hsum : (∑ v ∈ Finset.range m, rd τ2 RG (v * d + j % d)) =
        ∑ v ∈ Finset.range m, G (v * d + j % d) := Finset.sum_congr rfl fun v hv => by
      rw [Finset.mem_range] at hv
      exact h2G _ (by
        calc v * d + j % d < v * d + d := by omega
          _ = (v + 1) * d := by ring
          _ ≤ m * d := Nat.mul_le_mul_right _ hv)
    rw [hsum, h2G _ (by
      calc j / d * d + j % d < j / d * d + d := by omega
        _ = (j / d + 1) * d := by ring
        _ ≤ m * d := Nat.mul_le_mul_right _ hℓ)]
  -- step 4: the gate
  have hc3 : ∀ z : ℕ, z < (H + 1) * (1 + k * N) → τ3.mem z = τ.mem z := fun z hz =>
    h3c z (by positivity) (by exact_mod_cast lt_of_lt_of_le hz hOAb)
  have hrows3 : ∀ l ≤ H + 1, gRows (fun z : ℕ => τ3.mem z) k N l ≤ k := by
    intro l hl
    rw [gRows_congr (cellR' := cellR) (H := H + 1) (fun z hz => hc3 z hz) l hl]
    exact hrows l hl
  have hHd3 : (NE.add (.var pH) (.lit 1)).den τ3 ev0 = H + 1 := by simp [NE.den, h3p, hH]
  obtain ⟨hG4, hl4⟩ := gate_den E (.add (.var pH) (.lit 1)) τ3 d k N (by rw [h3p]; exact hB)
    (by rw [h3p]; exact hd) (by rw [h3p]; exact hk) (by rw [h3p]; exact hN) (by rw [h3p]; exact hl0)
    (by rw [h3p]; exact h10) (by rw [h3p]; exact h20) (by simp [NE.NoVar])
    (by intro l hl; rw [hHd3] at hl; exact hrows3 l hl)
  rw [hHd3] at hG4
  set τ4 := (gate (.add (.var pH) (.lit 1))).den E τ3 with hτ4def
  have hB3 : τ3.ptrs PB < 0 := by rw [h3p]; exact hB
  have h4p : ∀ q, q ≠ pRP → q ≠ pRN → q ≠ pl → q ≠ pc1 → q ≠ pc2 → τ4.ptrs q = τ.ptrs q := by
    intro q h1 h2 h3 h4 h5
    simp only [pRP, pRN, pl, pc1, pc2] at h1 h2 h3 h4 h5
    rw [hτ4def, pw_den E _ q (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]; omega), h3p]
  have h4r : ∀ x, x ≠ rAL → x ≠ rLEV → x ≠ rPV → τ4.regs x = τ3.regs x := by
    intro x h1 h2 h3
    simp only [rAL, rLEV, rPV] at h1 h2 h3
    exact den_regs E x _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]; omega) τ3
  have h4g : τ4.gused = τ3.gused := den_gused E _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ3
  have h4c : τ4.calls = τ3.calls := den_calls E _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ3
  have h4rd : ∀ j < RR, j ≠ RCP → j ≠ RCC → ∀ i, rd τ4 j i = rd τ3 j i := by
    intro j hj h1 h2 i
    simp only [RCP, RCC] at h1 h2
    exact rd_den_region E _ j hj (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]; omega) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ3 hB3 i
  have hal : τ4.regs rAL = gAL cellR X d k N (τ.regs rs2) (τ.regs rT) (H + 1) := by
    rw [hG4.al, h3r rs2 (by decide), h3r rT (by decide)]
    exact gAL_congr hNkd (fun l hl => hrows3 l (by omega))
      (fun z hz => hc3 z (lt_of_lt_of_le hz (Nat.mul_le_mul_right _ (Nat.le_succ H))))
      (fun j hj => h3Xv j (lt_of_lt_of_le hj (Nat.mul_le_mul_right _ hmD))) (H + 1) le_rfl
  -- step 5: record the pass indicator
  set τ5 := (HS.aset RPS (.var pt) (.var rAL)).den E τ4 with hτ5def
  have ht4 : τ4.ptrs pt = t := by
    rw [h4p pt (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ht
  have hB4 : τ4.ptrs PB = τ.ptrs PB := by rw [hG4.pB, h3p]
  have hτ5 : τ5 = { τ4 with mem := Function.update τ4.mem (cell (τ4.ptrs PB) RPS t) (τ4.regs rAL) } := by
    simp [hτ5def, HS.den, NE.den, RE.den, ht4]
  have h5p : τ5.ptrs = τ4.ptrs := by rw [hτ5]
  have h5r : τ5.regs = τ4.regs := by rw [hτ5]
  have h5g : τ5.gused = τ4.gused := by rw [hτ5]
  have h5c : τ5.calls = τ4.calls := by rw [hτ5]
  have h5rd : ∀ j < RR, ∀ i, rd τ5 j i = if j = RPS ∧ i = t then τ4.regs rAL else rd τ4 j i :=
    fun j hj i => by rw [hτ5]; exact rd_upd_cell τ4 RPS t _ j i (by decide) hj
  have h5m : ∀ z : ℤ, 0 ≤ z → τ5.mem z = τ4.mem z := fun z hz => by
    rw [hτ5]; exact mem_upd_cell τ4 RPS t _ (by rw [hB4]; exact hB) z hz
  -- step 6: the first estimator chain
  have hB5 : τ5.ptrs PB = τ.ptrs PB := by rw [h5p, hB4]
  have hp5 : ∀ q, q ≠ pRP → q ≠ pRN → q ≠ pl → q ≠ pc1 → q ≠ pc2 → τ5.ptrs q = τ.ptrs q :=
    fun q h1 h2 h3 h4 h5 => by rw [h5p]; exact h4p q h1 h2 h3 h4 h5
  have hc5 : ∀ z : ℕ, z < (H + 1) * (1 + k * N) → τ5.mem z = τ.mem z := fun z hz => by
    rw [h5m _ (by positivity), hG4.cells _ (by positivity)]; exact hc3 z hz
  have hX5 : ∀ j, rd τ5 RX j = rd τ3 RX j := fun j => by
    rw [h5rd RX (by decide) j, if_neg (fun h => absurd h.1 (by decide)), hG4.X]
  obtain ⟨hv6, hf6⟩ := ychain_den E 1 RZ1 τ5 d k N D H t (by rw [hB5]; exact hB)
    (by rw [h5p]; exact hG4.pd') (by rw [h5p]; exact hG4.pk') (by rw [h5p]; exact hG4.pN')
    (by rw [hp5 pD (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD)
    (by rw [hp5 pH (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hH)
    (by rw [hp5 pt (by decide) (by decide) (by decide) (by decide) (by decide)]; exact ht)
    (by rw [hp5 pyl (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hyl)
    (by rw [h5p]; exact hG4.c1) (by rw [h5p]; exact hG4.c2) (by decide) (by decide) (by decide)
    (by decide)
  set τ6 := (ychain 1 RZ1).den E τ5 with hτ6def
  have hB5' : τ5.ptrs PB < 0 := by rw [hB5]; exact hB
  have h6p : ∀ q, q ≠ pyr → q ≠ pyn → q ≠ pyl → q ≠ pc1 → q ≠ pc2 → τ6.ptrs q = τ5.ptrs q := by
    intro q h1 h2 h3 h4 h5
    simp only [pyr, pyn, pyl, pc1, pc2] at h1 h2 h3 h4 h5
    exact pw_den E _ q (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]; omega) τ5
  have h6yl : τ6.ptrs pyl = 0 := den_ptrs_zero E pyl _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ5
    (by rw [hp5 pyl (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hyl)
  have h6c1 : τ6.ptrs pc1 = 0 := den_ptrs_zero E pc1 _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ5
    (by rw [h5p]; exact hG4.c1)
  have h6c2 : τ6.ptrs pc2 = 0 := den_ptrs_zero E pc2 _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ5
    (by rw [h5p]; exact hG4.c2)
  have h6m : ∀ z : ℤ, 0 ≤ z → τ6.mem z = τ5.mem z :=
    den_cells E _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ5 hB5'
  have h6rd : ∀ j < RR, j ≠ RYP → j ≠ RYC → j ≠ RZ1 → ∀ i, rd τ6 j i = rd τ5 j i := by
    intro j hj h1 h2 h3 i
    simp only [RYP, RYC, RZ1] at h1 h2 h3
    exact rd_den_region E _ j hj (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]; omega) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ5 hB5' i
  have h6r : ∀ x, τ6.regs x = τ5.regs x := fun x => den_regs E x _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ5
  have h6g : τ6.gused = τ5.gused := den_gused E _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ5
  have h6c : τ6.calls = τ5.calls := den_calls E _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ5
  -- step 7: the second estimator chain
  have hB6 : τ6.ptrs PB = τ.ptrs PB := by
    rw [h6p PB (by decide) (by decide) (by decide) (by decide) (by decide), hB5]
  have hp6 : ∀ q, q ≠ pRP → q ≠ pRN → q ≠ pl → q ≠ pc1 → q ≠ pc2 → q ≠ pyr → q ≠ pyn → q ≠ pyl →
      τ6.ptrs q = τ.ptrs q := fun q h1 h2 h3 h4 h5 h6 h7 h8 => by
    rw [h6p q h6 h7 h8 h4 h5]; exact hp5 q h1 h2 h3 h4 h5
  obtain ⟨hv7, hf7⟩ := ychain_den E 2 RZ2 τ6 d k N D H t (by rw [hB6]; exact hB)
    (by rw [h6p pd (by decide) (by decide) (by decide) (by decide) (by decide), h5p]; exact hG4.pd')
    (by rw [h6p pk (by decide) (by decide) (by decide) (by decide) (by decide), h5p]; exact hG4.pk')
    (by rw [h6p pN (by decide) (by decide) (by decide) (by decide) (by decide), h5p]; exact hG4.pN')
    (by rw [hp6 pD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hD)
    (by rw [hp6 pH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hH)
    (by rw [hp6 pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact ht)
    h6yl h6c1 h6c2 (by decide) (by decide) (by decide) (by decide)
  set τ7 := (ychain 2 RZ2).den E τ6 with hτ7def
  have hB6' : τ6.ptrs PB < 0 := by rw [hB6]; exact hB
  have h7p : ∀ q, q ≠ pyr → q ≠ pyn → q ≠ pyl → q ≠ pc1 → q ≠ pc2 → τ7.ptrs q = τ6.ptrs q := by
    intro q h1 h2 h3 h4 h5
    simp only [pyr, pyn, pyl, pc1, pc2] at h1 h2 h3 h4 h5
    exact pw_den E _ q (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]; omega) τ6
  have h7yl : τ7.ptrs pyl = 0 := den_ptrs_zero E pyl _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ6 h6yl
  have h7c1 : τ7.ptrs pc1 = 0 := den_ptrs_zero E pc1 _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ6 h6c1
  have h7c2 : τ7.ptrs pc2 = 0 := den_ptrs_zero E pc2 _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ6 h6c2
  have h7m : ∀ z : ℤ, 0 ≤ z → τ7.mem z = τ6.mem z :=
    den_cells E _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ6 hB6'
  have h7rd : ∀ j < RR, j ≠ RYP → j ≠ RYC → j ≠ RZ2 → ∀ i, rd τ7 j i = rd τ6 j i := by
    intro j hj h1 h2 h3 i
    simp only [RYP, RYC, RZ2] at h1 h2 h3
    exact rd_den_region E _ j hj (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]; omega) (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ6 hB6' i
  have h7r : ∀ x, τ7.regs x = τ6.regs x := fun x => den_regs E x _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ6
  have h7g : τ7.gused = τ6.gused := den_gused E _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ6
  have h7c : τ7.calls = τ6.calls := den_calls E _ (by simp [sampleBody, gfill, xfill, xexpr, gate, gateBody, pexpr, cexpr, ucell, blk, ix, ix2, xv, eqv, ychain, ychainBody, zexpr, yexpr, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ6
  have hτ7 : sampleBody.den E τ = τ7 := rfl
  -- assembly
  have hc6 : ∀ z : ℕ, z < (H + 1) * (1 + k * N) → τ6.mem z = τ.mem z := fun z hz => by
    rw [h6m _ (by positivity)]; exact hc5 z hz
  have hX6 : ∀ j, rd τ6 RX j = rd τ3 RX j := fun j => by
    rw [h6rd RX (by decide) (by decide) (by decide) (by decide), hX5]
  have hidx : ∀ o ≤ 2, ∀ l ≤ H, ∀ i < d, (o * D + l) * d + i < m * d := by
    intro o ho l hl i hi
    have h1 : o * D + l + 1 ≤ m := by
      have : o * D ≤ 2 * D := Nat.mul_le_mul_right _ ho
      omega
    calc (o * D + l) * d + i < (o * D + l) * d + d := by omega
      _ = (o * D + l + 1) * d := by ring
      _ ≤ m * d := Nat.mul_le_mul_right _ h1
  have hrows5 : ∀ l ≤ H, gRows (fun z : ℕ => τ5.mem z) k N l = gRows cellR k N l := fun l hl =>
    gRows_congr (H := H + 1) (fun z hz => hc5 z hz) l (by omega)
  have hrows6 : ∀ l ≤ H, gRows (fun z : ℕ => τ6.mem z) k N l = gRows cellR k N l := fun l hl =>
    gRows_congr (H := H + 1) (fun z hz => hc6 z hz) l (by omega)
  have hcH : ∀ z : ℕ, z < H * (1 + k * N) → z < (H + 1) * (1 + k * N) := fun z hz =>
    lt_of_lt_of_le hz (Nat.mul_le_mul_right _ (Nat.le_succ H))
  have hyv5 : ∀ c < k, yV (fun z : ℕ => τ5.mem z) (rd τ5 RX) d k N 1 D H c =
      yV cellR X d k N 1 D H c := fun c hc =>
    yV_congr hNkd (fun l hl => by rw [hrows5 l hl]; exact hrows l (by omega))
      (fun z hz => hc5 z (hcH z hz))
      (fun l hl i hi => by rw [hX5, h3Xv _ (hidx 1 (by norm_num) l hl.le i hi)]) H le_rfl c hc
  have hyv6 : ∀ c < k, yV (fun z : ℕ => τ6.mem z) (rd τ6 RX) d k N 2 D H c =
      yV cellR X d k N 2 D H c := fun c hc =>
    yV_congr hNkd (fun l hl => by rw [hrows6 l hl]; exact hrows l (by omega))
      (fun z hz => hc6 z (hcH z hz))
      (fun l hl i hi => by rw [hX6, h3Xv _ (hidx 2 (by norm_num) l hl.le i hi)]) H le_rfl c hc
  have hRk : ∀ c < gRows cellR k N H, c < k := fun c hc => lt_of_lt_of_le hc (hrows H (by omega))
  have hslot : ∀ j, (j < t * N ∨ (t + 1) * N ≤ j) → ∀ a < gRows cellR k N H, ∀ c < d,
      j ≠ t * N + a * d + c := by
    intro j hj a ha c hc
    have h1 : a * d + c < N := by
      rw [hNkd]
      calc a * d + c < a * d + d := by omega
        _ = (a + 1) * d := by ring
        _ ≤ k * d := Nat.mul_le_mul_right _ (hRk a ha)
    have h2 : (t + 1) * N = t * N + N := by ring
    omega
  -- the region chain below the gate
  have hlow : ∀ j < RR, j ≠ RG → j ≠ RX → j ≠ RCP → j ≠ RCC → ∀ i, rd τ4 j i = rd τ j i := by
    intro j hj h1 h2 h3 h4 i
    rw [h4rd j hj h3 h4, h3rd j hj h2, h2rd j hj h1, h1rd]
  rw [hτ7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7c1, h7c2, ?_, h7yl, ?_, ?_, ?_⟩
  · rw [h7rd RPS (by decide) (by decide) (by decide) (by decide),
      h6rd RPS (by decide) (by decide) (by decide) (by decide), h5rd RPS (by decide),
      if_pos ⟨rfl, rfl⟩, hal]
  · intro c hc i hi
    rw [h7rd RZ1 (by decide) (by decide) (by decide) (by decide)]
    rw [hv6 c (by rw [hrows5 H le_rfl]; exact hc) i hi, hyv5 c (hRk c hc), hX5,
      h3Xv _ (hidx 1 (by norm_num) H le_rfl i hi)]
  · intro c hc i hi
    rw [hv7 c (by rw [hrows6 H le_rfl]; exact hc) i hi, hyv6 c (hRk c hc), hX6,
      h3Xv _ (hidx 2 (by norm_num) H le_rfl i hi)]
  · intro t' ht'
    rw [h7rd RPS (by decide) (by decide) (by decide) (by decide),
      h6rd RPS (by decide) (by decide) (by decide) (by decide), h5rd RPS (by decide),
      if_neg (fun h => ht' h.2), hlow RPS (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro j hj
    rw [h7rd RZ1 (by decide) (by decide) (by decide) (by decide)]
    rw [hf6 j (fun a ha c hc => hslot j hj a (by rw [← hrows5 H le_rfl]; exact ha) c hc),
      h5rd RZ1 (by decide), if_neg (fun h => absurd h.1 (by decide)),
      hlow RZ1 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro j hj
    rw [hf7 j (fun a ha c hc => hslot j hj a (by rw [← hrows6 H le_rfl]; exact ha) c hc),
      h6rd RZ2 (by decide) (by decide) (by decide) (by decide),
      h5rd RZ2 (by decide), if_neg (fun h => absurd h.1 (by decide)),
      hlow RZ2 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro j hj h1 h2 h3 h4 h5 h6 h7 h8 h9 i
    rw [h7rd j hj h6 h7 h9, h6rd j hj h6 h7 h8, h5rd j hj, if_neg (fun h => h5 h.1),
      hlow j hj h1 h2 h3 h4]
  · intro z hz hz'
    rw [h7m z hz, h6m z hz, h5m z hz, hG4.cells z hz, h3c z hz hz']
  · intro q h1 h2 h3 h4 h5 h6 h7 h8
    rw [h7p q h7 h8 h6 h1 h2]; exact hp6 q h4 h5 h3 h1 h2 h7 h8 h6
  · rw [h7p pl (by decide) (by decide) (by decide) (by decide) (by decide),
      h6p pl (by decide) (by decide) (by decide) (by decide) (by decide), h5p]
    exact hl4
  · intro x h1 h2 h3 h4
    rw [h7r, h6r, h5r, h4r x h3 h4 h2, h3r x h1]
  · rw [h7g, h6g, h5g, h4g, hτ3]; exact h2g
  · rw [h7c, h6c, h5c, h4c, hτ3]; show τ2.calls = _; rw [h2c]; rfl

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem4` -/

section

/-!
# Semantics of the program pieces, part 4: the sample loop and matrix fills
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! ### The sample loop -/

/-- The views of sample `t` of a stage entered in state `σ`. -/
def sView (E : Env) (σ : State) (m d t : ℕ) : ℕ → ℝ :=
  vX ((E.chan 0).answer (σ.calls 0 + t) (fun _ => 0))
    (fun c => E.gtape (σ.gused + t * (m * d) + c)) (σ.regs rsg) m d

/-- The invariant of the sample loop after `t` samples (entry state `σ`). -/
structure SLInv (E : Env) (σ : State) (d k N D m H OA : ℕ) (t : ℕ) (τ : State) : Prop where
  pass : ∀ t' < t, rd τ RPS t' = gAL (fun z : ℕ => σ.mem z) (sView E σ m d t') d k N
    (σ.regs rs2) (σ.regs rT) (H + 1)
  z1 : ∀ t' < t, ∀ c < gRows (fun z : ℕ => σ.mem z) k N H, ∀ i < d,
    rd τ RZ1 (t' * N + c * d + i) = yV (fun z : ℕ => σ.mem z) (sView E σ m d t') d k N 1 D H c *
      sView E σ m d t' ((1 * D + H) * d + i)
  z2 : ∀ t' < t, ∀ c < gRows (fun z : ℕ => σ.mem z) k N H, ∀ i < d,
    rd τ RZ2 (t' * N + c * d + i) = yV (fun z : ℕ => σ.mem z) (sView E σ m d t') d k N 2 D H c *
      sView E σ m d t' ((2 * D + H) * d + i)
  ptrs : ∀ q, q ≠ pt → q ≠ pc1 → q ≠ pc2 → q ≠ pl → q ≠ pRP → q ≠ pRN → q ≠ pyl → q ≠ pyr →
    q ≠ pyn → τ.ptrs q = σ.ptrs q
  c1 : τ.ptrs pc1 = 0
  c2 : τ.ptrs pc2 = 0
  l0 : τ.ptrs pl = 0
  yl0 : τ.ptrs pyl = 0
  cells : ∀ z : ℤ, 0 ≤ z → z < OA → τ.mem z = σ.mem z
  regs : ∀ x, x ≠ rg → x ≠ rPV → x ≠ rAL → x ≠ rLEV → τ.regs x = σ.regs x
  regions : ∀ j < RR, j ≠ RG → j ≠ RX → j ≠ RCP → j ≠ RCC → j ≠ RPS → j ≠ RYP → j ≠ RYC →
    j ≠ RZ1 → j ≠ RZ2 → ∀ i, rd τ j i = rd σ j i
  gused : τ.gused = σ.gused + t * (m * d)
  calls : τ.calls = Function.update σ.calls 0 (σ.calls 0 + t)

theorem SLInv.step (E : Env) (σ : State) (d k N D m H OA : ℕ) (t : ℕ) (τ : State)
    (hI : SLInv E σ d k N D m H OA t τ) (hpt : τ.ptrs pt = t)
    (hB : σ.ptrs PB < 0) (hd : σ.ptrs pd = d) (hk : σ.ptrs pk = k) (hN : σ.ptrs pN = N)
    (hD : σ.ptrs pD = D) (hm : σ.ptrs pm = m) (hH : σ.ptrs pH = H) (hOA : σ.ptrs pOA = OA)
    (hNkd : N = k * d) (hm3 : m = 3 * D) (hHD : H < D) (hOAb : (H + 1) * (1 + k * N) ≤ OA)
    (hrows : ∀ l ≤ H + 1, gRows (fun z : ℕ => σ.mem z) k N l ≤ k)
    (hout : d ≤ (E.chan 0).outDim) (hin : (E.chan 0).inDim = 0) :
    SLInv E σ d k N D m H OA (t + 1) (HS.loopStep (sampleBody.den E) pt τ) ∧
      (HS.loopStep (sampleBody.den E) pt τ).ptrs pt = t + 1 := by
  have hq : ∀ q, q ≠ pt → q ≠ pc1 → q ≠ pc2 → q ≠ pl → q ≠ pRP → q ≠ pRN → q ≠ pyl → q ≠ pyr →
      q ≠ pyn → τ.ptrs q = σ.ptrs q := hI.ptrs
  have hcτ : ∀ z : ℕ, z < (H + 1) * (1 + k * N) → τ.mem z = σ.mem z := fun z hz =>
    hI.cells z (by positivity) (by exact_mod_cast lt_of_lt_of_le hz hOAb)
  have hrowsτ : ∀ l ≤ H + 1, gRows (fun z : ℕ => τ.mem z) k N l ≤ k := fun l hl => by
    rw [gRows_congr (cellR' := fun z : ℕ => σ.mem z) (H := H + 1) hcτ l hl]; exact hrows l hl
  obtain ⟨o1, o2, o3, f1, f2, f3, f4, f5, f6, e1, e2, e3, e4, f7, f8, f9⟩ :=
    sampleBody_den E τ d k N D m H t OA
      (by rw [hq PB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hB)
      (by rw [hq pd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hd)
      (by rw [hq pk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hk)
      (by rw [hq pN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hN)
      (by rw [hq pD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hD)
      (by rw [hq pm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hm)
      (by rw [hq pH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hH)
      hpt
      (by rw [hq pOA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]; exact hOA)
      hI.c1 hI.c2 hI.l0 hI.yl0 hNkd hm3 hHD hOAb hrowsτ hout
  -- the views of sample `t`
  have hview : vX (oAns E τ) (fun c => E.gtape (τ.gused + c)) (τ.regs rsg) m d = sView E σ m d t := by
    have eA : oAns E τ = (E.chan 0).answer (σ.calls 0 + t) (fun _ => 0) := by
      simp only [oAns, hI.calls, Function.update_self, hin]
      congr 1
    have eG : (fun c => E.gtape (τ.gused + c)) = fun c => E.gtape (σ.gused + t * (m * d) + c) := by
      rw [hI.gused]
    rw [eA, eG, hI.regs rsg (by decide) (by decide) (by decide) (by decide)]
    rfl
  rw [hview] at o1 o2 o3
  have hs2 : τ.regs rs2 = σ.regs rs2 := hI.regs rs2 (by decide) (by decide) (by decide) (by decide)
  have hT : τ.regs rT = σ.regs rT := hI.regs rT (by decide) (by decide) (by decide) (by decide)
  rw [hs2, hT] at o1
  have hcH : ∀ z : ℕ, z < H * (1 + k * N) → τ.mem z = σ.mem z := fun z hz =>
    hcτ z (lt_of_lt_of_le hz (Nat.mul_le_mul_right _ (Nat.le_succ H)))
  have hrowsH : gRows (fun z : ℕ => τ.mem z) k N H = gRows (fun z : ℕ => σ.mem z) k N H :=
    gRows_congr (H := H + 1) hcτ H (by omega)
  have hRk : ∀ c < gRows (fun z : ℕ => σ.mem z) k N H, c < k := fun c hc =>
    lt_of_lt_of_le hc (hrows H (by omega))
  set τ' := sampleBody.den E τ with hτ'
  have hrdS : ∀ j i, rd (HS.loopStep (sampleBody.den E) pt τ) j i = rd τ' j i := fun j i =>
    rd_ptrs_upd τ' pt _ (by decide) j i
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t' ht'
    rw [hrdS]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | h
    · rw [f1 t' (by omega)]; exact hI.pass t' h
    · subst h
      rw [o1]
      exact gAL_congr hNkd (fun l hl => hrowsτ l (by omega)) hcH (fun j _ => rfl) (H + 1) le_rfl
  · intro t' ht' c hc i hi
    rw [hrdS]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | h
    · rw [f2 _ (Or.inl (by
        have h1 : c * d + i < N := by
          rw [hNkd]
          calc c * d + i < c * d + d := by omega
            _ = (c + 1) * d := by ring
            _ ≤ k * d := Nat.mul_le_mul_right _ (hRk c hc)
        have h2 : t' * N + N ≤ t * N := by
          calc t' * N + N = (t' + 1) * N := by ring
            _ ≤ t * N := Nat.mul_le_mul_right _ h
        omega))]
      exact hI.z1 t' h c hc i hi
    · subst h
      rw [o2 c (by rw [hrowsH]; exact hc) i hi]
      rw [yV_congr hNkd (fun l hl => hrowsτ l (by omega)) hcH (fun l _ i _ => rfl) H le_rfl c
        (hRk c hc)]
  · intro t' ht' c hc i hi
    rw [hrdS]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h | h
    · rw [f3 _ (Or.inl (by
        have h1 : c * d + i < N := by
          rw [hNkd]
          calc c * d + i < c * d + d := by omega
            _ = (c + 1) * d := by ring
            _ ≤ k * d := Nat.mul_le_mul_right _ (hRk c hc)
        have h2 : t' * N + N ≤ t * N := by
          calc t' * N + N = (t' + 1) * N := by ring
            _ ≤ t * N := Nat.mul_le_mul_right _ h
        omega))]
      exact hI.z2 t' h c hc i hi
    · subst h
      rw [o3 c (by rw [hrowsH]; exact hc) i hi]
      rw [yV_congr hNkd (fun l hl => hrowsτ l (by omega)) hcH (fun l _ i _ => rfl) H le_rfl c
        (hRk c hc)]
  · intro q h1 h2 h3 h4 h5 h6 h7 h8 h9
    show Function.update τ'.ptrs pt (τ'.ptrs pt + 1) q = _
    rw [Function.update_of_ne h1, f6 q h2 h3 h4 h5 h6 h7 h8 h9]
    exact hI.ptrs q h1 h2 h3 h4 h5 h6 h7 h8 h9
  · show Function.update τ'.ptrs pt (τ'.ptrs pt + 1) pc1 = _
    rw [Function.update_of_ne (by decide)]; exact e1
  · show Function.update τ'.ptrs pt (τ'.ptrs pt + 1) pc2 = _
    rw [Function.update_of_ne (by decide)]; exact e2
  · show Function.update τ'.ptrs pt (τ'.ptrs pt + 1) pl = _
    rw [Function.update_of_ne (by decide)]; exact e3
  · show Function.update τ'.ptrs pt (τ'.ptrs pt + 1) pyl = _
    rw [Function.update_of_ne (by decide)]; exact e4
  · intro z hz hz'
    show τ'.mem z = _
    rw [f5 z hz hz']; exact hI.cells z hz hz'
  · intro x h1 h2 h3 h4
    show τ'.regs x = _
    rw [f7 x h1 h2 h3 h4]; exact hI.regs x h1 h2 h3 h4
  · intro j hj h1 h2 h3 h4 h5 h6 h7 h8 h9 i
    rw [hrdS, f4 j hj h1 h2 h3 h4 h5 h6 h7 h8 h9 i]
    exact hI.regions j hj h1 h2 h3 h4 h5 h6 h7 h8 h9 i
  · show τ'.gused = _
    rw [f8, hI.gused]; ring
  · show τ'.calls = _
    rw [f9, hI.calls]
    simp only [Function.update_self, Function.update_idem]
    congr 1
  · show Function.update τ'.ptrs pt (τ'.ptrs pt + 1) pt = _
    rw [Function.update_self, f6 pt (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), hpt]

theorem SLInv.upd_pt {E : Env} {σ τ : State} {d k N D m H OA t : ℕ}
    (h : SLInv E σ d k N D m H OA t τ) (v : ℤ) :
    SLInv E σ d k N D m H OA t { τ with ptrs := Function.update τ.ptrs pt v } := by
  refine ⟨fun t' ht' => ?_, fun t' ht' c hc i hi => ?_, fun t' ht' c hc i hi => ?_,
    fun q h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, ?_, ?_, ?_, ?_, h.cells, h.regs,
    fun j hj h1 h2 h3 h4 h5 h6 h7 h8 h9 i => ?_, h.gused, h.calls⟩
  · rw [rd_ptrs_upd τ pt v (by decide)]; exact h.pass t' ht'
  · rw [rd_ptrs_upd τ pt v (by decide)]; exact h.z1 t' ht' c hc i hi
  · rw [rd_ptrs_upd τ pt v (by decide)]; exact h.z2 t' ht' c hc i hi
  · show Function.update τ.ptrs pt v q = _
    rw [Function.update_of_ne h1]; exact h.ptrs q h1 h2 h3 h4 h5 h6 h7 h8 h9
  · show Function.update τ.ptrs pt v pc1 = _
    rw [Function.update_of_ne (by decide)]; exact h.c1
  · show Function.update τ.ptrs pt v pc2 = _
    rw [Function.update_of_ne (by decide)]; exact h.c2
  · show Function.update τ.ptrs pt v pl = _
    rw [Function.update_of_ne (by decide)]; exact h.l0
  · show Function.update τ.ptrs pt v pyl = _
    rw [Function.update_of_ne (by decide)]; exact h.yl0
  · rw [rd_ptrs_upd τ pt v (by decide)]; exact h.regions j hj h1 h2 h3 h4 h5 h6 h7 h8 h9 i

/-- The sample loop of a stage. -/
theorem sampleLoop_den (E : Env) (σ : State) (d k N D m H OA n : ℕ)
    (hB : σ.ptrs PB < 0) (hd : σ.ptrs pd = d) (hk : σ.ptrs pk = k) (hN : σ.ptrs pN = N)
    (hD : σ.ptrs pD = D) (hm : σ.ptrs pm = m) (hH : σ.ptrs pH = H) (hOA : σ.ptrs pOA = OA)
    (hn : σ.ptrs pn = n) (h10 : σ.ptrs pc1 = 0) (h20 : σ.ptrs pc2 = 0) (hl0 : σ.ptrs pl = 0)
    (hyl : σ.ptrs pyl = 0)
    (hNkd : N = k * d) (hm3 : m = 3 * D) (hHD : H < D) (hOAb : (H + 1) * (1 + k * N) ≤ OA)
    (hrows : ∀ l ≤ H + 1, gRows (fun z : ℕ => σ.mem z) k N l ≤ k)
    (hout : d ≤ (E.chan 0).outDim) (hin : (E.chan 0).inDim = 0) :
    SLInv E σ d k N D m H OA n ((HS.loop pt (.var pn) sampleBody).den E σ) ∧
      ((HS.loop pt (.var pn) sampleBody).den E σ).ptrs pt = 0 := by
  have hn' : (NE.var pn).den σ ev0 = n := by simp [NE.den, hn]
  have h0 : SLInv E σ d k N D m H OA 0 { σ with ptrs := Function.update σ.ptrs pt 0 } ∧
      ({ σ with ptrs := Function.update σ.ptrs pt 0 } : State).ptrs pt = 0 := by
    refine ⟨⟨fun t' ht' => absurd ht' (Nat.not_lt_zero _),
      fun t' ht' => absurd ht' (Nat.not_lt_zero _), fun t' ht' => absurd ht' (Nat.not_lt_zero _),
      fun q h1 _ _ _ _ _ _ _ _ => by simp [Function.update_of_ne h1], ?_, ?_, ?_, ?_,
      fun z _ _ => rfl, fun x _ _ _ _ => rfl,
      fun j _ _ _ _ _ _ _ _ _ _ i => rd_ptrs_upd σ pt 0 (by decide) j i, by simp, by simp⟩, by simp⟩
    · simp [Function.update_apply, h10]
    · simp [Function.update_apply, h20]
    · simp [Function.update_apply, hl0]
    · simp [Function.update_apply, hyl]
  have hinv := loopIt_inv (sampleBody.den E) pt σ
    (fun c τ => SLInv E σ d k N D m H OA c τ ∧ τ.ptrs pt = c) n h0
    (fun c _ τ hτ => SLInv.step E σ d k N D m H OA c τ hτ.1 hτ.2 hB hd hk hN hD hm hH hOA hNkd hm3
      hHD hOAb hrows hout hin) n le_rfl
  have he : (HS.loop pt (.var pn) sampleBody).den E σ =
      { HS.loopIt (sampleBody.den E) pt n σ with
        ptrs := Function.update (HS.loopIt (sampleBody.den E) pt n σ).ptrs pt 0 } := by
    show HS.loopEnd _ pt ((NE.var pn).den σ ev0) σ = _
    rw [hn']; rfl
  rw [he]
  exact ⟨hinv.1.upd_pt 0, by simp⟩

/-! ### Matrix fills -/

/-- A fill `j[a N + b] := e(a, b)` for `a, b < N_h`. -/
theorem mfill_den (E : Env) (j : ℕ) (e : RE) (τ : State) (Nh N : ℕ) (hj : j < RR) (hok : e.ok 0)
    (hrd : e.NoRd j) (hB : τ.ptrs PB < 0) (hNh : τ.ptrs pNh = Nh) (hN : τ.ptrs pN = N)
    (hc1 : τ.ptrs pc1 = 0) (hc2 : τ.ptrs pc2 = 0) (hNhN : Nh ≤ N) :
    ∃ mem' : ℤ → ℝ, (mfill j e).den E τ = { τ with mem := mem' } ∧
      (∀ z : ℤ, 0 ≤ z → mem' z = τ.mem z) ∧
      (∀ j' < RR, j' ≠ j → ∀ i, mem' (cell (τ.ptrs PB) j' i) = rd τ j' i) ∧
      (∀ a < Nh, ∀ b < Nh, mem' (cell (τ.ptrs PB) j (a * N + b)) =
        e.den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } ev0) ∧
      (∀ i, (∀ a < Nh, ∀ b < Nh, i ≠ a * N + b) → mem' (cell (τ.ptrs PB) j i) = rd τ j i) := by
  have hf := HS.den_fill2' E pc1 pc2 j (.var pNh) (.var pNh) (.lit 0) (.var pN) e τ
    (by decide) (by decide) (by decide) hc1 hc2 (by simp [NE.NoVar]) (by simp [NE.NoVar])
    (by simp [NE.NoVar]) (by simp [NE.NoVar]) (by simp [NE.NoVar]) hj hok hrd hB
  have hNh' : (τ.ptrs pNh).toNat = Nh := by rw [hNh]; simp
  have hN' : (τ.ptrs pN).toNat = N := by rw [hN]; simp
  set mem' := fillR2 τ.mem (fun a c => cell (τ.ptrs PB) j (0 + a * N + c))
    (fun a c => e.den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 c } ev0)
    Nh Nh with hmem'
  refine ⟨mem', ?_, ?_, ?_, ?_, ?_⟩
  · refine hf.trans ?_
    simp only [NE.den, hNh', hN', hmem']
  · intro z hz; exact mem_fillR2_cell τ j hB _ _ Nh Nh z hz
  · intro j' hj' hne i
    have := rd_fillR2_other τ j j' hj hj' (Ne.symm hne) (fun a c => 0 + a * N + c)
      (fun a c => e.den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 c } ev0)
      Nh Nh i
    rw [hmem']
    simpa [rd] using this
  · intro a ha b hb
    have := rd_fill2_off τ j 0 N
      (fun a c => e.den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 c } ev0)
      Nh Nh hNhN a b ha hb
    rw [hmem']
    simpa [rd] using this
  · intro i hi
    exact fillR2_other _ _ _ _ _ _ fun a ha c hc h => hi a ha c hc (by
      have := cell_inj h; omega)

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem5` -/

section

/-!
# Semantics of the program pieces, part 5: the Jacobi rotation
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! ### Models -/

/-- One step of the pivot search on the pair `(a, b)`. -/
def pivStep (S : ℕ → ℕ → ℝ) (acc : ℝ × ℕ × ℕ) (a b : ℕ) : ℝ × ℕ × ℕ :=
  if b ≤ a then acc else if S a b * S a b - acc.1 ≤ 0 then acc else (S a b * S a b, a, b)

/-- The pivot search over the columns `< b` of row `a`. -/
def pivIn (S : ℕ → ℕ → ℝ) (a : ℕ) (acc : ℝ × ℕ × ℕ) : ℕ → ℝ × ℕ × ℕ
  | 0 => acc
  | b + 1 => pivStep S (pivIn S a acc b) a b

/-- The pivot search over the rows `< a` (columns `< n`). -/
def pivOut (S : ℕ → ℕ → ℝ) (n : ℕ) : ℕ → ℝ × ℕ × ℕ
  | 0 => (0, 0, 1)
  | a + 1 => pivIn S a (pivOut S n a) n

/-- The matrix stored in region `j` with stride `N`. -/
def matOf (τ : State) (j N : ℕ) : ℕ → ℕ → ℝ := fun a b => rd τ j (a * N + b)

/-! ### The pivot search -/

/-- The pivot-search state. -/
structure PivInv (σ : State) (N Nh : ℕ) (acc : ℝ × ℕ × ℕ) (τ : State) : Prop where
  best : τ.regs rbest = acc.1
  P : τ.ptrs pP = acc.2.1
  Q : τ.ptrs pQ = acc.2.2
  mem : τ.mem = σ.mem
  pB : τ.ptrs PB = σ.ptrs PB
  pN' : τ.ptrs pN = N
  pNh' : τ.ptrs pNh = Nh

theorem pbody_den (E : Env) (σ τ : State) (N Nh a b : ℕ) (acc : ℝ × ℕ × ℕ)
    (hI : PivInv σ N Nh acc τ) (ha : τ.ptrs pa = a) (hb : τ.ptrs pb = b) :
    let body : HS := .ifn (.var pb) (.var pa) .skip
      (.ifle (.sub (.mul (mat RS (.var pa) (.var pb)) (mat RS (.var pa) (.var pb))) (.var rbest))
        .skip
        (seqs [.rset rbest (.mul (mat RS (.var pa) (.var pb)) (mat RS (.var pa) (.var pb))),
          .pset pP (.var pa), .pset pQ (.var pb)]))
    PivInv σ N Nh (pivStep (matOf σ RS N) acc a b) (body.den E τ) ∧
      (∀ q, q ≠ pP → q ≠ pQ → (body.den E τ).ptrs q = τ.ptrs q) ∧
      (∀ x, x ≠ rbest → (body.den E τ).regs x = τ.regs x) ∧
      (body.den E τ).gused = τ.gused ∧ (body.den E τ).calls = τ.calls := by
  intro body
  have hS : (mat RS (.var pa) (.var pb)).den τ ev0 = matOf σ RS N a b := by
    simp [mat, ix, RE.den, NE.den, ha, hb, hI.pN', matOf, rd, hI.mem, hI.pB]
  have hc0 : ((τ.ptrs pb).toNat ≤ (τ.ptrs pa).toNat) ↔ b ≤ a := by rw [ha, hb]; simp
  by_cases hba : b ≤ a
  · have e : body.den E τ = τ := by
      simp only [body, HS.den, NE.den, hc0.2 hba, ↓reduceIte]
    rw [e]
    refine ⟨?_, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    simp only [pivStep, if_pos hba]
    exact hI
  · have hc : ¬ ((τ.ptrs pb).toNat ≤ (τ.ptrs pa).toNat) := fun h => hba (hc0.1 h)
    by_cases hv : matOf σ RS N a b * matOf σ RS N a b - acc.1 ≤ 0
    · have e : body.den E τ = τ := by
        simp only [body, HS.den, NE.den, hc, ↓reduceIte]
        simp only [RE.den] at hS ⊢
        simp only [hS, hI.best, hv, ↓reduceIte]
      rw [e]
      refine ⟨?_, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
      simp only [pivStep, if_neg hba, if_pos hv]
      exact hI
    · have e : body.den E τ = { τ with
          regs := Function.update τ.regs rbest (matOf σ RS N a b * matOf σ RS N a b),
          ptrs := Function.update (Function.update τ.ptrs pP a) pQ b } := by
        simp only [body, HS.den, NE.den, hc, ↓reduceIte]
        simp only [RE.den] at hS ⊢
        simp only [hS, hI.best, hv, ↓reduceIte]
        simp only [seqs, HS.den, NE.den, RE.den]
        rw [hS]
        simp [Function.update_apply, ha, hb]
      rw [e]
      refine ⟨?_, fun q h1 h2 => ?_, fun x hx => ?_, rfl, rfl⟩
      · simp only [pivStep, if_neg hba, if_neg hv]
        refine ⟨by simp, by simp [Function.update_apply], by simp, hI.mem, ?_, ?_, ?_⟩
        · show Function.update (Function.update τ.ptrs pP a) pQ b PB = σ.ptrs PB
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hI.pB
        · show Function.update (Function.update τ.ptrs pP a) pQ b pN = N
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hI.pN'
        · show Function.update (Function.update τ.ptrs pP a) pQ b pNh = Nh
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hI.pNh'
      · show Function.update (Function.update τ.ptrs pP a) pQ b q = τ.ptrs q
        rw [Function.update_of_ne h2, Function.update_of_ne h1]
      · show Function.update τ.regs rbest _ x = τ.regs x
        rw [Function.update_of_ne hx]

theorem PivInv.upd_ptr {σ τ : State} {N Nh : ℕ} {acc : ℝ × ℕ × ℕ} (h : PivInv σ N Nh acc τ)
    (q : ℕ) (v : ℤ) (hq : q ≠ pP ∧ q ≠ pQ ∧ q ≠ PB ∧ q ≠ pN ∧ q ≠ pNh) :
    PivInv σ N Nh acc { τ with ptrs := Function.update τ.ptrs q v } := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  refine ⟨h.best, ?_, ?_, h.mem, ?_, ?_, ?_⟩
  · show Function.update τ.ptrs q v pP = _; rw [Function.update_of_ne (Ne.symm h1)]; exact h.P
  · show Function.update τ.ptrs q v pQ = _; rw [Function.update_of_ne (Ne.symm h2)]; exact h.Q
  · show Function.update τ.ptrs q v PB = _; rw [Function.update_of_ne (Ne.symm h3)]; exact h.pB
  · show Function.update τ.ptrs q v pN = _; rw [Function.update_of_ne (Ne.symm h4)]; exact h.pN'
  · show Function.update τ.ptrs q v pNh = _; rw [Function.update_of_ne (Ne.symm h5)]; exact h.pNh'

/-- The pivot search: `(best, P, Q) = pivOut S N_h N_h`. -/
theorem pivot_den (E : Env) (σ : State) (N Nh : ℕ) (hN : σ.ptrs pN = N) (hNh : σ.ptrs pNh = Nh) :
    PivInv σ N Nh (pivOut (matOf σ RS N) Nh Nh) (pivot.den E σ) := by
  set S := matOf σ RS N with hS
  set pbody : HS := .ifn (.var pb) (.var pa) .skip
      (.ifle (.sub (.mul (mat RS (.var pa) (.var pb)) (mat RS (.var pa) (.var pb))) (.var rbest))
        .skip
        (seqs [.rset rbest (.mul (mat RS (.var pa) (.var pb)) (mat RS (.var pa) (.var pb))),
          .pset pP (.var pa), .pset pQ (.var pb)])) with hpbody
  set σ1 := (HS.pset pQ (.lit 1)).den E ((HS.pset pP (.lit 0)).den E
    ((HS.rset rbest (.lit 0)).den E σ)) with hσ1
  have h0 : PivInv σ N Nh (pivOut S Nh 0) σ1 := by
    refine ⟨by simp [hσ1, HS.den, RE.den, pivOut], by simp [hσ1, HS.den, NE.den, pivOut],
      by simp [hσ1, HS.den, NE.den, pivOut], by simp [hσ1, HS.den], ?_, ?_, ?_⟩
    · simp [hσ1, HS.den, Function.update_apply, PB]
    · simp [hσ1, HS.den, Function.update_apply, hN]
    · simp [hσ1, HS.den, Function.update_apply, hNh]
  have hNh1 : (NE.var pNh).den σ1 ev0 = Nh := by
    simp [NE.den, h0.pNh']
  -- the inner loop
  have inner : ∀ (a : ℕ) (τ : State), PivInv σ N Nh (pivOut S Nh a) τ → τ.ptrs pa = a →
      PivInv σ N Nh (pivOut S Nh (a + 1)) ((HS.loop pb (.var pNh) pbody).den E τ) ∧
        ((HS.loop pb (.var pNh) pbody).den E τ).ptrs pa = a := by
    intro a τ hτ ha
    have hNhτ : (NE.var pNh).den τ ev0 = Nh := by simp [NE.den, hτ.pNh']
    have hinv := loopIt_inv (pbody.den E) pb τ
      (fun b τ' => PivInv σ N Nh (pivIn S a (pivOut S Nh a) b) τ' ∧ τ'.ptrs pb = b ∧ τ'.ptrs pa = a)
      Nh ⟨hτ.upd_ptr pb 0 (by decide), by simp, by simp [Function.update_apply, ha]⟩
      (fun b _ τ' h => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := pbody_den E σ τ' N Nh a b _ h.1 h.2.2 h.2.1
        refine ⟨?_, ?_, ?_⟩
        · exact h1.upd_ptr pb _ (by decide)
        · show Function.update (pbody.den E τ').ptrs pb ((pbody.den E τ').ptrs pb + 1) pb = _
          rw [Function.update_self, h2 pb (by decide) (by decide), h.2.1]; push_cast; ring
        · show Function.update (pbody.den E τ').ptrs pb ((pbody.den E τ').ptrs pb + 1) pa = _
          rw [Function.update_of_ne (by decide), h2 pa (by decide) (by decide)]; exact h.2.2)
      Nh le_rfl
    have he : (HS.loop pb (.var pNh) pbody).den E τ =
        { HS.loopIt (pbody.den E) pb Nh τ with
          ptrs := Function.update (HS.loopIt (pbody.den E) pb Nh τ).ptrs pb 0 } := by
      show HS.loopEnd _ pb ((NE.var pNh).den τ ev0) τ = _
      rw [hNhτ]; rfl
    rw [he]
    refine ⟨hinv.1.upd_ptr pb 0 (by decide), ?_⟩
    show Function.update (HS.loopIt (pbody.den E) pb Nh τ).ptrs pb 0 pa = _
    rw [Function.update_of_ne (by decide)]; exact hinv.2.2
  -- the outer loop
  have hinv := loopIt_inv ((HS.loop pb (.var pNh) pbody).den E) pa σ1
    (fun a τ => PivInv σ N Nh (pivOut S Nh a) τ ∧ τ.ptrs pa = a) Nh
    ⟨h0.upd_ptr pa 0 (by decide), by simp⟩
    (fun a _ τ h => by
      obtain ⟨h1, h2⟩ := inner a τ h.1 h.2
      refine ⟨h1.upd_ptr pa _ (by decide), ?_⟩
      show Function.update ((HS.loop pb (.var pNh) pbody).den E τ).ptrs pa
        (((HS.loop pb (.var pNh) pbody).den E τ).ptrs pa + 1) pa = _
      rw [Function.update_self, h2]; push_cast; ring) Nh le_rfl
  have he : pivot.den E σ = { HS.loopIt ((HS.loop pb (.var pNh) pbody).den E) pa Nh σ1 with
      ptrs := Function.update (HS.loopIt ((HS.loop pb (.var pNh) pbody).den E) pa Nh σ1).ptrs pa 0 } := by
    show HS.loopEnd _ pa ((NE.var pNh).den σ1 ev0) σ1 = _
    rw [hNh1]; rfl
  rw [he]
  exact hinv.1.upd_ptr pa 0 (by decide)

/-! ### Rotation parameters and matrix products -/

/-- The rotation `(c, s)` zeroing `S[P][Q]` (identity if `S[P][Q] = 0`). -/
def rotCS (S : ℕ → ℕ → ℝ) (P Q : ℕ) : ℝ × ℝ :=
  if S P Q * S P Q ≤ 0 then (1, 0) else
    ((1 : ℝ) / Real.sqrt (1 + (Real.sqrt ((S Q Q - S P P) / (2 * S P Q) * ((S Q Q - S P P) / (2 * S P Q)) + 1)
        - (S Q Q - S P P) / (2 * S P Q)) *
        (Real.sqrt ((S Q Q - S P P) / (2 * S P Q) * ((S Q Q - S P P) / (2 * S P Q)) + 1)
        - (S Q Q - S P P) / (2 * S P Q))),
      (Real.sqrt ((S Q Q - S P P) / (2 * S P Q) * ((S Q Q - S P P) / (2 * S P Q)) + 1)
        - (S Q Q - S P P) / (2 * S P Q)) *
      ((1 : ℝ) / Real.sqrt (1 + (Real.sqrt ((S Q Q - S P P) / (2 * S P Q) * ((S Q Q - S P P) / (2 * S P Q)) + 1)
        - (S Q Q - S P P) / (2 * S P Q)) *
        (Real.sqrt ((S Q Q - S P P) / (2 * S P Q) * ((S Q Q - S P P) / (2 * S P Q)) + 1)
        - (S Q Q - S P P) / (2 * S P Q)))))

/-- `[i = j] x` in the program's form. -/
def eqF (i j : ℕ) (x : ℝ) : ℝ := if i ≤ j then (if j ≤ i then x else 0) else 0

theorem eqF_eq (i j : ℕ) (x : ℝ) : eqF i j x = if i = j then x else 0 := by
  unfold eqF
  by_cases h : i = j
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h' | h'
    · simp [h, h'.le, not_le.2 h']
    · simp [h, not_le.2 h']

/-- The rotation matrix `J`. -/
def jM (P Q : ℕ) (c s : ℝ) (a e : ℕ) : ℝ :=
  eqF a e (1 + (eqF a P (c - 1) + eqF a Q (c - 1))) + eqF a P (eqF e Q (0 - s)) + eqF a Q (eqF e P s)

/-- `A B` on the indices `< n`. -/
def mulM (n : ℕ) (A B : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := ∑ e ∈ Finset.range n, A a e * B e b

/-- `A Bᵀ` on the indices `< n`. -/
def mulTM (n : ℕ) (A B : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := ∑ e ∈ Finset.range n, A a e * B b e

/-- One Jacobi rotation `(S, V) ↦ (J S Jᵀ, J V)`. -/
def jacStepM (n : ℕ) (S V : ℕ → ℕ → ℝ) : (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ) :=
  (mulTM n (mulM n (jM (pivOut S n n).2.1 (pivOut S n n).2.2
      (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).1
      (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).2) S)
    (jM (pivOut S n n).2.1 (pivOut S n n).2.2
      (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).1
      (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).2),
   mulM n (jM (pivOut S n n).2.1 (pivOut S n n).2.2
      (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).1
      (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).2) V)

/-- `t` Jacobi rotations. -/
def jacM (n : ℕ) (S V : ℕ → ℕ → ℝ) : ℕ → (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ)
  | 0 => (S, V)
  | t + 1 => jacStepM n (jacM n S V t).1 (jacM n S V t).2

theorem den_ifle_pos {E : Env} {c : RE} {a b : HS} {σ : State} (h : c.den σ ev0 ≤ 0) :
    (HS.ifle c a b).den E σ = a.den E σ := by
  show (if c.den σ ev0 ≤ 0 then a.den E σ else b.den E σ) = _
  rw [if_pos h]

theorem den_ifle_neg {E : Env} {c : RE} {a b : HS} {σ : State} (h : ¬ c.den σ ev0 ≤ 0) :
    (HS.ifle c a b).den E σ = b.den E σ := by
  show (if c.den σ ev0 ≤ 0 then a.den E σ else b.den E σ) = _
  rw [if_neg h]

theorem den_ifn_pos {E : Env} {i j : NE} {a b : HS} {σ : State} (h : i.den σ ev0 ≤ j.den σ ev0) :
    (HS.ifn i j a b).den E σ = a.den E σ := by
  show (if i.den σ ev0 ≤ j.den σ ev0 then a.den E σ else b.den E σ) = _
  rw [if_pos h]

theorem den_ifn_neg {E : Env} {i j : NE} {a b : HS} {σ : State} (h : ¬ i.den σ ev0 ≤ j.den σ ev0) :
    (HS.ifn i j a b).den E σ = b.den E σ := by
  show (if i.den σ ev0 ≤ j.den σ ev0 then a.den E σ else b.den E σ) = _
  rw [if_neg h]

theorem mat_den (τ : State) (j N : ℕ) (hN : τ.ptrs pN = N) (a b : NE) (a' b' : ℕ)
    (ha : a.den τ ev0 = a') (hb : b.den τ ev0 = b') :
    (mat j a b).den τ ev0 = matOf τ j N a' b' := by
  simp [mat, ix, RE.den, NE.den, ha, hb, hN, matOf, rd]

theorem rotParams_den (E : Env) (τ : State) (N P Q : ℕ) (hN : τ.ptrs pN = N) (hP : τ.ptrs pP = P)
    (hQ : τ.ptrs pQ = Q) :
    (rotParams.den E τ).regs rc = (rotCS (matOf τ RS N) P Q).1 ∧
      (rotParams.den E τ).regs rs = (rotCS (matOf τ RS N) P Q).2 := by
  have hPQ := mat_den τ RS N hN (.var pP) (.var pQ) P Q (by simp [NE.den, hP]) (by simp [NE.den, hQ])
  have hPP := mat_den τ RS N hN (.var pP) (.var pP) P P (by simp [NE.den, hP]) (by simp [NE.den, hP])
  have hQQ := mat_den τ RS N hN (.var pQ) (.var pQ) Q Q (by simp [NE.den, hQ]) (by simp [NE.den, hQ])
  have hc : (RE.mul (mat RS (.var pP) (.var pQ)) (mat RS (.var pP) (.var pQ))).den τ ev0 =
      matOf τ RS N P Q * matOf τ RS N P Q := by
    show (mat RS (.var pP) (.var pQ)).den τ ev0 * (mat RS (.var pP) (.var pQ)).den τ ev0 = _
    rw [hPQ]
  unfold rotParams
  by_cases h0 : matOf τ RS N P Q * matOf τ RS N P Q ≤ 0
  · rw [den_ifle_pos (by rw [hc]; exact h0)]
    simp [rotCS, h0, HS.den, RE.den, Function.update_apply]
  · rw [den_ifle_neg (by rw [hc]; exact h0)]
    simp only [seqs, HS.den, RE.den]
    rw [hPQ, hPP, hQQ]
    simp [rotCS, h0, Function.update_apply]

theorem jexpr_den (τ : State) (P Q a e : ℕ) (hP : τ.ptrs pP = P) (hQ : τ.ptrs pQ = Q)
    (h1 : τ.ptrs pc1 = a) (h2 : τ.ptrs pc2 = e) :
    jexpr.den τ ev0 = jM P Q (τ.regs rc) (τ.regs rs) a e := by
  simp [jexpr, eqv, RE.den, NE.den, hP, hQ, h1, h2, jM, eqF]

theorem mmul_den (τ : State) (A B N Nh a b : ℕ) (hN : τ.ptrs pN = N) (hNh : τ.ptrs pNh = Nh)
    (h1 : τ.ptrs pc1 = a) (h2 : τ.ptrs pc2 = b) :
    (mmul A B).den τ ev0 = mulM Nh (matOf τ A N) (matOf τ B N) a b := by
  simp [mmul, mat, ix, RE.den, NE.den, hN, hNh, h1, h2, mulM, matOf, rd, cons]

theorem mmulT_den (τ : State) (A B N Nh a b : ℕ) (hN : τ.ptrs pN = N) (hNh : τ.ptrs pNh = Nh)
    (h1 : τ.ptrs pc1 = a) (h2 : τ.ptrs pc2 = b) :
    (mmulT A B).den τ ev0 = mulTM Nh (matOf τ A N) (matOf τ B N) a b := by
  simp [mmulT, mat, ix, RE.den, NE.den, hN, hNh, h1, h2, mulTM, matOf, rd, cons]

/-! ### Congruence of the models -/

theorem pivIn_congr {S S' : ℕ → ℕ → ℝ} {n : ℕ} (h : ∀ a < n, ∀ b < n, S a b = S' a b) (a : ℕ)
    (ha : a < n) (acc : ℝ × ℕ × ℕ) : ∀ m ≤ n, pivIn S a acc m = pivIn S' a acc m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [pivIn]
    rw [ih (by omega)]
    simp only [pivStep, h a ha m (by omega)]

theorem pivOut_congr {S S' : ℕ → ℕ → ℝ} {n : ℕ} (h : ∀ a < n, ∀ b < n, S a b = S' a b) :
    ∀ m ≤ n, pivOut S n m = pivOut S' n m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [pivOut]
    rw [ih (by omega)]
    exact pivIn_congr h m (by omega) _ n le_rfl

theorem pivIn_lt (S : ℕ → ℕ → ℝ) (n a : ℕ) (acc : ℝ × ℕ × ℕ) (hacc : acc.2.1 < acc.2.2 ∧ acc.2.2 < n) :
    ∀ m ≤ n, (pivIn S a acc m).2.1 < (pivIn S a acc m).2.2 ∧ (pivIn S a acc m).2.2 < n := by
  intro m
  induction m with
  | zero => intro _; exact hacc
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    simp only [pivIn, pivStep]
    split_ifs with h1 h2
    · exact ih'
    · exact ih'
    · exact ⟨by simp; omega, by simp; omega⟩

theorem pivOut_lt (S : ℕ → ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∀ m, (pivOut S n m).2.1 < (pivOut S n m).2.2 ∧ (pivOut S n m).2.2 < n := by
  intro m
  induction m with
  | zero => simp only [pivOut]; omega
  | succ m ih => exact pivIn_lt S n m _ ih n le_rfl

theorem rotCS_congr {S S' : ℕ → ℕ → ℝ} {n P Q : ℕ} (h : ∀ a < n, ∀ b < n, S a b = S' a b)
    (hP : P < n) (hQ : Q < n) : rotCS S P Q = rotCS S' P Q := by
  simp only [rotCS, h P hP Q hQ, h P hP P hP, h Q hQ Q hQ]

theorem mulM_congr {n : ℕ} {A A' B B' : ℕ → ℕ → ℝ} (hA : ∀ a < n, ∀ b < n, A a b = A' a b)
    (hB : ∀ a < n, ∀ b < n, B a b = B' a b) : ∀ a < n, ∀ b < n, mulM n A B a b = mulM n A' B' a b := by
  intro a ha b hb
  unfold mulM
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  rw [hA a ha e he, hB e he b hb]

theorem mulTM_congr {n : ℕ} {A A' B B' : ℕ → ℕ → ℝ} (hA : ∀ a < n, ∀ b < n, A a b = A' a b)
    (hB : ∀ a < n, ∀ b < n, B a b = B' a b) : ∀ a < n, ∀ b < n, mulTM n A B a b = mulTM n A' B' a b := by
  intro a ha b hb
  unfold mulTM
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  rw [hA a ha e he, hB b hb e he]

theorem jacStepM_congr {n : ℕ} {S S' V V' : ℕ → ℕ → ℝ} (hn : 2 ≤ n)
    (hS : ∀ a < n, ∀ b < n, S a b = S' a b) (hV : ∀ a < n, ∀ b < n, V a b = V' a b) :
    ∀ a < n, ∀ b < n, (jacStepM n S V).1 a b = (jacStepM n S' V').1 a b ∧
      (jacStepM n S V).2 a b = (jacStepM n S' V').2 a b := by
  intro a ha b hb
  have hp := pivOut_congr hS n le_rfl
  have hlt := pivOut_lt S n hn n
  have hr := rotCS_congr hS (by omega : (pivOut S n n).2.1 < n) hlt.2
  simp only [jacStepM]
  rw [← hp, ← hr]
  exact ⟨mulTM_congr (mulM_congr (fun _ _ _ _ => rfl) hS) (fun _ _ _ _ => rfl) a ha b hb,
    mulM_congr (fun _ _ _ _ => rfl) hV a ha b hb⟩

/-! ### One Jacobi step -/

theorem matOf_upd2 (τ : State) (j N a b : ℕ) :
    matOf { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } j N = matOf τ j N := by
  funext x y
  simp [matOf, rd, Function.update_apply, PB]

theorem matOf_mem (τ : State) (mem' : ℤ → ℝ) (j N : ℕ) (a b : ℕ) :
    matOf { τ with mem := mem' } j N a b = mem' (cell (τ.ptrs PB) j (a * N + b)) := rfl

/-- `mfill` in matrix terms. -/
theorem mfill_mat (E : Env) (j : ℕ) (e : RE) (τ : State) (Nh N : ℕ) (hj : j < RR) (hok : e.ok 0)
    (hrd : e.NoRd j) (hB : τ.ptrs PB < 0) (hNh : τ.ptrs pNh = Nh) (hN : τ.ptrs pN = N)
    (hc1 : τ.ptrs pc1 = 0) (hc2 : τ.ptrs pc2 = 0) (hNhN : Nh ≤ N) :
    ∃ mem' : ℤ → ℝ, (mfill j e).den E τ = { τ with mem := mem' } ∧
      (∀ z : ℤ, 0 ≤ z → mem' z = τ.mem z) ∧
      (∀ j' < RR, j' ≠ j → ∀ i, mem' (cell (τ.ptrs PB) j' i) = rd τ j' i) ∧
      (∀ a < Nh, ∀ b < Nh, matOf { τ with mem := mem' } j N a b =
        e.den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } ev0) ∧
      (∀ j' < RR, j' ≠ j → matOf { τ with mem := mem' } j' N = matOf τ j' N) := by
  obtain ⟨mem', he, hcells, hother, hval, _⟩ := mfill_den E j e τ Nh N hj hok hrd hB hNh hN hc1 hc2 hNhN
  refine ⟨mem', he, hcells, hother, fun a ha b hb => ?_, fun j' hj' hne => ?_⟩
  · rw [matOf_mem]; exact hval a ha b hb
  · funext x y; rw [matOf_mem]; exact hother j' hj' hne _

theorem rotParams_frame (E : Env) (σ : State) :
    (rotParams.den E σ).ptrs = σ.ptrs ∧ (rotParams.den E σ).mem = σ.mem ∧
      (rotParams.den E σ).gused = σ.gused ∧ (rotParams.den E σ).calls = σ.calls := by
  unfold rotParams
  simp only [HS.den, seqs]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩


theorem upd2_ptr (τ : State) (a b q : ℕ) (h1 : q ≠ pc1) (h2 : q ≠ pc2) :
    ({ τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } : State).ptrs q = τ.ptrs q := by
  show Function.update (Function.update τ.ptrs pc1 a) pc2 b q = τ.ptrs q
  rw [Function.update_of_ne h2, Function.update_of_ne h1]

theorem upd2_c1 (τ : State) (a b : ℕ) :
    ({ τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } : State).ptrs pc1 = a := by
  show Function.update (Function.update τ.ptrs pc1 a) pc2 b pc1 = a
  rw [Function.update_of_ne (by decide), Function.update_self]

theorem upd2_c2 (τ : State) (a b : ℕ) :
    ({ τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } : State).ptrs pc2 = b := by
  show Function.update (Function.update τ.ptrs pc1 a) pc2 b pc2 = b
  rw [Function.update_self]

/-- `mfill` in matrix terms, stated on the result state. -/
theorem mfill_mat' (E : Env) (j : ℕ) (e : RE) (τ : State) (Nh N : ℕ) (hj : j < RR) (hok : e.ok 0)
    (hrd : e.NoRd j) (hB : τ.ptrs PB < 0) (hNh : τ.ptrs pNh = Nh) (hN : τ.ptrs pN = N)
    (hc1 : τ.ptrs pc1 = 0) (hc2 : τ.ptrs pc2 = 0) (hNhN : Nh ≤ N) :
    ((mfill j e).den E τ).ptrs = τ.ptrs ∧ ((mfill j e).den E τ).regs = τ.regs ∧
      ((mfill j e).den E τ).gused = τ.gused ∧ ((mfill j e).den E τ).calls = τ.calls ∧
      (∀ z : ℤ, 0 ≤ z → ((mfill j e).den E τ).mem z = τ.mem z) ∧
      (∀ a < Nh, ∀ b < Nh, matOf ((mfill j e).den E τ) j N a b =
        e.den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } ev0) ∧
      (∀ j' < RR, j' ≠ j → matOf ((mfill j e).den E τ) j' N = matOf τ j' N) := by
  obtain ⟨mem', he, hcells, _, hval, hother⟩ := mfill_mat E j e τ Nh N hj hok hrd hB hNh hN hc1 hc2 hNhN
  rw [he]
  exact ⟨rfl, rfl, rfl, rfl, hcells, hval, hother⟩

theorem jexpr_den2 (τ : State) (P Q a e : ℕ) (hP : τ.ptrs pP = P) (hQ : τ.ptrs pQ = Q) :
    jexpr.den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 e } ev0 =
      jM P Q (τ.regs rc) (τ.regs rs) a e :=
  jexpr_den _ P Q a e ((upd2_ptr τ a e pP (by decide) (by decide)).trans hP)
    ((upd2_ptr τ a e pQ (by decide) (by decide)).trans hQ) (upd2_c1 τ a e) (upd2_c2 τ a e)

theorem mmul_den2 (τ : State) (A B N Nh a b : ℕ) (hN : τ.ptrs pN = N) (hNh : τ.ptrs pNh = Nh) :
    (mmul A B).den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } ev0 =
      mulM Nh (matOf τ A N) (matOf τ B N) a b := by
  rw [mmul_den _ A B N Nh a b ((upd2_ptr τ a b pN (by decide) (by decide)).trans hN)
    ((upd2_ptr τ a b pNh (by decide) (by decide)).trans hNh) (upd2_c1 τ a b) (upd2_c2 τ a b),
    matOf_upd2, matOf_upd2]

theorem mmulT_den2 (τ : State) (A B N Nh a b : ℕ) (hN : τ.ptrs pN = N) (hNh : τ.ptrs pNh = Nh) :
    (mmulT A B).den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } ev0 =
      mulTM Nh (matOf τ A N) (matOf τ B N) a b := by
  rw [mmulT_den _ A B N Nh a b ((upd2_ptr τ a b pN (by decide) (by decide)).trans hN)
    ((upd2_ptr τ a b pNh (by decide) (by decide)).trans hNh) (upd2_c1 τ a b) (upd2_c2 τ a b),
    matOf_upd2, matOf_upd2]

theorem mat_den2 (τ : State) (j N a b : ℕ) (hN : τ.ptrs pN = N) :
    (mat j (.var pc1) (.var pc2)).den
      { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } ev0 = matOf τ j N a b := by
  rw [mat_den _ j N ((upd2_ptr τ a b pN (by decide) (by decide)).trans hN) (.var pc1) (.var pc2) a b
    (by simp [NE.den, upd2_c1]) (by simp [NE.den, upd2_c2]), matOf_upd2]

theorem jacobiStep_den (E : Env) (τ : State) (N Nh : ℕ) (hB : τ.ptrs PB < 0) (hN : τ.ptrs pN = N)
    (hNh : τ.ptrs pNh = Nh) (hc1 : τ.ptrs pc1 = 0) (hc2 : τ.ptrs pc2 = 0) (hNhN : Nh ≤ N) :
    ∀ a < Nh, ∀ b < Nh,
      matOf (jacobiStep.den E τ) RS N a b = (jacStepM Nh (matOf τ RS N) (matOf τ RV N)).1 a b ∧
      matOf (jacobiStep.den E τ) RV N a b = (jacStepM Nh (matOf τ RS N) (matOf τ RV N)).2 a b := by
  obtain ⟨S, hS⟩ : ∃ S, matOf τ RS N = S := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, matOf τ RV N = V := ⟨_, rfl⟩
  rw [hS, hV]
  have hpiv := pivot_den E τ N Nh hN hNh
  rw [hS] at hpiv
  obtain ⟨P, hP⟩ : ∃ P, (pivOut S Nh Nh).2.1 = P := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, (pivOut S Nh Nh).2.2 = Q := ⟨_, rfl⟩
  have h1P : (pivot.den E τ).ptrs pP = P := by rw [hpiv.P, hP]
  have h1Q : (pivot.den E τ).ptrs pQ = Q := by rw [hpiv.Q, hQ]
  have h1c1 : (pivot.den E τ).ptrs pc1 = 0 := by
    rw [HS.pw_den E pivot pc1 (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ]; exact hc1
  have h1c2 : (pivot.den E τ).ptrs pc2 = 0 := by
    rw [HS.pw_den E pivot pc2 (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ]; exact hc2
  have hmat1 : ∀ j, matOf (pivot.den E τ) j N = matOf τ j N := by
    intro j; funext x y
    show (pivot.den E τ).mem (cell ((pivot.den E τ).ptrs PB) j (x * N + y)) =
      τ.mem (cell (τ.ptrs PB) j (x * N + y))
    rw [hpiv.mem, hpiv.pB]
  have hcs := rotParams_den E (pivot.den E τ) N P Q hpiv.pN' h1P h1Q
  rw [hmat1, hS] at hcs
  obtain ⟨J, hJdef⟩ : ∃ J, jM P Q (rotCS S P Q).1 (rotCS S P Q).2 = J := ⟨_, rfl⟩
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, rotParams.den E (pivot.den E τ) = σ2 := ⟨_, rfl⟩
  rw [hσ2] at hcs
  obtain ⟨h2p, h2m, -, -⟩ := rotParams_frame E (pivot.den E τ)
  rw [hσ2] at h2p h2m
  have hmat2 : ∀ j, matOf σ2 j N = matOf τ j N := by
    intro j; funext x y
    show σ2.mem (cell (σ2.ptrs PB) j (x * N + y)) = _
    rw [h2p, h2m]; exact congrFun (congrFun (hmat1 j) x) y
  have h2B : σ2.ptrs PB < 0 := by rw [h2p, hpiv.pB]; exact hB
  have h2Nh : σ2.ptrs pNh = Nh := by rw [h2p]; exact hpiv.pNh'
  have h2N : σ2.ptrs pN = N := by rw [h2p]; exact hpiv.pN'
  have h2c1 : σ2.ptrs pc1 = 0 := by rw [h2p]; exact h1c1
  have h2c2 : σ2.ptrs pc2 = 0 := by rw [h2p]; exact h1c2
  have h2P : σ2.ptrs pP = P := by rw [h2p]; exact h1P
  have h2Q : σ2.ptrs pQ = Q := by rw [h2p]; exact h1Q
  -- J
  have F3 := mfill_mat' E RJ jexpr σ2 Nh N (by decide) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) h2B h2Nh h2N h2c1
    h2c2 hNhN
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, (mfill RJ jexpr).den E σ2 = σ3 := ⟨_, rfl⟩
  rw [hσ3] at F3
  obtain ⟨h3p, -, -, -, -, hv3, hf3⟩ := F3
  have hJ : ∀ a < Nh, ∀ b < Nh, matOf σ3 RJ N a b = J a b := by
    intro a ha b hb
    rw [hv3 a ha b hb, jexpr_den2 σ2 P Q a b h2P h2Q, hcs.1, hcs.2, hJdef]
  have hS3 : ∀ a < Nh, ∀ b < Nh, matOf σ3 RS N a b = S a b := by
    intro a _ b _; rw [hf3 RS (by decide) (by decide), hmat2, hS]
  have hV3 : ∀ a < Nh, ∀ b < Nh, matOf σ3 RV N a b = V a b := by
    intro a _ b _; rw [hf3 RV (by decide) (by decide), hmat2, hV]
  -- T = J S
  have F4 := mfill_mat' E RT (mmul RJ RS) σ3 Nh N (by decide) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
    (by rw [h3p]; exact h2B) (by rw [h3p]; exact h2Nh) (by rw [h3p]; exact h2N)
    (by rw [h3p]; exact h2c1) (by rw [h3p]; exact h2c2) hNhN
  obtain ⟨σ4, hσ4⟩ : ∃ σ4, (mfill RT (mmul RJ RS)).den E σ3 = σ4 := ⟨_, rfl⟩
  rw [hσ4] at F4
  obtain ⟨h4p, -, -, -, -, hv4, hf4⟩ := F4
  have hT4 : ∀ a < Nh, ∀ b < Nh, matOf σ4 RT N a b = mulM Nh J S a b := by
    intro a ha b hb
    rw [hv4 a ha b hb, mmul_den2 σ3 RJ RS N Nh a b (by rw [h3p]; exact h2N) (by rw [h3p]; exact h2Nh)]
    exact mulM_congr hJ hS3 a ha b hb
  have hJ4 : ∀ a < Nh, ∀ b < Nh, matOf σ4 RJ N a b = J a b := by
    intro a ha b hb; rw [hf4 RJ (by decide) (by decide)]; exact hJ a ha b hb
  have hV4 : ∀ a < Nh, ∀ b < Nh, matOf σ4 RV N a b = V a b := by
    intro a ha b hb; rw [hf4 RV (by decide) (by decide)]; exact hV3 a ha b hb
  -- S' = T Jᵀ
  have F5 := mfill_mat' E RS (mmulT RT RJ) σ4 Nh N (by decide) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
    (by rw [h4p, h3p]; exact h2B) (by rw [h4p, h3p]; exact h2Nh) (by rw [h4p, h3p]; exact h2N)
    (by rw [h4p, h3p]; exact h2c1) (by rw [h4p, h3p]; exact h2c2) hNhN
  obtain ⟨σ5, hσ5⟩ : ∃ σ5, (mfill RS (mmulT RT RJ)).den E σ4 = σ5 := ⟨_, rfl⟩
  rw [hσ5] at F5
  obtain ⟨h5p, -, -, -, -, hv5, hf5⟩ := F5
  have hS5 : ∀ a < Nh, ∀ b < Nh, matOf σ5 RS N a b = mulTM Nh (mulM Nh J S) J a b := by
    intro a ha b hb
    rw [hv5 a ha b hb, mmulT_den2 σ4 RT RJ N Nh a b (by rw [h4p, h3p]; exact h2N)
      (by rw [h4p, h3p]; exact h2Nh)]
    exact mulTM_congr hT4 hJ4 a ha b hb
  have hJ5 : ∀ a < Nh, ∀ b < Nh, matOf σ5 RJ N a b = J a b := by
    intro a ha b hb; rw [hf5 RJ (by decide) (by decide)]; exact hJ4 a ha b hb
  have hV5 : ∀ a < Nh, ∀ b < Nh, matOf σ5 RV N a b = V a b := by
    intro a ha b hb; rw [hf5 RV (by decide) (by decide)]; exact hV4 a ha b hb
  -- T = J V
  have F6 := mfill_mat' E RT (mmul RJ RV) σ5 Nh N (by decide) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
    (by rw [h5p, h4p, h3p]; exact h2B) (by rw [h5p, h4p, h3p]; exact h2Nh)
    (by rw [h5p, h4p, h3p]; exact h2N) (by rw [h5p, h4p, h3p]; exact h2c1)
    (by rw [h5p, h4p, h3p]; exact h2c2) hNhN
  obtain ⟨σ6, hσ6⟩ : ∃ σ6, (mfill RT (mmul RJ RV)).den E σ5 = σ6 := ⟨_, rfl⟩
  rw [hσ6] at F6
  obtain ⟨h6p, -, -, -, -, hv6, hf6⟩ := F6
  have hT6 : ∀ a < Nh, ∀ b < Nh, matOf σ6 RT N a b = mulM Nh J V a b := by
    intro a ha b hb
    rw [hv6 a ha b hb, mmul_den2 σ5 RJ RV N Nh a b (by rw [h5p, h4p, h3p]; exact h2N)
      (by rw [h5p, h4p, h3p]; exact h2Nh)]
    exact mulM_congr hJ5 hV5 a ha b hb
  -- V' = T
  have F7 := mfill_mat' E RV (mat RT (.var pc1) (.var pc2)) σ6 Nh N (by decide) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
    (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by rw [h6p, h5p, h4p, h3p]; exact h2B) (by rw [h6p, h5p, h4p, h3p]; exact h2Nh)
    (by rw [h6p, h5p, h4p, h3p]; exact h2N) (by rw [h6p, h5p, h4p, h3p]; exact h2c1)
    (by rw [h6p, h5p, h4p, h3p]; exact h2c2) hNhN
  obtain ⟨σ7, hσ7⟩ : ∃ σ7, (mfill RV (mat RT (.var pc1) (.var pc2))).den E σ6 = σ7 := ⟨_, rfl⟩
  rw [hσ7] at F7
  obtain ⟨-, -, -, -, -, hv7, hf7⟩ := F7
  have hstep : jacobiStep.den E τ =
      (mfill RV (mat RT (.var pc1) (.var pc2))).den E ((mfill RT (mmul RJ RV)).den E
        ((mfill RS (mmulT RT RJ)).den E ((mfill RT (mmul RJ RS)).den E
          ((mfill RJ jexpr).den E (rotParams.den E (pivot.den E τ)))))) := rfl
  rw [hstep, hσ2, hσ3, hσ4, hσ5, hσ6, hσ7]
  have hjs : jacStepM Nh S V = (mulTM Nh (mulM Nh J S) J, mulM Nh J V) := by
    simp only [jacStepM, hP, hQ, hJdef]
  rw [hjs]
  intro a ha b hb
  refine ⟨?_, ?_⟩
  · rw [hf7 RS (by decide) (by decide), hf6 RS (by decide) (by decide)]
    exact hS5 a ha b hb
  · rw [hv7 a ha b hb, mat_den2 σ6 RT N a b (by rw [h6p, h5p, h4p, h3p]; exact h2N)]
    exact hT6 a ha b hb

/-! ### The Jacobi loop -/

theorem matOf_upd (τ : State) (q : ℕ) (v : ℤ) (hq : q ≠ PB) (j N : ℕ) :
    matOf { τ with ptrs := Function.update τ.ptrs q v } j N = matOf τ j N := by
  funext x y; exact rd_ptrs_upd τ q v hq j _

theorem loopStep_ptrs (f : State → State) (p : ℕ) (τ : State) (q : ℕ) (hq : q ≠ p) :
    (HS.loopStep f p τ).ptrs q = (f τ).ptrs q := by
  show Function.update (f τ).ptrs p ((f τ).ptrs p + 1) q = _
  rw [Function.update_of_ne hq]

theorem loopStep_ptrs_self (f : State → State) (p : ℕ) (τ : State) :
    (HS.loopStep f p τ).ptrs p = (f τ).ptrs p + 1 := by
  show Function.update (f τ).ptrs p ((f τ).ptrs p + 1) p = _
  rw [Function.update_self]

theorem loopStep_matOf (f : State → State) (p : ℕ) (τ : State) (hp : p ≠ PB) (j N : ℕ) :
    matOf (HS.loopStep f p τ) j N = matOf (f τ) j N :=
  matOf_upd (f τ) p _ hp j N

theorem loopStep_mem (f : State → State) (p : ℕ) (τ : State) : (HS.loopStep f p τ).mem = (f τ).mem := rfl

theorem loopStep_regs (f : State → State) (p : ℕ) (τ : State) :
    (HS.loopStep f p τ).regs = (f τ).regs := rfl

theorem loopEnd_eq (f : State → State) (p n : ℕ) (σ : State) :
    HS.loopEnd f p n σ = { HS.loopIt f p n σ with ptrs := Function.update (HS.loopIt f p n σ).ptrs p 0 } :=
  rfl

theorem loop_den_eq (E : Env) (p : ℕ) (n : NE) (a : HS) (σ : State) :
    (HS.loop p n a).den E σ = HS.loopEnd (a.den E) p (n.den σ ev0) σ := rfl

theorem jacLoop_den (E : Env) (σ : State) (N Nh tJ : ℕ) (hB : σ.ptrs PB < 0) (hN : σ.ptrs pN = N)
    (hNh : σ.ptrs pNh = Nh) (hc1 : σ.ptrs pc1 = 0) (hc2 : σ.ptrs pc2 = 0) (hNhN : Nh ≤ N)
    (h2 : 2 ≤ Nh) (htJ : σ.ptrs ptJ = tJ) :
    ∀ a < Nh, ∀ b < Nh,
      matOf ((HS.loop pit (.var ptJ) jacobiStep).den E σ) RS N a b =
        (jacM Nh (matOf σ RS N) (matOf σ RV N) tJ).1 a b ∧
      matOf ((HS.loop pit (.var ptJ) jacobiStep).den E σ) RV N a b =
        (jacM Nh (matOf σ RS N) (matOf σ RV N) tJ).2 a b := by
  obtain ⟨S0, hS0⟩ : ∃ S0, matOf σ RS N = S0 := ⟨_, rfl⟩
  obtain ⟨V0, hV0⟩ : ∃ V0, matOf σ RV N = V0 := ⟨_, rfl⟩
  rw [hS0, hV0]
  have hinv := loopIt_inv (jacobiStep.den E) pit σ
    (fun c τ => τ.ptrs PB = σ.ptrs PB ∧ τ.ptrs pN = N ∧ τ.ptrs pNh = Nh ∧
      τ.ptrs pc1 = 0 ∧ τ.ptrs pc2 = 0 ∧ τ.ptrs pit = c ∧
      (∀ a < Nh, ∀ b < Nh, matOf τ RS N a b = (jacM Nh S0 V0 c).1 a b ∧
        matOf τ RV N a b = (jacM Nh S0 V0 c).2 a b)) tJ
    ⟨by simp [Function.update_apply, PB], by simp [Function.update_apply, hN],
      by simp [Function.update_apply, hNh], by simp [Function.update_apply, hc1],
      by simp [Function.update_apply, hc2], by simp,
      fun a _ b _ => by
        rw [matOf_upd σ pit 0 (by decide), matOf_upd σ pit 0 (by decide), hS0, hV0]
        exact ⟨rfl, rfl⟩⟩
    (fun c _ τ hτ => by
      obtain ⟨hτB, hτN, hτNh, hτ1, hτ2, hτit, hτm⟩ := hτ
      have hB' : τ.ptrs PB < 0 := by rw [hτB]; exact hB
      have hJS := jacobiStep_den E τ N Nh hB' hτN hτNh hτ1 hτ2 hNhN
      have hpw : ∀ q, jacobiStep.PW q → (jacobiStep.den E τ).ptrs q = τ.ptrs q :=
        fun q hq => HS.pw_den E jacobiStep q hq τ
      have hz1 := den_ptrs_zero E pc1 jacobiStep (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ hτ1
      have hz2 := den_ptrs_zero E pc2 jacobiStep (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) τ hτ2
      have e1 := hpw PB (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
      have e2 := hpw pN (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
      have e3 := hpw pNh (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
      have e4 := hpw pit (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [loopStep_ptrs _ _ _ _ (by decide), e1, hτB]
      · rw [loopStep_ptrs _ _ _ _ (by decide), e2, hτN]
      · rw [loopStep_ptrs _ _ _ _ (by decide), e3, hτNh]
      · rw [loopStep_ptrs _ _ _ _ (by decide), hz1]
      · rw [loopStep_ptrs _ _ _ _ (by decide), hz2]
      · rw [loopStep_ptrs_self, e4, hτit]; push_cast; ring
      · intro a ha b hb
        rw [loopStep_matOf _ _ _ (by decide), loopStep_matOf _ _ _ (by decide), (hJS a ha b hb).1,
          (hJS a ha b hb).2]
        exact jacStepM_congr h2 (fun a ha b hb => (hτm a ha b hb).1)
          (fun a ha b hb => (hτm a ha b hb).2) a ha b hb) tJ le_rfl
  have htJ' : (NE.var ptJ).den σ ev0 = tJ := by simp [NE.den, htJ]
  rw [loop_den_eq, htJ', loopEnd_eq]
  intro a ha b hb
  rw [matOf_upd _ pit 0 (by decide), matOf_upd _ pit 0 (by decide)]
  exact hinv.2.2.2.2.2.2 a ha b hb

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem6` -/

section

/-!
# Semantics of the program pieces, part 6: moment fill, identity fill, selection
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! ### The clipped moment matrix -/

/-- Clipping to `[-L, L]` in the program's form. -/
def clipF (L y : ℝ) : ℝ := if y - L ≤ 0 then (if y + L ≤ 0 then -L else y) else L

theorem sexpr_den2 (τ : State) (n N a b : ℕ) (hn : τ.ptrs pn = n) (hN : τ.ptrs pN = N) :
    sexpr.den { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } ev0 =
      (∑ t ∈ Finset.range n, rd τ RPS t *
        (clipF (τ.regs rL) (rd τ RZ1 (t * N + a) * rd τ RZ2 (t * N + b)) +
          clipF (τ.regs rL) (rd τ RZ1 (t * N + b) * rd τ RZ2 (t * N + a)))) / (2 * n) := by
  have hPB : Function.update (Function.update τ.ptrs pc1 a) pc2 b PB = τ.ptrs PB := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have hpn : Function.update (Function.update τ.ptrs pc1 a) pc2 b pn = n := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hn]
  have hpN : Function.update (Function.update τ.ptrs pc1 a) pc2 b pN = N := by
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hN]
  have hp1 : Function.update (Function.update τ.ptrs pc1 a) pc2 b pc1 = a := by
    rw [Function.update_of_ne (by decide), Function.update_self]
  have hp2 : Function.update (Function.update τ.ptrs pc1 a) pc2 b pc2 = b := by
    rw [Function.update_self]
  simp only [sexpr, clip, zv, RE.den, NE.den, cons, hPB, hpn, hpN, hp1, hp2, Int.toNat_natCast,
    Rat.cast_ofNat, Rat.cast_zero, zero_sub]
  rfl

theorem idexpr_den2 (τ : State) (a b : ℕ) :
    (eqv (.var pc1) (.var pc2) (.lit 1)).den
      { τ with ptrs := Function.update (Function.update τ.ptrs pc1 a) pc2 b } ev0 =
      if a = b then 1 else 0 := by
  rw [← eqF_eq]
  simp [eqv, RE.den, NE.den, eqF]

/-! ### Selection -/

/-- The selected indices among the first `i`: those with `S_jj > θ`, at most `k`. -/
def selL (S : ℕ → ℕ → ℝ) (θ : ℝ) (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => if S i i - θ ≤ 0 then selL S θ k i
      else if k ≤ (selL S θ k i).length then selL S θ k i else selL S θ k i ++ [i]

theorem selL_length_le (S : ℕ → ℕ → ℝ) (θ : ℝ) (k : ℕ) : ∀ i, (selL S θ k i).length ≤ k := by
  intro i
  induction i with
  | zero => simp [selL]
  | succ i ih =>
    simp only [selL]
    split_ifs with h1 h2
    · exact ih
    · exact ih
    · simp; omega

/-- The selection loop body. -/
def selBody : HS :=
  .ifle (.sub (mat RS (.var pix) (.var pix)) (.var rth)) .skip
      (.ifn (.var pk) (.var pcnt) .skip
        (.seq (.loop pc1 (.var pNh)
            (.cset (.add (.add (.add (blk (.var pH)) (.lit 1)) (.mul (.var pcnt) (.var pN)))
              (.var pc1)) (mat RV (.var pix) (.var pc1))))
          (.pset pcnt (.add (.var pcnt) (.lit 1)))))

theorem select_eq : select = seqs [.pset pcnt (.lit 0), .loop pix (.var pNh) selBody,
    .cset (blk (.var pH)) (.nat (.var pcnt)), .pset prp (.var pcnt)] := rfl

/-- The invariant of the selection loop. -/
structure SelInv (σ : State) (S V : ℕ → ℕ → ℝ) (θ : ℝ) (k N Nh B0 : ℕ) (i : ℕ) (τ : State) :
    Prop where
  cnt : τ.ptrs pcnt = (selL S θ k i).length
  ix : τ.ptrs pix = i
  ptrs : ∀ q, q ≠ pcnt → q ≠ pix → τ.ptrs q = σ.ptrs q
  regs : τ.regs = σ.regs
  gused : τ.gused = σ.gused
  calls : τ.calls = σ.calls
  neg : ∀ z : ℤ, z < 0 → τ.mem z = σ.mem z
  rows : ∀ r < (selL S θ k i).length, ∀ c < Nh,
    τ.mem ((B0 + 1 + r * N + c : ℕ) : ℤ) = V ((selL S θ k i).getD r 0) c
  other : ∀ z : ℕ, (∀ r < (selL S θ k i).length, ∀ c < Nh, z ≠ B0 + 1 + r * N + c) →
    τ.mem z = σ.mem z

theorem matOf_neg (σ τ : State) (hB : σ.ptrs PB < 0) (hp : τ.ptrs PB = σ.ptrs PB)
    (hn : ∀ z : ℤ, z < 0 → τ.mem z = σ.mem z) (j N : ℕ) : matOf τ j N = matOf σ j N := by
  funext a b
  show τ.mem (cell (τ.ptrs PB) j (a * N + b)) = σ.mem (cell (σ.ptrs PB) j (a * N + b))
  rw [hp]
  exact hn _ (lt_of_le_of_lt (cell_le _ _ _) hB)

theorem selL_succ_skip (S : ℕ → ℕ → ℝ) (θ : ℝ) (k i : ℕ)
    (h : S i i - θ ≤ 0 ∨ k ≤ (selL S θ k i).length) : selL S θ k (i + 1) = selL S θ k i := by
  simp only [selL]
  rcases h with h | h
  · rw [if_pos h]
  · split_ifs <;> rfl

theorem selL_succ_add (S : ℕ → ℕ → ℝ) (θ : ℝ) (k i : ℕ) (h1 : ¬ S i i - θ ≤ 0)
    (h2 : ¬ k ≤ (selL S θ k i).length) : selL S θ k (i + 1) = selL S θ k i ++ [i] := by
  simp only [selL, if_neg h1, if_neg h2]

theorem rowcell_ne {N Nh r r' c c' : ℕ} (hNh : Nh ≤ N) (hc : c < Nh) (hc' : c' < Nh) (hr : r < r') :
    r * N + c ≠ r' * N + c' := by
  have h1 : (r + 1) * N ≤ r' * N := Nat.mul_le_mul_right _ hr
  have h2 : r * N + c < (r + 1) * N := by rw [Nat.succ_mul]; omega
  omega

theorem getD_append_lt (l : List ℕ) (x r : ℕ) (h : r < l.length) :
    (l ++ [x]).getD r 0 = l.getD r 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq (l : List ℕ) (x : ℕ) : (l ++ [x]).getD l.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

theorem selBody_step (E : Env) (σ τ : State) (S V : ℕ → ℕ → ℝ) (θ : ℝ) (k N Nh H i : ℕ)
    (hI : SelInv σ S V θ k N Nh (H * (1 + k * N)) i τ) (hσB : σ.ptrs PB < 0)
    (hk : σ.ptrs pk = k) (hN : σ.ptrs pN = N) (hNh : σ.ptrs pNh = Nh) (hH : σ.ptrs pH = H)
    (hth : σ.regs rth = θ) (hc1 : σ.ptrs pc1 = 0) (hS : matOf σ RS N = S) (hV : matOf σ RV N = V)
    (hNhN : Nh ≤ N) :
    SelInv σ S V θ k N Nh (H * (1 + k * N)) (i + 1) (HS.loopStep (selBody.den E) pix τ) := by
  obtain ⟨len, hlen⟩ : ∃ len, (selL S θ k i).length = len := ⟨_, rfl⟩
  have hτp : ∀ q, q ≠ pcnt → q ≠ pix → τ.ptrs q = σ.ptrs q := hI.ptrs
  have hτB : τ.ptrs PB = σ.ptrs PB := hτp PB (by decide) (by decide)
  have hmatτ : ∀ j, matOf τ j N = matOf σ j N := fun j => matOf_neg σ τ hσB hτB hI.neg j N
  have hτN : τ.ptrs pN = N := by rw [hτp pN (by decide) (by decide)]; exact hN
  have hcond : (RE.sub (mat RS (.var pix) (.var pix)) (.var rth)).den τ ev0 = S i i - θ := by
    show (mat RS (.var pix) (.var pix)).den τ ev0 - τ.regs rth = _
    rw [mat_den τ RS N hτN (.var pix) (.var pix) i i
      (by simp [NE.den, hI.ix]) (by simp [NE.den, hI.ix]), hmatτ, hS, hI.regs, hth]
  have keep : ∀ τ' : State, selBody.den E τ = τ' → (∀ q, q ≠ pix → τ'.ptrs q = τ.ptrs q) →
      τ'.mem = τ.mem → τ'.regs = τ.regs → τ'.gused = τ.gused → τ'.calls = τ.calls →
      selL S θ k (i + 1) = selL S θ k i →
      SelInv σ S V θ k N Nh (H * (1 + k * N)) (i + 1) (HS.loopStep (selBody.den E) pix τ) := by
    intro τ' he hp hm hr hg hc hsel
    have hpix : τ'.ptrs pix = τ.ptrs pix := by
      rw [← he]; exact HS.pw_den E selBody pix (by simp [selBody, HS.PW]) τ
    refine ⟨?_, ?_, fun q h1 h2 => ?_, ?_, ?_, ?_, fun z hz => ?_, fun r hr' c hc' => ?_,
      fun z hz => ?_⟩
    · rw [loopStep_ptrs _ _ _ _ (by decide), he, hp pcnt (by decide), hI.cnt, hsel]
    · rw [loopStep_ptrs_self, he, hpix, hI.ix]; push_cast; ring
    · rw [loopStep_ptrs _ _ _ _ h2, he, hp q h2]; exact hτp q h1 h2
    · rw [loopStep_regs, he, hr, hI.regs]
    · show (selBody.den E τ).gused = _; rw [he, hg, hI.gused]
    · show (selBody.den E τ).calls = _; rw [he, hc, hI.calls]
    · rw [loopStep_mem, he, hm]; exact hI.neg z hz
    · rw [loopStep_mem, he, hm]; rw [hsel] at hr' ⊢; exact hI.rows r hr' c hc'
    · rw [loopStep_mem, he, hm]; rw [hsel] at hz; exact hI.other z hz
  by_cases h1 : S i i - θ ≤ 0
  · have e : selBody.den E τ = τ := by
      unfold selBody; rw [den_ifle_pos (by rw [hcond]; exact h1)]; rfl
    exact keep τ e (fun _ _ => rfl) rfl rfl rfl rfl (selL_succ_skip S θ k i (Or.inl h1))
  have hkτ : (NE.var pk).den τ ev0 = k := by
    simp [NE.den, hτp pk (by decide) (by decide), hk]
  have hcτ : (NE.var pcnt).den τ ev0 = len := by simp [NE.den, hI.cnt, hlen]
  by_cases h2 : k ≤ len
  · have e : selBody.den E τ = τ := by
      unfold selBody
      rw [den_ifle_neg (by rw [hcond]; exact h1), den_ifn_pos (by rw [hkτ, hcτ]; exact h2)]; rfl
    exact keep τ e (fun _ _ => rfl) rfl rfl rfl rfl
      (selL_succ_skip S θ k i (Or.inr (by rw [hlen]; exact h2)))
  -- a new row
  set off : NE := .add (.add (blk (.var pH)) (.lit 1)) (.mul (.var pcnt) (.var pN)) with hoff
  have hoffv : off.den τ ev0 = H * (1 + k * N) + 1 + len * N := by
    simp [hoff, blk, NE.den, hτp pH (by decide) (by decide), hH, hτp pk (by decide) (by decide), hk,
      hτN, hI.cnt, hlen]
  have hcf := den_cfill1 E pc1 (.var pNh) off (mat RV (.var pix) (.var pc1)) τ
    (by rw [hτp pc1 (by decide) (by decide)]; exact hc1) (by simp [hoff, blk, NE.NoVar])
    (fun c _ m' hm' => by
      simp only [mat, ix, RE.den, NE.den]
      apply hm'
      have hB' : Function.update τ.ptrs pc1 (c : ℤ) PB < 0 := by
        rw [Function.update_of_ne (by decide), hτB]; exact hσB
      exact lt_of_lt_of_le (lt_of_le_of_lt (cell_le _ _ _) hB') (by positivity))
  have hNhτ : (NE.var pNh).den τ ev0 = Nh := by
    simp [NE.den, hτp pNh (by decide) (by decide), hNh]
  rw [hNhτ, hoffv] at hcf
  have hval : ∀ c : ℕ, (mat RV (.var pix) (.var pc1)).den
      { τ with ptrs := Function.update τ.ptrs pc1 (c : ℤ) } ev0 = V i c := by
    intro c
    have hpN : ({ τ with ptrs := Function.update τ.ptrs pc1 (c : ℤ) } : State).ptrs pN = N := by
      show Function.update τ.ptrs pc1 (c : ℤ) pN = N
      rw [Function.update_of_ne (by decide)]; exact hτN
    have hpix : ({ τ with ptrs := Function.update τ.ptrs pc1 (c : ℤ) } : State).ptrs pix = i := by
      show Function.update τ.ptrs pc1 (c : ℤ) pix = i
      rw [Function.update_of_ne (by decide)]; exact hI.ix
    have hpc : ({ τ with ptrs := Function.update τ.ptrs pc1 (c : ℤ) } : State).ptrs pc1 = c := by
      show Function.update τ.ptrs pc1 (c : ℤ) pc1 = c
      rw [Function.update_self]
    rw [mat_den _ RV N hpN (.var pix) (.var pc1) i c
      (by simp only [NE.den]; rw [Function.update_of_ne (by decide), hI.ix]; simp)
      (by simp only [NE.den]; rw [Function.update_self]; simp),
      matOf_upd τ pc1 _ (by decide), hmatτ, hV]
  set M := fillR τ.mem (fun c => (((H * (1 + k * N) + 1 + len * N + c : ℕ)) : ℤ))
    (fun c => (mat RV (.var pix) (.var pc1)).den { τ with ptrs := Function.update τ.ptrs pc1 c } ev0)
    Nh with hM
  obtain ⟨τ2, he⟩ : ∃ τ2, selBody.den E τ = τ2 := ⟨_, rfl⟩
  have e2 : τ2 = { ({ τ with mem := M } : State) with
      ptrs := Function.update τ.ptrs pcnt ((len + 1 : ℕ) : ℤ) } := by
    rw [← he]
    unfold selBody
    rw [den_ifle_neg (by rw [hcond]; exact h1), den_ifn_neg (by rw [hkτ, hcτ]; exact h2)]
    show (HS.pset pcnt (.add (.var pcnt) (.lit 1))).den E
      ((HS.loop pc1 (.var pNh) (.cset (.add off (.var pc1)) (mat RV (.var pix) (.var pc1)))).den E τ) = _
    rw [hcf]
    simp [HS.den, NE.den, hI.cnt, hlen]
  have hsel := selL_succ_add S θ k i h1 (by rw [hlen]; exact h2)
  have hp2 : ∀ q, q ≠ pcnt → τ2.ptrs q = τ.ptrs q := by
    intro q hq; rw [e2]; exact Function.update_of_ne hq _ _
  have hpix : τ2.ptrs pix = τ.ptrs pix := hp2 pix (by decide)
  have hm2 : τ2.mem = M := by rw [e2]
  refine ⟨?_, ?_, fun q h1 h2 => ?_, ?_, ?_, ?_, fun z hz => ?_, fun r hr' c hc' => ?_,
    fun z hz => ?_⟩
  · rw [loopStep_ptrs _ _ _ _ (by decide), he, e2, hsel]
    simp [hlen]
  · rw [loopStep_ptrs_self, he, hpix, hI.ix]; push_cast; ring
  · rw [loopStep_ptrs _ _ _ _ h2, he, hp2 q h1]; exact hτp q h1 h2
  · rw [loopStep_regs, he, e2]; exact hI.regs
  · show (selBody.den E τ).gused = _; rw [he, e2]; exact hI.gused
  · show (selBody.den E τ).calls = _; rw [he, e2]; exact hI.calls
  · rw [loopStep_mem, he, hm2, hM, fillR_other _ _ _ _ _ fun c _ h => by omega]
    exact hI.neg z hz
  · rw [loopStep_mem, he, hm2, hM, hsel]
    rw [hsel, List.length_append, hlen, List.length_singleton] at hr'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with hr | hr
    · rw [fillR_other _ _ _ _ _ fun c'' hc'' h => rowcell_ne hNhN hc' hc'' hr (by
        have := Nat.cast_injective h; omega)]
      rw [getD_append_lt _ _ _ (by rw [hlen]; exact hr)]
      exact hI.rows r (by rw [hlen]; exact hr) c hc'
    · rw [hr]
      rw [fillR_get τ.mem (fun c => (((H * (1 + k * N) + 1 + len * N + c : ℕ)) : ℤ)) _ Nh
        (fun a _ b _ h => by have := Nat.cast_injective h; omega) c hc']
      show (mat RV (.var pix) (.var pc1)).den { τ with ptrs := Function.update τ.ptrs pc1 (c : ℤ) } ev0
        = _
      rw [hval c, ← hlen, getD_append_eq]
  · rw [loopStep_mem, he, hm2, hM]
    rw [hsel, List.length_append, hlen, List.length_singleton] at hz
    rw [fillR_other _ _ _ _ _ fun c hc h => hz len (by omega) c hc (by exact_mod_cast h)]
    exact hI.other z fun r hr c hc => hz r (by rw [hlen] at hr; omega) c hc

theorem select_den (E : Env) (σ : State) (k N Nh H : ℕ) (θ : ℝ)
    (hB : σ.ptrs PB < 0) (hk : σ.ptrs pk = k) (hN : σ.ptrs pN = N) (hNh : σ.ptrs pNh = Nh)
    (hH : σ.ptrs pH = H) (hth : σ.regs rth = θ) (hc1 : σ.ptrs pc1 = 0) (hix : σ.ptrs pix = 0)
    (hNhN : Nh ≤ N) :
    (select.den E σ).mem ((H * (1 + k * N) : ℕ) : ℤ) = ((selL (matOf σ RS N) θ k Nh).length : ℝ) ∧
    (∀ r < (selL (matOf σ RS N) θ k Nh).length, ∀ c < Nh,
      (select.den E σ).mem ((H * (1 + k * N) + 1 + r * N + c : ℕ) : ℤ) =
        matOf σ RV N ((selL (matOf σ RS N) θ k Nh).getD r 0) c) ∧
    (∀ z : ℕ, z ≠ H * (1 + k * N) → (∀ r < (selL (matOf σ RS N) θ k Nh).length, ∀ c < Nh,
      z ≠ H * (1 + k * N) + 1 + r * N + c) → (select.den E σ).mem z = σ.mem z) ∧
    (∀ z : ℤ, z < 0 → (select.den E σ).mem z = σ.mem z) ∧
    (select.den E σ).ptrs prp = (selL (matOf σ RS N) θ k Nh).length ∧
    (∀ q, q ≠ prp → q ≠ pcnt → (select.den E σ).ptrs q = σ.ptrs q) ∧
    (select.den E σ).regs = σ.regs ∧ (select.den E σ).gused = σ.gused ∧
    (select.den E σ).calls = σ.calls := by
  obtain ⟨S, hS⟩ : ∃ S, matOf σ RS N = S := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, matOf σ RV N = V := ⟨_, rfl⟩
  rw [hS, hV]
  have hsel : select.den E σ = (HS.pset prp (.var pcnt)).den E
      ((HS.cset (blk (.var pH)) (.nat (.var pcnt))).den E
        ((HS.loop pix (.var pNh) selBody).den E ((HS.pset pcnt (.lit 0)).den E σ))) := rfl
  have h0 : SelInv σ S V θ k N Nh (H * (1 + k * N)) 0
      { (HS.pset pcnt (.lit 0)).den E σ with
        ptrs := Function.update ((HS.pset pcnt (.lit 0)).den E σ).ptrs pix 0 } := by
    refine ⟨?_, ?_, fun q h1 h2 => ?_, rfl, rfl, rfl, fun z _ => rfl, fun r hr => ?_, fun z _ => rfl⟩
    · simp [HS.den, NE.den, selL, Function.update_apply]
    · simp [HS.den, Function.update_apply]
    · show Function.update (Function.update σ.ptrs pcnt _) pix 0 q = _
      rw [Function.update_of_ne h2, Function.update_of_ne h1]
    · simp [selL] at hr
  have hinv := loopIt_inv (selBody.den E) pix ((HS.pset pcnt (.lit 0)).den E σ)
    (fun i τ => SelInv σ S V θ k N Nh (H * (1 + k * N)) i τ) Nh h0
    (fun i _ τ hτ => selBody_step E σ τ S V θ k N Nh H i hτ hB hk hN hNh hH hth hc1 hS hV hNhN)
    Nh le_rfl
  have hNh0 : (NE.var pNh).den ((HS.pset pcnt (.lit 0)).den E σ) ev0 = Nh := by
    simp [HS.den, NE.den, Function.update_apply, hNh]
  obtain ⟨τL, hτL⟩ : ∃ τL, HS.loopIt (selBody.den E) pix Nh ((HS.pset pcnt (.lit 0)).den E σ) = τL :=
    ⟨_, rfl⟩
  rw [hτL] at hinv
  obtain ⟨len, hlen⟩ : ∃ len, (selL S θ k Nh).length = len := ⟨_, rfl⟩
  have hp : ∀ q, q ≠ pcnt → q ≠ pix → τL.ptrs q = σ.ptrs q := hinv.ptrs
  -- the end of the loop
  obtain ⟨τE, hτE⟩ : ∃ τE, (HS.loop pix (.var pNh) selBody).den E ((HS.pset pcnt (.lit 0)).den E σ) = τE :=
    ⟨_, rfl⟩
  have hEp : τE.ptrs = Function.update τL.ptrs pix 0 := by
    rw [← hτE, loop_den_eq, hNh0, loopEnd_eq, hτL]
  have hEm : τE.mem = τL.mem := by rw [← hτE, loop_den_eq, hNh0, loopEnd_eq, hτL]
  have hEr : τE.regs = τL.regs := by rw [← hτE, loop_den_eq, hNh0, loopEnd_eq, hτL]
  have hEg : τE.gused = τL.gused := by rw [← hτE, loop_den_eq, hNh0, loopEnd_eq, hτL]
  have hEc : τE.calls = τL.calls := by rw [← hτE, loop_den_eq, hNh0, loopEnd_eq, hτL]
  have hEq : ∀ q, q ≠ pix → τE.ptrs q = τL.ptrs q := by
    intro q hq; rw [hEp, Function.update_of_ne hq]
  have hb : (blk (.var pH)).den τE ev0 = H * (1 + k * N) := by
    simp only [blk, NE.den]
    rw [hEq pH (by decide), hEq pk (by decide), hEq pN (by decide), hp pH (by decide) (by decide),
      hp pk (by decide) (by decide), hp pN (by decide) (by decide), hH, hk, hN]
    simp
  have hc : (NE.var pcnt).den τE ev0 = len := by
    simp only [NE.den]
    rw [hEq pcnt (by decide), hinv.cnt, hlen]
    simp
  -- the count cell and the rows pointer
  obtain ⟨τC, hτC⟩ : ∃ τC, (HS.cset (blk (.var pH)) (.nat (.var pcnt))).den E τE = τC := ⟨_, rfl⟩
  have hCm : τC.mem = Function.update τE.mem ((H * (1 + k * N) : ℕ) : ℤ) (len : ℝ) := by
    rw [← hτC]
    show Function.update τE.mem (((blk (.var pH)).den τE ev0 : ℕ) : ℤ)
      (((NE.var pcnt).den τE ev0 : ℕ) : ℝ) = _
    rw [hb, hc]
  have hCp : τC.ptrs = τE.ptrs := by rw [← hτC]; rfl
  have hCr : τC.regs = τE.regs := by rw [← hτC]; rfl
  have hCg : τC.gused = τE.gused := by rw [← hτC]; rfl
  have hCc : τC.calls = τE.calls := by rw [← hτC]; rfl
  obtain ⟨τF, hτF⟩ : ∃ τF, (HS.pset prp (.var pcnt)).den E τC = τF := ⟨_, rfl⟩
  have hFp : τF.ptrs = Function.update τC.ptrs prp (len : ℤ) := by
    rw [← hτF]
    show Function.update τC.ptrs prp (((NE.var pcnt).den τC ev0 : ℕ) : ℤ) = _
    have : (NE.var pcnt).den τC ev0 = len := by
      rw [show (NE.var pcnt).den τC ev0 = (NE.var pcnt).den τE ev0 from by simp only [NE.den, hCp]]
      exact hc
    rw [this]
  have hFm : τF.mem = τC.mem := by rw [← hτF]; rfl
  have hFr : τF.regs = τC.regs := by rw [← hτF]; rfl
  have hFg : τF.gused = τC.gused := by rw [← hτF]; rfl
  have hFc : τF.calls = τC.calls := by rw [← hτF]; rfl
  have hfin : select.den E σ = τF := by rw [hsel, hτE, hτC, hτF]
  rw [hfin, hlen]
  have hm : τF.mem = Function.update τL.mem ((H * (1 + k * N) : ℕ) : ℤ) (len : ℝ) := by
    rw [hFm, hCm, hEm]
  refine ⟨?_, fun r hr c hc' => ?_, fun z hz1 hz2 => ?_, fun z hz => ?_, ?_, fun q h1 h2 => ?_,
    ?_, ?_, ?_⟩
  · rw [hm, Function.update_self]
  · rw [hm, Function.update_of_ne (by intro h; have := Nat.cast_injective h; omega)]
    exact hinv.rows r (by rw [hlen]; exact hr) c hc'
  · rw [hm, Function.update_of_ne (by intro h; exact hz1 (Nat.cast_injective h))]
    exact hinv.other z fun r hr => hz2 r (by rw [← hlen]; exact hr)
  · rw [hm, Function.update_of_ne (by intro h; rw [h] at hz; omega)]
    exact hinv.neg z hz
  · rw [hFp, Function.update_self]
  · rw [hFp, Function.update_of_ne h1, hCp]
    by_cases hq : q = pix
    · rw [hq, hEp, Function.update_self, hix]
    · rw [hEq q hq]; exact hp q h2 hq
  · rw [hFr, hCr, hEr]; exact hinv.regs
  · rw [hFg, hCg, hEg]; exact hinv.gused
  · rw [hFc, hCc, hEc]; exact hinv.calls

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem7` -/

section

/-!
# Semantics of the program pieces, part 7: one stage
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! ### The stage model -/

/-- The constants of the compression run. -/
structure SPrm where
  d : ℕ
  k : ℕ
  D : ℕ
  n : ℕ
  tJ : ℕ
  s2 : ℝ
  T : ℝ
  L : ℝ
  θ : ℝ

/-- The flat estimator vector `z_o[b]`, `b = c d + i`. -/
def zM (p : SPrm) (cellR X : ℕ → ℝ) (H o b : ℕ) : ℝ :=
  yV cellR X p.d p.k (p.k * p.d) o p.D H (b / p.d) * X ((o * p.D + H) * p.d + b % p.d)

/-- The clipped empirical moment matrix of stage `H + 1`. -/
def sHatM (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H : ℕ) (a b : ℕ) : ℝ :=
  (∑ t ∈ Finset.range p.n, gAL cellR (Xs t) p.d p.k (p.k * p.d) p.s2 p.T (H + 1) *
    (clipF p.L (zM p cellR (Xs t) H 1 a * zM p cellR (Xs t) H 2 b) +
      clipF p.L (zM p cellR (Xs t) H 1 b * zM p cellR (Xs t) H 2 a))) / (2 * p.n)

def idM (a b : ℕ) : ℝ := if a = b then 1 else 0

/-- The diagonalization of a stage (no rotation for dimension `≤ 1`). -/
def jacFinal (Nh tJ : ℕ) (S : ℕ → ℕ → ℝ) : (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ) :=
  if 2 ≤ Nh then jacM Nh S idM tJ else (S, idM)

def stNh (p : SPrm) (cellR : ℕ → ℝ) (H : ℕ) : ℕ := gRows cellR p.k (p.k * p.d) H * p.d

def stSV (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H : ℕ) : (ℕ → ℕ → ℝ) × (ℕ → ℕ → ℝ) :=
  jacFinal (stNh p cellR H) p.tJ (sHatM p cellR Xs H)

def stSel (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H : ℕ) : List ℕ :=
  selL (stSV p cellR Xs H).1 p.θ p.k (stNh p cellR H)

def stB0 (p : SPrm) (H : ℕ) : ℕ := H * (1 + p.k * (p.k * p.d))

/-- The description cells after stage `H + 1`. -/
def stageCells (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H : ℕ) (z : ℕ) : ℝ :=
  if z = stB0 p H then ((stSel p cellR Xs H).length : ℝ)
  else if stB0 p H + 1 ≤ z ∧ (z - (stB0 p H + 1)) / (p.k * p.d) < (stSel p cellR Xs H).length ∧
      (z - (stB0 p H + 1)) % (p.k * p.d) < stNh p cellR H then
    (stSV p cellR Xs H).2 ((stSel p cellR Xs H).getD ((z - (stB0 p H + 1)) / (p.k * p.d)) 0)
      ((z - (stB0 p H + 1)) % (p.k * p.d))
  else cellR z

/-! ### Congruence -/

theorem jacM_congr {n : ℕ} {S S' V V' : ℕ → ℕ → ℝ} (hn : 2 ≤ n)
    (hS : ∀ a < n, ∀ b < n, S a b = S' a b) (hV : ∀ a < n, ∀ b < n, V a b = V' a b) :
    ∀ t, ∀ a < n, ∀ b < n, (jacM n S V t).1 a b = (jacM n S' V' t).1 a b ∧
      (jacM n S V t).2 a b = (jacM n S' V' t).2 a b := by
  intro t
  induction t with
  | zero => intro a ha b hb; exact ⟨hS a ha b hb, hV a ha b hb⟩
  | succ t ih =>
    intro a ha b hb
    exact jacStepM_congr hn (fun a ha b hb => (ih a ha b hb).1) (fun a ha b hb => (ih a ha b hb).2)
      a ha b hb

theorem selL_congr {S S' : ℕ → ℕ → ℝ} (θ : ℝ) (k n : ℕ) (h : ∀ i < n, S i i = S' i i) :
    ∀ i ≤ n, selL S θ k i = selL S' θ k i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    simp only [selL]
    rw [ih (by omega), h i (by omega)]

theorem selL_lt (S : ℕ → ℕ → ℝ) (θ : ℝ) (k : ℕ) : ∀ i, ∀ x ∈ selL S θ k i, x < i := by
  intro i
  induction i with
  | zero => intro x hx; simp [selL] at hx
  | succ i ih =>
    intro x hx
    simp only [selL] at hx
    split_ifs at hx with h1 h2
    · exact Nat.lt_succ_of_lt (ih x hx)
    · exact Nat.lt_succ_of_lt (ih x hx)
    · rcases List.mem_append.1 hx with hx | hx
      · exact Nat.lt_succ_of_lt (ih x hx)
      · simp at hx; omega

theorem getD_lt_of_selL (S : ℕ → ℕ → ℝ) (θ : ℝ) (k i r : ℕ) (hr : r < (selL S θ k i).length) :
    (selL S θ k i).getD r 0 < i := by
  apply selL_lt S θ k i
  rw [List.getD_eq_getElem _ _ hr]
  exact List.getElem_mem hr

/-! ### The moment matrix after the sample loop -/

theorem stage_S (E : Env) (σ1 σ2 : State) (p : SPrm) (H OA : ℕ) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ)
    (hI : SLInv E σ1 p.d p.k (p.k * p.d) p.D (3 * p.D) H OA p.n σ2)
    (hc : (fun z : ℕ => σ1.mem z) = cellR) (hX : sView E σ1 (3 * p.D) p.d = Xs) (hd1 : 1 ≤ p.d)
    (hn : σ2.ptrs pn = p.n) (hN : σ2.ptrs pN = p.k * p.d) (hs2 : σ1.regs rs2 = p.s2)
    (hT : σ1.regs rT = p.T) (hL : σ2.regs rL = p.L) :
    ∀ a < stNh p cellR H, ∀ b < stNh p cellR H,
      sexpr.den { σ2 with ptrs := Function.update (Function.update σ2.ptrs pc1 a) pc2 b } ev0 =
        sHatM p cellR Xs H a b := by
  intro a ha b hb
  rw [sexpr_den2 σ2 p.n (p.k * p.d) a b hn hN, hL]
  unfold sHatM
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  have hz : ∀ x < stNh p cellR H,
      rd σ2 RZ1 (t * (p.k * p.d) + x) = zM p cellR (Xs t) H 1 x ∧
      rd σ2 RZ2 (t * (p.k * p.d) + x) = zM p cellR (Xs t) H 2 x := by
    intro x hx
    unfold stNh at hx
    have hxd : x / p.d < gRows (fun z : ℕ => σ1.mem z) p.k (p.k * p.d) H := by
      rw [hc]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)
    have hmod : x % p.d < p.d := Nat.mod_lt _ (by omega)
    have e : t * (p.k * p.d) + x / p.d * p.d + x % p.d = t * (p.k * p.d) + x := by
      rw [Nat.add_assoc, Nat.div_add_mod']
    have h1 := hI.z1 t ht (x / p.d) hxd (x % p.d) hmod
    have h2 := hI.z2 t ht (x / p.d) hxd (x % p.d) hmod
    rw [e, hc, hX] at h1 h2
    exact ⟨h1, h2⟩
  rw [hI.pass t ht, hc, hX, hs2, hT, (hz a ha).1, (hz b hb).1, (hz a ha).2, (hz b hb).2]

/-! ### One stage -/


/-- The Jacobi part of a stage. -/
def jacPart : HS := .ifn (.var pNh) (.lit 1) .skip (.loop pit (.var ptJ) jacobiStep)

theorem stageBody_eq (E : Env) (σ : State) : stageBody.den E σ =
    select.den E (jacPart.den E ((mfill RV (eqv (.var pc1) (.var pc2) (.lit 1))).den E
      ((mfill RS sexpr).den E ((HS.loop pt (.var pn) sampleBody).den E
        ((HS.pset pNh (.mul (.var prp) (.var pd))).den E σ))))) := rfl

theorem stageBody_den (E : Env) (σ : State) (p : SPrm) (H OA : ℕ)
    (hB : σ.ptrs PB < 0) (hd : σ.ptrs pd = p.d) (hk : σ.ptrs pk = p.k) (hN : σ.ptrs pN = p.k * p.d)
    (hD : σ.ptrs pD = p.D) (hm : σ.ptrs pm = 3 * p.D) (hH : σ.ptrs pH = H) (hOA : σ.ptrs pOA = OA)
    (hn : σ.ptrs pn = p.n) (htJ : σ.ptrs ptJ = p.tJ)
    (hrp : σ.ptrs prp = gRows (fun z : ℕ => σ.mem z) p.k (p.k * p.d) H)
    (hpt : σ.ptrs pt = 0) (h10 : σ.ptrs pc1 = 0) (h20 : σ.ptrs pc2 = 0) (hl0 : σ.ptrs pl = 0)
    (hyl : σ.ptrs pyl = 0) (hit : σ.ptrs pit = 0) (hix : σ.ptrs pix = 0)
    (hs2 : σ.regs rs2 = p.s2) (hT : σ.regs rT = p.T) (hL : σ.regs rL = p.L) (hth : σ.regs rth = p.θ)
    (hHD : H < p.D) (hOAb : (H + 1) * (1 + p.k * (p.k * p.d)) ≤ OA)
    (hrows : ∀ l ≤ H + 1, gRows (fun z : ℕ => σ.mem z) p.k (p.k * p.d) l ≤ p.k)
    (hout : p.d ≤ (E.chan 0).outDim) (hin : (E.chan 0).inDim = 0) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k) :
    (∀ z : ℕ, z < OA → (stageBody.den E σ).mem z =
      stageCells p (fun z : ℕ => σ.mem z) (sView E σ (3 * p.D) p.d) H z) ∧
    (stageBody.den E σ).ptrs prp =
      (stSel p (fun z : ℕ => σ.mem z) (sView E σ (3 * p.D) p.d) H).length ∧
    (∀ q, q ≠ prp → q ≠ pNh → q ≠ pRP → q ≠ pRN → q ≠ pyr → q ≠ pyn → q ≠ pP → q ≠ pQ → q ≠ pa →
      q ≠ pb → q ≠ pcnt → (stageBody.den E σ).ptrs q = σ.ptrs q) ∧
    (stageBody.den E σ).ptrs pNh = stNh p (fun z : ℕ => σ.mem z) H ∧
    (∀ x, x ≠ rg → x ≠ rPV → x ≠ rAL → x ≠ rLEV → x ≠ rbest → x ≠ rc → x ≠ rs → x ≠ rtheta →
      x ≠ rtt → (stageBody.den E σ).regs x = σ.regs x) ∧
    (stageBody.den E σ).gused = σ.gused + p.n * (3 * p.D * p.d) ∧
    (stageBody.den E σ).calls = Function.update σ.calls 0 (σ.calls 0 + p.n) := by
  obtain ⟨cells, hcells⟩ : ∃ cells : ℕ → ℝ, (fun z : ℕ => σ.mem z) = cells := ⟨_, rfl⟩
  obtain ⟨Xs, hXs⟩ : ∃ Xs, sView E σ (3 * p.D) p.d = Xs := ⟨_, rfl⟩
  rw [hcells, hXs]
  rw [hcells] at hrp hrows
  obtain ⟨R, hR⟩ : ∃ R, gRows cells p.k (p.k * p.d) H = R := ⟨_, rfl⟩
  rw [hR] at hrp
  have hRk : R ≤ p.k := by rw [← hR]; exact hrows H (by omega)
  have hNhdef : stNh p cells H = R * p.d := by rw [stNh, hR]
  rw [hNhdef]
  have hNhN : R * p.d ≤ p.k * p.d := Nat.mul_le_mul_right _ hRk
  -- σ1
  have e1 : (HS.pset pNh (.mul (.var prp) (.var pd))).den E σ =
      { σ with ptrs := Function.update σ.ptrs pNh ((R * p.d : ℕ) : ℤ) } := by
    simp only [HS.den, NE.den, hrp, hd, Int.toNat_natCast]
  obtain ⟨σ1, hσ1⟩ : ∃ σ1 : State, { σ with ptrs := Function.update σ.ptrs pNh ((R * p.d : ℕ) : ℤ) } = σ1 :=
    ⟨_, rfl⟩
  rw [hσ1] at e1
  have h1p : ∀ q, q ≠ pNh → σ1.ptrs q = σ.ptrs q := by
    intro q hq; rw [← hσ1]; exact Function.update_of_ne hq _ _
  have h1Nh : σ1.ptrs pNh = ((R * p.d : ℕ) : ℤ) := by rw [← hσ1]; simp
  have h1m : σ1.mem = σ.mem := by rw [← hσ1]
  have h1r : σ1.regs = σ.regs := by rw [← hσ1]
  have h1g : σ1.gused = σ.gused := by rw [← hσ1]
  have h1c : σ1.calls = σ.calls := by rw [← hσ1]
  have h1cells : (fun z : ℕ => σ1.mem z) = cells := by rw [h1m, hcells]
  have h1X : sView E σ1 (3 * p.D) p.d = Xs := by
    rw [← hXs]; funext t; simp only [sView, h1c, h1g, h1r]
  -- the sample loop
  obtain ⟨hI, h2pt⟩ := sampleLoop_den E σ1 p.d p.k (p.k * p.d) p.D (3 * p.D) H OA p.n
    (by rw [h1p PB (by decide)]; exact hB) (by rw [h1p pd (by decide)]; exact hd)
    (by rw [h1p pk (by decide)]; exact hk) (by rw [h1p pN (by decide)]; exact hN)
    (by rw [h1p pD (by decide)]; exact hD) (by rw [h1p pm (by decide)]; exact hm)
    (by rw [h1p pH (by decide)]; exact hH) (by rw [h1p pOA (by decide)]; exact hOA)
    (by rw [h1p pn (by decide)]; exact hn) (by rw [h1p pc1 (by decide)]; exact h10)
    (by rw [h1p pc2 (by decide)]; exact h20) (by rw [h1p pl (by decide)]; exact hl0)
    (by rw [h1p pyl (by decide)]; exact hyl) rfl rfl hHD hOAb
    (by rw [h1cells]; exact hrows) hout hin
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, (HS.loop pt (.var pn) sampleBody).den E σ1 = σ2 := ⟨_, rfl⟩
  rw [hσ2] at hI h2pt
  have h2p : ∀ q, q ≠ pt → q ≠ pc1 → q ≠ pc2 → q ≠ pl → q ≠ pRP → q ≠ pRN → q ≠ pyl → q ≠ pyr →
      q ≠ pyn → σ2.ptrs q = σ1.ptrs q := hI.ptrs
  have hq2 : ∀ q, q ≠ pNh → q ≠ pt → q ≠ pc1 → q ≠ pc2 → q ≠ pl → q ≠ pRP → q ≠ pRN → q ≠ pyl →
      q ≠ pyr → q ≠ pyn → σ2.ptrs q = σ.ptrs q := by
    intro q h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h2p q h1 h2 h3 h4 h5 h6 h7 h8 h9, h1p q h0]
  have h2B : σ2.ptrs PB < 0 := by
    rw [hq2 PB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hB
  have h2N : σ2.ptrs pN = ((p.k * p.d : ℕ) : ℤ) := by
    rw [hq2 pN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hN
  have h2Nh : σ2.ptrs pNh = ((R * p.d : ℕ) : ℤ) := by
    rw [h2p pNh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h1Nh
  have h2n : σ2.ptrs pn = p.n := by
    rw [hq2 pn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hn
  have h2L : σ2.regs rL = p.L := by
    rw [hI.regs rL (by decide) (by decide) (by decide) (by decide), h1r]; exact hL
  -- the moment matrix
  have F3 := mfill_mat' E RS sexpr σ2 (R * p.d) (p.k * p.d) (by decide) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB])
    h2B h2Nh h2N hI.c1 hI.c2 hNhN
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, (mfill RS sexpr).den E σ2 = σ3 := ⟨_, rfl⟩
  rw [hσ3] at F3
  obtain ⟨h3p, h3r, h3g, h3c, h3cells, hv3, hf3⟩ := F3
  have hS3 : ∀ a < R * p.d, ∀ b < R * p.d, matOf σ3 RS (p.k * p.d) a b = sHatM p cells Xs H a b := by
    intro a ha b hb
    rw [hv3 a ha b hb]
    exact stage_S E σ1 σ2 p H OA cells Xs hI h1cells h1X hd1 h2n h2N
      (by rw [h1r]; exact hs2) (by rw [h1r]; exact hT) h2L a (by rw [hNhdef]; exact ha) b
      (by rw [hNhdef]; exact hb)
  -- the identity
  have F4 := mfill_mat' E RV (eqv (.var pc1) (.var pc2) (.lit 1)) σ3 (R * p.d) (p.k * p.d)
    (by decide) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by rw [h3p]; exact h2B) (by rw [h3p]; exact h2Nh)
    (by rw [h3p]; exact h2N) (by rw [h3p]; exact hI.c1) (by rw [h3p]; exact hI.c2) hNhN
  obtain ⟨σ4, hσ4⟩ : ∃ σ4, (mfill RV (eqv (.var pc1) (.var pc2) (.lit 1))).den E σ3 = σ4 := ⟨_, rfl⟩
  rw [hσ4] at F4
  obtain ⟨h4p, h4r, h4g, h4c, h4cells, hv4, hf4⟩ := F4
  have hV4 : ∀ a < R * p.d, ∀ b < R * p.d, matOf σ4 RV (p.k * p.d) a b = idM a b := by
    intro a ha b hb; rw [hv4 a ha b hb, idexpr_den2]; rfl
  have hS4 : ∀ a < R * p.d, ∀ b < R * p.d, matOf σ4 RS (p.k * p.d) a b = sHatM p cells Xs H a b := by
    intro a ha b hb; rw [hf4 RS (by decide) (by decide)]; exact hS3 a ha b hb
  -- pointer facts at σ4
  have h4q : ∀ q, q ≠ pNh → q ≠ pt → q ≠ pc1 → q ≠ pc2 → q ≠ pl → q ≠ pRP → q ≠ pRN → q ≠ pyl →
      q ≠ pyr → q ≠ pyn → σ4.ptrs q = σ.ptrs q := by
    intro q h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h4p, h3p]; exact hq2 q h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h4B : σ4.ptrs PB < 0 := by rw [h4p, h3p]; exact h2B
  have h4N : σ4.ptrs pN = ((p.k * p.d : ℕ) : ℤ) := by rw [h4p, h3p]; exact h2N
  have h4Nh : σ4.ptrs pNh = ((R * p.d : ℕ) : ℤ) := by rw [h4p, h3p]; exact h2Nh
  have h4c1 : σ4.ptrs pc1 = 0 := by rw [h4p, h3p]; exact hI.c1
  have h4c2 : σ4.ptrs pc2 = 0 := by rw [h4p, h3p]; exact hI.c2
  have h4tJ : σ4.ptrs ptJ = p.tJ := by
    rw [h4q ptJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact htJ
  have h4it : σ4.ptrs pit = 0 := by
    rw [h4q pit (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact hit
  -- the Jacobi part
  obtain ⟨σ5, hσ5⟩ : ∃ σ5, jacPart.den E σ4 = σ5 := ⟨_, rfl⟩
  have hSV5 : ∀ a < R * p.d, ∀ b < R * p.d,
      matOf σ5 RS (p.k * p.d) a b = (stSV p cells Xs H).1 a b ∧
      matOf σ5 RV (p.k * p.d) a b = (stSV p cells Xs H).2 a b := by
    intro a ha b hb
    have hst : stSV p cells Xs H = jacFinal (R * p.d) p.tJ (sHatM p cells Xs H) := by
      rw [stSV, hNhdef]
    rw [hst]
    by_cases h2 : 2 ≤ R * p.d
    · have hj : jacPart.den E σ4 = (HS.loop pit (.var ptJ) jacobiStep).den E σ4 :=
        den_ifn_neg (by simp only [NE.den]; rw [h4Nh]; simp; omega)
      rw [← hσ5, hj]
      have hJ := jacLoop_den E σ4 (p.k * p.d) (R * p.d) p.tJ h4B h4N h4Nh h4c1 h4c2 hNhN h2 h4tJ
        a ha b hb
      rw [hJ.1, hJ.2]
      unfold jacFinal; rw [if_pos h2]
      exact jacM_congr h2 hS4 hV4 p.tJ a ha b hb
    · have hj : jacPart.den E σ4 = σ4 := den_ifn_pos (by simp only [NE.den]; rw [h4Nh]; simp; omega)
      rw [← hσ5, hj]
      unfold jacFinal; rw [if_neg h2]
      exact ⟨hS4 a ha b hb, hV4 a ha b hb⟩
  have hjPW : ∀ q, q ≠ pit → q ≠ pP → q ≠ pQ → q ≠ pa → q ≠ pb → q ≠ pc1 → q ≠ pc2 →
      σ5.ptrs q = σ4.ptrs q := by
    intro q h1 h2 h3 h4 h5 h6 h7
    rw [← hσ5]
    exact HS.pw_den E jacPart q (by
      simp [jacPart, jacobiStep, pivot, rotParams, mfill, seqs, HS.PW, Ne.symm h1, Ne.symm h2,
        Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7]) σ4
  have hjZ : ∀ q, q = pit ∨ q = pc1 ∨ q = pc2 → σ4.ptrs q = 0 → σ5.ptrs q = 0 := by
    intro q hq h0
    rw [← hσ5]
    rcases hq with rfl | rfl | rfl
    · exact den_ptrs_zero E pit jacPart (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) σ4 h0
    · exact den_ptrs_zero E pc1 jacPart (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) σ4 h0
    · exact den_ptrs_zero E pc2 jacPart (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) σ4 h0
  have hjr : ∀ x, x ≠ rbest → x ≠ rc → x ≠ rs → x ≠ rtheta → x ≠ rtt → σ5.regs x = σ4.regs x := by
    intro x h1 h2 h3 h4 h5
    rw [← hσ5]
    exact den_regs E x jacPart (by
      simp [jacPart, jacobiStep, pivot, rotParams, mfill, seqs, HS.RW, Ne.symm h1, Ne.symm h2,
        Ne.symm h3, Ne.symm h4, Ne.symm h5]) σ4
  have hjg : σ5.gused = σ4.gused := by
    rw [← hσ5]; exact den_gused E jacPart (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) σ4
  have hjc : σ5.calls = σ4.calls := by
    rw [← hσ5]; exact den_calls E jacPart (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) σ4
  have hjcells : ∀ z : ℤ, 0 ≤ z → σ5.mem z = σ4.mem z := by
    intro z hz
    rw [← hσ5]
    exact den_cells E jacPart (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) (by unfold jacPart; simp [jacobiStep, pivot, rotParams, jexpr, mmul, mmulT, mfill, mat, ix, ix2, eqv, seqs, sexpr, clip, zv, HS.ok, HS.PW, HS.MW, HS.CW, HS.RW, HS.NoG, HS.NoOrc, HS.PZ, RE.ok, NE.ok, RE.NoRd, NE.NoVar, RR, PB]) σ4 h4B z hz
  have h5q : ∀ q, q ≠ pit → q ≠ pP → q ≠ pQ → q ≠ pa → q ≠ pb → q ≠ pc1 → q ≠ pc2 → q ≠ pNh →
      q ≠ pt → q ≠ pl → q ≠ pRP → q ≠ pRN → q ≠ pyl → q ≠ pyr → q ≠ pyn → σ5.ptrs q = σ.ptrs q := by
    intro q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    rw [hjPW q h1 h2 h3 h4 h5 h6 h7]; exact h4q q h8 h9 h6 h7 h10 h11 h12 h13 h14 h15
  -- the selection
  have hsel := select_den E σ5 p.k (p.k * p.d) (R * p.d) H p.θ
    (by rw [hjPW PB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h4B)
    (by rw [h5q pk (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hk)
    (by rw [hjPW pN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h4N)
    (by rw [hjPW pNh (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h4Nh)
    (by rw [h5q pH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hH)
    (by rw [hjr rth (by decide) (by decide) (by decide) (by decide) (by decide), h4r, h3r,
      hI.regs rth (by decide) (by decide) (by decide) (by decide), h1r]; exact hth)
    (hjZ pc1 (Or.inr (Or.inl rfl)) h4c1)
    (by rw [h5q pix (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact hix)
    hNhN
  have hsl : selL (matOf σ5 RS (p.k * p.d)) p.θ p.k (R * p.d) = stSel p cells Xs H := by
    rw [stSel, hNhdef]
    exact selL_congr p.θ p.k (R * p.d) (fun i hi => (hSV5 i hi i hi).1) (R * p.d) le_rfl
  rw [hsl] at hsel
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hsel
  have hstage : stageBody.den E σ = select.den E σ5 := by
    rw [stageBody_eq, e1, hσ2, hσ3, hσ4, hσ5]
  rw [hstage]
  refine ⟨fun z hz => ?_, s5, fun q hprp hNh' hRP hRN hyr hyn hP hQ ha hb hcnt => ?_, ?_,
    fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, ?_, ?_⟩
  · have hN0 : 0 < p.k * p.d := Nat.mul_pos (by omega) (by omega)
    unfold stageCells
    rw [hNhdef]
    split_ifs with hz1 hz2
    · rw [hz1]; exact s1
    · obtain ⟨hz2a, hz2b, hz2c⟩ := hz2
      simp only [stB0] at hz2a hz2b hz2c ⊢
      have hlt : (stSel p cells Xs H).getD ((z - (H * (1 + p.k * (p.k * p.d)) + 1)) / (p.k * p.d)) 0
          < R * p.d := by
        have h := getD_lt_of_selL (stSV p cells Xs H).1 p.θ p.k (stNh p cells H) _ hz2b
        rw [← hNhdef]; exact h
      have hzrc : z = H * (1 + p.k * (p.k * p.d)) + 1 +
          (z - (H * (1 + p.k * (p.k * p.d)) + 1)) / (p.k * p.d) * (p.k * p.d) +
          (z - (H * (1 + p.k * (p.k * p.d)) + 1)) % (p.k * p.d) := by
        have := Nat.div_add_mod' (z - (H * (1 + p.k * (p.k * p.d)) + 1)) (p.k * p.d); omega
      have := s2 _ hz2b _ hz2c
      rw [← hzrc] at this
      rw [this]
      exact (hSV5 _ hlt _ hz2c).2
    · have hne : ∀ r < (stSel p cells Xs H).length, ∀ c < R * p.d,
          z ≠ H * (1 + p.k * (p.k * p.d)) + 1 + r * (p.k * p.d) + c := by
        intro r hr c hc heq
        apply hz2
        have hcN : c < p.k * p.d := lt_of_lt_of_le hc hNhN
        have e : z - (stB0 p H + 1) = r * (p.k * p.d) + c := by simp only [stB0]; omega
        refine ⟨by simp only [stB0]; omega, ?_, ?_⟩
        · rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hN0, Nat.div_eq_of_lt hcN, zero_add]
          exact hr
        · rw [e, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcN]; exact hc
      rw [s3 z hz1 hne, hjcells z (by positivity), h4cells z (by positivity),
        h3cells z (by positivity), hI.cells z (by positivity) (by exact_mod_cast hz), h1m]
      exact congrFun hcells z
  · rw [s6 q hprp hcnt]
    by_cases hq1 : q = pit
    · rw [hq1, hjZ pit (Or.inl rfl) h4it]; exact hit.symm
    by_cases hq2' : q = pc1
    · rw [hq2', hjZ pc1 (Or.inr (Or.inl rfl)) h4c1]; exact h10.symm
    by_cases hq3 : q = pc2
    · rw [hq3, hjZ pc2 (Or.inr (Or.inr rfl)) h4c2]; exact h20.symm
    rw [hjPW q hq1 hP hQ ha hb hq2' hq3, h4p, h3p]
    by_cases hq4 : q = pt
    · rw [hq4, h2pt]; exact hpt.symm
    by_cases hq5 : q = pl
    · rw [hq5, hI.l0]; exact hl0.symm
    by_cases hq6 : q = pyl
    · rw [hq6, hI.yl0]; exact hyl.symm
    exact hq2 q hNh' hq4 hq2' hq3 hq5 hRP hRN hq6 hyr hyn
  · rw [s6 pNh (by decide) (by decide), hjPW pNh (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), h4Nh]
  · rw [s7, hjr x h5 h6 h7 h8 h9, h4r, h3r, hI.regs x h1 h2 h3 h4, h1r]
  · rw [s8, hjg, h4g, h3g, hI.gused, h1g]
  · rw [s9, hjc, h4c, h3c, hI.calls, h1c]

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem8` -/

section

/-!
# Semantics of the program pieces, part 8: the stage loop
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! ### Congruence of the stage model in the cells -/

theorem sHatM_congr {p : SPrm} {cellR cellR' : ℕ → ℝ} {Xs : ℕ → ℕ → ℝ} {H : ℕ}
    (hrows : ∀ l ≤ H, gRows cellR p.k (p.k * p.d) l ≤ p.k)
    (hc : ∀ z < H * (1 + p.k * (p.k * p.d)), cellR z = cellR' z) :
    ∀ a < stNh p cellR H, ∀ b < stNh p cellR H,
      sHatM p cellR Xs H a b = sHatM p cellR' Xs H a b := by
  intro a ha b hb
  have hR := hrows H le_rfl
  have hd0 : 0 < p.d := by
    rcases Nat.eq_zero_or_pos p.d with h | h
    · simp [stNh, h] at ha
    · exact h
  have hz : ∀ t o, ∀ x < stNh p cellR H, zM p cellR (Xs t) H o x = zM p cellR' (Xs t) H o x := by
    intro t o x hx
    unfold zM
    have hxd : x / p.d < p.k := by
      unfold stNh at hx
      exact lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hx)) hR
    rw [yV_congr rfl hrows hc (fun _ _ _ _ => rfl) H le_rfl _ hxd]
  unfold sHatM
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [gAL_congr rfl hrows hc (fun _ _ => rfl) (H + 1) le_rfl, hz t 1 a ha, hz t 2 b hb, hz t 1 b hb,
    hz t 2 a ha]

theorem stSV_congr {p : SPrm} {cellR cellR' : ℕ → ℝ} {Xs : ℕ → ℕ → ℝ} {H : ℕ}
    (hrows : ∀ l ≤ H, gRows cellR p.k (p.k * p.d) l ≤ p.k)
    (hcH : ∀ z < H * (1 + p.k * (p.k * p.d)), cellR z = cellR' z) :
    stNh p cellR H = stNh p cellR' H ∧
    (∀ a < stNh p cellR H, ∀ b < stNh p cellR H,
      (stSV p cellR Xs H).1 a b = (stSV p cellR' Xs H).1 a b ∧
        (stSV p cellR Xs H).2 a b = (stSV p cellR' Xs H).2 a b) ∧
    stSel p cellR Xs H = stSel p cellR' Xs H := by
  have hR : gRows cellR p.k (p.k * p.d) H = gRows cellR' p.k (p.k * p.d) H :=
    gRows_congr hcH H le_rfl
  have hNh : stNh p cellR H = stNh p cellR' H := by unfold stNh; rw [hR]
  have hS := sHatM_congr (Xs := Xs) hrows hcH
  have hSV : ∀ a < stNh p cellR H, ∀ b < stNh p cellR H,
      (stSV p cellR Xs H).1 a b = (stSV p cellR' Xs H).1 a b ∧
        (stSV p cellR Xs H).2 a b = (stSV p cellR' Xs H).2 a b := by
    intro a ha b hb
    unfold stSV jacFinal
    rw [← hNh]
    split_ifs with h2
    · exact jacM_congr h2 hS (fun _ _ _ _ => rfl) p.tJ a ha b hb
    · exact ⟨hS a ha b hb, rfl⟩
  refine ⟨hNh, hSV, ?_⟩
  unfold stSel
  rw [← hNh]
  exact selL_congr p.θ p.k _ (fun i hi => (hSV i hi i hi).1) _ le_rfl

theorem stageCells_congr {p : SPrm} {cellR cellR' : ℕ → ℝ} {Xs : ℕ → ℕ → ℝ} {H OA : ℕ}
    (hOA : (H + 1) * (1 + p.k * (p.k * p.d)) ≤ OA)
    (hrows : ∀ l ≤ H, gRows cellR p.k (p.k * p.d) l ≤ p.k)
    (hc : ∀ z < OA, cellR z = cellR' z) :
    ∀ z < OA, stageCells p cellR Xs H z = stageCells p cellR' Xs H z := by
  have hcH : ∀ z < H * (1 + p.k * (p.k * p.d)), cellR z = cellR' z := fun z hz =>
    hc z (lt_of_lt_of_le hz (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ H)) hOA))
  have hR : gRows cellR p.k (p.k * p.d) H = gRows cellR' p.k (p.k * p.d) H :=
    gRows_congr hcH H le_rfl
  have hNh : stNh p cellR H = stNh p cellR' H := by unfold stNh; rw [hR]
  have hS := sHatM_congr (Xs := Xs) hrows hcH
  have hSV : ∀ a < stNh p cellR H, ∀ b < stNh p cellR H,
      (stSV p cellR Xs H).1 a b = (stSV p cellR' Xs H).1 a b ∧
        (stSV p cellR Xs H).2 a b = (stSV p cellR' Xs H).2 a b := by
    intro a ha b hb
    unfold stSV jacFinal
    rw [← hNh]
    split_ifs with h2
    · exact jacM_congr h2 hS (fun _ _ _ _ => rfl) p.tJ a ha b hb
    · exact ⟨hS a ha b hb, rfl⟩
  have hsel : stSel p cellR Xs H = stSel p cellR' Xs H := by
    unfold stSel
    rw [← hNh]
    exact selL_congr p.θ p.k _ (fun i hi => (hSV i hi i hi).1) _ le_rfl
  intro z hz
  unfold stageCells
  rw [← hNh, hsel]
  split_ifs with h1 h2
  · rfl
  · have hlt : (stSel p cellR' Xs H).getD ((z - (stB0 p H + 1)) / (p.k * p.d)) 0 < stNh p cellR H := by
      rw [← hsel]
      exact getD_lt_of_selL (stSV p cellR Xs H).1 p.θ p.k (stNh p cellR H) _
        (by show _ < (stSel p cellR Xs H).length; rw [hsel]; exact h2.2.1)
    exact (hSV _ hlt _ h2.2.2).2
  · exact hc z hz

/-! ### The description model -/

/-- The views of the samples of stage `H + 1` (calls `H n, …`, tape from `H n m d`). -/
def XsAt (p : SPrm) (E : Env) (sg : ℝ) (H : ℕ) : ℕ → ℕ → ℝ := fun t =>
  vX ((E.chan 0).answer (H * p.n + t) (fun _ => 0))
    (fun c => E.gtape (H * (p.n * (3 * p.D * p.d)) + t * (3 * p.D * p.d) + c)) sg (3 * p.D) p.d

/-- The description cells after `H` stages. -/
def descM (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => init
  | H + 1 => stageCells p (descM p E sg init H) (XsAt p E sg H) H

theorem stSel_length_le (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H : ℕ) :
    (stSel p cellR Xs H).length ≤ p.k := selL_length_le _ _ _ _

theorem stageCells_low (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H z : ℕ) (hz : z < stB0 p H) :
    stageCells p cellR Xs H z = cellR z := by
  unfold stageCells
  rw [if_neg (by omega), if_neg (by omega)]

theorem stageCells_high (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H z : ℕ) (hN : 0 < p.k * p.d)
    (hz : (H + 1) * (1 + p.k * (p.k * p.d)) ≤ z) :
    stageCells p cellR Xs H z = cellR z := by
  have hB : stB0 p H + 1 + p.k * (p.k * p.d) ≤ z := by
    simp only [stB0]; rw [Nat.succ_mul] at hz; omega
  unfold stageCells
  rw [if_neg (by simp only [stB0] at hB ⊢; omega)]
  rw [if_neg]
  rintro ⟨_, h2, _⟩
  have h3 : p.k ≤ (z - (stB0 p H + 1)) / (p.k * p.d) :=
    (Nat.le_div_iff_mul_le hN).2 (by omega)
  have := stSel_length_le p cellR Xs H
  omega

theorem descM_high (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) (hN : 0 < p.k * p.d) :
    ∀ H z, H * (1 + p.k * (p.k * p.d)) ≤ z → descM p E sg init H z = init z := by
  intro H
  induction H with
  | zero => intro z _; rfl
  | succ H ih =>
    intro z hz
    simp only [descM]
    rw [stageCells_high p _ _ H z hN hz, ih z (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ H)) hz)]

theorem descM_low (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) (H : ℕ) :
    ∀ H', H ≤ H' → ∀ z < H * (1 + p.k * (p.k * p.d)), descM p E sg init H' z = descM p E sg init H z := by
  intro H' hH'
  induction H', hH' using Nat.le_induction with
  | base => intro _ _; rfl
  | succ H' hle ih =>
    intro z hz
    simp only [descM]
    rw [stageCells_low p _ _ H' z (lt_of_lt_of_le hz (by simp only [stB0]; exact Nat.mul_le_mul_right _ hle)),
      ih z hz]

theorem descM_rows_succ (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) (H : ℕ) :
    gRows (descM p E sg init (H + 1)) p.k (p.k * p.d) (H + 1) =
      (stSel p (descM p E sg init H) (XsAt p E sg H) H).length := by
  simp only [gRows, descM]
  unfold stageCells
  rw [if_pos (show H * (1 + p.k * (p.k * p.d)) = stB0 p H from rfl)]
  simp

theorem descM_rows (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) (hN : 0 < p.k * p.d)
    (hk : 1 ≤ p.k) (hinit : ∀ z < p.D * (1 + p.k * (p.k * p.d)), init z = 0) :
    ∀ H ≤ p.D, ∀ l ≤ H + 1, l ≤ p.D → gRows (descM p E sg init H) p.k (p.k * p.d) l ≤ p.k := by
  intro H hH l hl hlD
  cases l with
  | zero => simp [gRows]; exact hk
  | succ l =>
    by_cases hlH : l + 1 ≤ H
    · have e : gRows (descM p E sg init H) p.k (p.k * p.d) (l + 1) =
          gRows (descM p E sg init (l + 1)) p.k (p.k * p.d) (l + 1) := by
        simp only [gRows]
        rw [descM_low p E sg init (l + 1) H hlH (l * (1 + p.k * (p.k * p.d)))
          (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self l) (by omega))]
      rw [e, descM_rows_succ]
      exact stSel_length_le _ _ _ _
    · have hl' : l = H := by omega
      subst hl'
      simp only [gRows]
      rw [descM_high p E sg init hN l _ le_rfl,
        hinit _ (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))]
      simp

/-! ### The stage loop -/

/-- The invariant of the stage loop after `c` stages (entry state `σ0`). -/
structure StInv (E : Env) (σ0 : State) (p : SPrm) (OA c : ℕ) (τ : State) : Prop where
  cells : ∀ z : ℕ, z < OA → τ.mem z = descM p E (σ0.regs rsg) (fun z : ℕ => σ0.mem z) c z
  rp : τ.ptrs prp = gRows (descM p E (σ0.regs rsg) (fun z : ℕ => σ0.mem z) c) p.k (p.k * p.d) c
  H : τ.ptrs pH = c
  ptrs : ∀ q, q ≠ prp → q ≠ pNh → q ≠ pRP → q ≠ pRN → q ≠ pyr → q ≠ pyn → q ≠ pP → q ≠ pQ →
    q ≠ pa → q ≠ pb → q ≠ pcnt → q ≠ pH → τ.ptrs q = σ0.ptrs q
  regs : ∀ x, x ≠ rg → x ≠ rPV → x ≠ rAL → x ≠ rLEV → x ≠ rbest → x ≠ rc → x ≠ rs → x ≠ rtheta →
    x ≠ rtt → τ.regs x = σ0.regs x
  gused : τ.gused = σ0.gused + c * (p.n * (3 * p.D * p.d))
  calls : τ.calls = Function.update σ0.calls 0 (σ0.calls 0 + c * p.n)

theorem StInv.ptr {E : Env} {σ0 : State} {p : SPrm} {OA c : ℕ} {τ : State} (hI : StInv E σ0 p OA c τ)
    (q : ℕ) (hq : q ≠ prp ∧ q ≠ pNh ∧ q ≠ pRP ∧ q ≠ pRN ∧ q ≠ pyr ∧ q ≠ pyn ∧ q ≠ pP ∧ q ≠ pQ ∧
      q ≠ pa ∧ q ≠ pb ∧ q ≠ pcnt ∧ q ≠ pH) : τ.ptrs q = σ0.ptrs q :=
  hI.ptrs q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1
    hq.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.2.2.2.1
    hq.2.2.2.2.2.2.2.2.2.2.2

theorem StInv.reg {E : Env} {σ0 : State} {p : SPrm} {OA c : ℕ} {τ : State} (hI : StInv E σ0 p OA c τ)
    (x : ℕ) (hx : x ≠ rg ∧ x ≠ rPV ∧ x ≠ rAL ∧ x ≠ rLEV ∧ x ≠ rbest ∧ x ≠ rc ∧ x ≠ rs ∧
      x ≠ rtheta ∧ x ≠ rtt) : τ.regs x = σ0.regs x :=
  hI.regs x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1
    hx.2.2.2.2.2.2.2.1 hx.2.2.2.2.2.2.2.2

theorem StInv.zero (E : Env) (σ0 : State) (p : SPrm) (OA : ℕ) (hrp : σ0.ptrs prp = 1) :
    StInv E σ0 p OA 0 { σ0 with ptrs := Function.update σ0.ptrs pH 0 } where
  cells _ _ := rfl
  rp := by
    show Function.update σ0.ptrs pH 0 prp = _
    rw [Function.update_of_ne (by decide), hrp]; rfl
  H := by show Function.update σ0.ptrs pH 0 pH = _; simp
  ptrs q _ _ _ _ _ _ _ _ _ _ _ hH := by
    show Function.update σ0.ptrs pH 0 q = _; rw [Function.update_of_ne hH]
  regs _ _ _ _ _ _ _ _ _ _ := rfl
  gused := by simp
  calls := by simp

theorem stInv_step (E : Env) (σ0 : State) (p : SPrm) (OA : ℕ)
    (hB : σ0.ptrs PB < 0) (hd : σ0.ptrs pd = p.d) (hk : σ0.ptrs pk = p.k)
    (hN : σ0.ptrs pN = p.k * p.d) (hD : σ0.ptrs pD = p.D) (hm : σ0.ptrs pm = 3 * p.D)
    (hOA : σ0.ptrs pOA = OA) (hn : σ0.ptrs pn = p.n) (htJ : σ0.ptrs ptJ = p.tJ)
    (hpt : σ0.ptrs pt = 0) (h10 : σ0.ptrs pc1 = 0) (h20 : σ0.ptrs pc2 = 0) (hl0 : σ0.ptrs pl = 0)
    (hyl : σ0.ptrs pyl = 0) (hit : σ0.ptrs pit = 0) (hix : σ0.ptrs pix = 0)
    (hs2 : σ0.regs rs2 = p.s2) (hT : σ0.regs rT = p.T) (hL : σ0.regs rL = p.L)
    (hth : σ0.regs rth = p.θ) (hg0 : σ0.gused = 0) (hc0 : σ0.calls 0 = 0)
    (hOAe : OA = p.D * (1 + p.k * (p.k * p.d)) + 5)
    (hinit : ∀ z < p.D * (1 + p.k * (p.k * p.d)), σ0.mem z = 0)
    (hout : p.d ≤ (E.chan 0).outDim) (hin : (E.chan 0).inDim = 0) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k)
    (c : ℕ) (hc : c < p.D) (τ : State) (hI : StInv E σ0 p OA c τ) :
    StInv E σ0 p OA (c + 1) (HS.loopStep (stageBody.den E) pH τ) := by
  have hN0 : 0 < p.k * p.d := Nat.mul_pos (by omega) (by omega)
  obtain ⟨M, hM⟩ : ∃ M, descM p E (σ0.regs rsg) (fun z : ℕ => σ0.mem z) c = M := ⟨_, rfl⟩
  have hMs : descM p E (σ0.regs rsg) (fun z : ℕ => σ0.mem z) (c + 1) =
      stageCells p M (XsAt p E (σ0.regs rsg) c) c := by
    rw [← hM]; rfl
  have hcellsM : ∀ z < OA, (fun z : ℕ => τ.mem z) z = M z := by
    intro z hz; rw [← hM]; exact hI.cells z hz
  have hOAb : (c + 1) * (1 + p.k * (p.k * p.d)) ≤ OA := by
    rw [hOAe]; have := Nat.mul_le_mul_right (1 + p.k * (p.k * p.d)) (show c + 1 ≤ p.D by omega); omega
  have hrowsM : ∀ l ≤ c + 1, gRows M p.k (p.k * p.d) l ≤ p.k := by
    intro l hl; rw [← hM]
    exact descM_rows p E _ _ hN0 hk1 (fun z hz => hinit z hz) c hc.le l hl (by omega)
  have hrowsτ : ∀ l ≤ c + 1, gRows (fun z : ℕ => τ.mem z) p.k (p.k * p.d) l ≤ p.k := by
    intro l hl
    rw [gRows_congr (cellR' := M) (fun z hz => hcellsM z (lt_of_lt_of_le hz hOAb)) l hl]
    exact hrowsM l hl
  have hrpτ : τ.ptrs prp = gRows (fun z : ℕ => τ.mem z) p.k (p.k * p.d) c := by
    rw [hI.rp, hM, gRows_congr (cellR := fun z : ℕ => τ.mem z) (cellR' := M)
      (fun z hz => hcellsM z (lt_of_lt_of_le hz (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ c)) hOAb)))
      c le_rfl]
  have hX : sView E τ (3 * p.D) p.d = XsAt p E (σ0.regs rsg) c := by
    funext t
    have hcl : τ.calls 0 = c * p.n := by rw [hI.calls]; simp [hc0]
    have hrs : τ.regs rsg = σ0.regs rsg := hI.reg rsg (by decide)
    simp only [sView, XsAt, hcl, hI.gused, hg0, hrs, zero_add]
  have hst := stageBody_den E τ p c OA
    (by rw [hI.ptr PB (by decide)]; exact hB) (by rw [hI.ptr pd (by decide)]; exact hd)
    (by rw [hI.ptr pk (by decide)]; exact hk) (by rw [hI.ptr pN (by decide)]; exact hN)
    (by rw [hI.ptr pD (by decide)]; exact hD) (by rw [hI.ptr pm (by decide)]; exact hm)
    hI.H (by rw [hI.ptr pOA (by decide)]; exact hOA) (by rw [hI.ptr pn (by decide)]; exact hn)
    (by rw [hI.ptr ptJ (by decide)]; exact htJ) hrpτ
    (by rw [hI.ptr pt (by decide)]; exact hpt) (by rw [hI.ptr pc1 (by decide)]; exact h10)
    (by rw [hI.ptr pc2 (by decide)]; exact h20) (by rw [hI.ptr pl (by decide)]; exact hl0)
    (by rw [hI.ptr pyl (by decide)]; exact hyl) (by rw [hI.ptr pit (by decide)]; exact hit)
    (by rw [hI.ptr pix (by decide)]; exact hix)
    (by rw [hI.reg rs2 (by decide)]; exact hs2) (by rw [hI.reg rT (by decide)]; exact hT)
    (by rw [hI.reg rL (by decide)]; exact hL) (by rw [hI.reg rth (by decide)]; exact hth)
    hc hOAb hrowsτ hout hin hd1 hk1
  rw [hX] at hst
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hst
  have hcongr := stSV_congr (Xs := XsAt p E (σ0.regs rsg) c) (fun l hl => hrowsτ l (by omega))
    (fun z hz => hcellsM z (lt_of_lt_of_le hz (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ c)) hOAb)))
  refine ⟨fun z hz => ?_, ?_, ?_, fun q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => ?_,
    fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, ?_, ?_⟩
  · rw [loopStep_mem, s1 z hz, hMs]
    exact stageCells_congr hOAb (fun l hl => hrowsτ l (by omega)) hcellsM z hz
  · rw [loopStep_ptrs _ _ _ _ (by decide), s2, hcongr.2.2, ← hM]
    rw [descM_rows_succ p E _ _ c]
  · rw [loopStep_ptrs_self, s3 pH (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hI.H]
    push_cast; ring
  · rw [loopStep_ptrs _ _ _ _ h12, s3 q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11]
    exact hI.ptrs q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  · rw [loopStep_regs, s5 x h1 h2 h3 h4 h5 h6 h7 h8 h9]
    exact hI.regs x h1 h2 h3 h4 h5 h6 h7 h8 h9
  · show (stageBody.den E τ).gused = _
    rw [s6, hI.gused]; ring
  · show (stageBody.den E τ).calls = _
    rw [s7, hI.calls]
    funext j
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [Function.update_of_ne hj]

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem9` -/

section

open MeasureTheory
noncomputable section
namespace GaussMixGated.ExactReal
namespace P41
open Stmt HS

def initA (Γ cE : ℚ) : HS := seqs [
  .rset rv (.cel (.lit 0)), .rset rtau (.cel (.lit 2)), .rset rxi (.cel (.lit 3)),
  .rset rdel (.cel (.lit 4)),
  .pset pN (.mul (.var pk) (.var pd)),
  .pset pF (.mul (.var pD) (.add (.lit 1) (.mul (.var pk) (.var pN)))),
  .pset pOA (.add (.var pF) (.lit 5)),
  .pset pm (.mul (.lit 3) (.var pD)),
  .negp PB pz,
  .rset rs2 (.mul (.mul (.lit 3) (.nat (.var pD))) (.var rv)),
  .rset rsg (.sqrt (.var rs2)),
  .rset rT (.div (.mul (.mul (.nat (.var pD)) (.nat (.var pN)))
      (.exp (.mul (.nat (.var pD)) (.log (.lit Γ))))) (.var rtau)),
  .rset rS2 (.mul (.mul (.lit 4) (.mul (.var rT) (.var rT)))
      (.exp (.mul (.nat (.var pD)) (.log (.lit cE))))),
  .rset reps (.div (.mul (.nat (.var pk)) (.var rxi))
      (.mul (.lit 2) (.mul (.nat (.var pN)) (.nat (.var pN))))),
  .rset rL (.div (.mul (.lit 2) (.var rS2)) (.var reps)),
  .rset rth (.mul (.mul (.lit 3) (.nat (.var pN))) (.var reps)),
  .ceil pn (.mul (.div (.mul (.lit 8) (.mul (.var rL) (.var rL))) (.mul (.var reps) (.var reps)))
      (.log (.div (.mul (.mul (.lit 2) (.mul (.nat (.var pN)) (.nat (.var pN)))) (.nat (.var pD)))
        (.var rdel)))),
  .ceil ptJ (.mul (.mul (.nat (.var pN)) (.nat (.var pN)))
      (.log (.div (.mul (.nat (.var pN)) (.var rL)) (.var reps))))]

def initB : HS := .loop pc1 (.add (.var pF) (.lit 5)) (.cset (.add (.lit 0) (.var pc1)) (.lit 0))

def initC : HS := seqs [
  .cset (.var pF) (.lit (-5)),
  .cset (.add (.var pF) (.lit 1)) (.nat (.var pk)),
  .cset (.add (.var pF) (.lit 2)) (.nat (.var pD)),
  .cset (.add (.var pF) (.lit 3)) (.var rs2),
  .cset (.add (.var pF) (.lit 4)) (.var rT),
  .pset prp (.lit 1)]

theorem pcInit_eq (E : Env) (Γ cE : ℚ) (σ : State) :
    (pcInit Γ cE).den E σ = initC.den E (initB.den E ((initA Γ cE).den E σ)) := by
  simp only [pcInit, initA, initB, initC, seqs, HS.den]

/-! ### The constants of the construction -/

/-- `T = D N Γ^D / τ`. -/
def iT (Γ : ℚ) (d k D : ℕ) (τ : ℝ) : ℝ :=
  (D : ℝ) * ((k * d : ℕ) : ℝ) * Real.exp ((D : ℝ) * Real.log (Γ : ℝ)) / τ

/-- `S₂ = 4 T² cE^D`. -/
def iS2 (Γ cE : ℚ) (d k D : ℕ) (τ : ℝ) : ℝ :=
  4 * (iT Γ d k D τ * iT Γ d k D τ) * Real.exp ((D : ℝ) * Real.log (cE : ℝ))

/-- `ε = k ξ / (2 N²)`. -/
def ieps (d k : ℕ) (ξ : ℝ) : ℝ := (k : ℝ) * ξ / (2 * (((k * d : ℕ) : ℝ) * ((k * d : ℕ) : ℝ)))

/-- `L = 2 S₂ / ε`. -/
def iL (Γ cE : ℚ) (d k D : ℕ) (τ ξ : ℝ) : ℝ := 2 * iS2 Γ cE d k D τ / ieps d k ξ

/-- The sample size `n = ⌈8 L² / ε² · log(2 N² D / δ')⌉`. -/
def iNs (Γ cE : ℚ) (d k D : ℕ) (τ ξ δ' : ℝ) : ℕ :=
  ⌈8 * (iL Γ cE d k D τ ξ * iL Γ cE d k D τ ξ) / (ieps d k ξ * ieps d k ξ) *
    Real.log (2 * (((k * d : ℕ) : ℝ) * ((k * d : ℕ) : ℝ)) * (D : ℝ) / δ')⌉₊

/-- The number of Jacobi rotations `⌈N² log(N L / ε)⌉`. -/
def itJ (Γ cE : ℚ) (d k D : ℕ) (τ ξ : ℝ) : ℕ :=
  ⌈((k * d : ℕ) : ℝ) * ((k * d : ℕ) : ℝ) *
    Real.log (((k * d : ℕ) : ℝ) * iL Γ cE d k D τ ξ / ieps d k ξ)⌉₊

/-- The parameters of the stages. -/
def pcPrm (Γ cE : ℚ) (d k D : ℕ) (v τ ξ δ' : ℝ) : SPrm where
  d := d
  k := k
  D := D
  n := iNs Γ cE d k D τ ξ δ'
  tJ := itJ Γ cE d k D τ ξ
  s2 := 3 * (D : ℝ) * v
  T := iT Γ d k D τ
  L := iL Γ cE d k D τ ξ
  θ := 3 * ((k * d : ℕ) : ℝ) * ieps d k ξ

/-- The footer position `F = D (1 + k N)`. -/
def iF (d k D : ℕ) : ℕ := D * (1 + k * (k * d))

/-- The cells after the initialization. -/
def iCells (p : SPrm) (z : ℕ) : ℝ :=
  if z < iF p.d p.k p.D then 0
  else if z = iF p.d p.k p.D then -5
  else if z = iF p.d p.k p.D + 1 then (p.k : ℝ)
  else if z = iF p.d p.k p.D + 2 then (p.D : ℝ)
  else if z = iF p.d p.k p.D + 3 then p.s2
  else if z = iF p.d p.k p.D + 4 then p.T
  else 0

theorem toNat_mulc (a b : ℕ) : ((a : ℤ) * (b : ℤ)).toNat = a * b := by
  rw [← Nat.cast_mul, Int.toNat_natCast]

/-! ### The initialization -/

section init

variable (E : Env) (Γ cE : ℚ) (d k D : ℕ) (v τ ξ δ' : ℝ)

theorem initA_ptrs :
    let σA := (initA Γ cE).den E (compressionStart d k D v τ ξ δ')
    σA.ptrs PB = -1 ∧ σA.ptrs pd = d ∧ σA.ptrs pk = k ∧ σA.ptrs pN = k * d ∧ σA.ptrs pD = D ∧
      σA.ptrs pm = 3 * D ∧ σA.ptrs pF = iF d k D ∧ σA.ptrs pOA = iF d k D + 5 ∧
      σA.ptrs pn = iNs Γ cE d k D τ ξ δ' ∧ σA.ptrs ptJ = itJ Γ cE d k D τ ξ ∧
      (∀ q, q ≠ PB → q ≠ pN → q ≠ pF → q ≠ pOA → q ≠ pm → q ≠ pn → q ≠ ptJ → 3 ≤ q → σA.ptrs q = 0) := by
  intro σA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (simp [σA, initA, seqs, HS.den, RE.den, NE.den, compressionStart, initState, listMem,
    listPtrs, PB, pz, toNat_mulc, iF, iNs, itJ, iL, iS2, iT, ieps]; done)
  · simp [σA, initA, seqs, HS.den, RE.den, NE.den, compressionStart, initState, listMem,
      listPtrs, PB, pz, toNat_mulc, iF, iNs, itJ, iL, iS2, iT, ieps]
    positivity
  · intro q h1 h2 h3 h4 h5 h6 h7 h8
    simp only [σA, initA, seqs, HS.den, compressionStart, initState]
    rw [Function.update_of_ne h7, Function.update_of_ne h6, Function.update_of_ne h1,
      Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2]
    simp only [listPtrs]
    rw [List.getD_eq_default _ _ (by simp; omega)]

theorem initA_regs :
    let σA := (initA Γ cE).den E (compressionStart d k D v τ ξ δ')
    σA.regs rs2 = 3 * (D : ℝ) * v ∧ σA.regs rsg = Real.sqrt (3 * (D : ℝ) * v) ∧
      σA.regs rT = iT Γ d k D τ ∧ σA.regs rL = iL Γ cE d k D τ ξ ∧
      σA.regs rth = 3 * ((k * d : ℕ) : ℝ) * ieps d k ξ := by
  intro σA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [σA, initA, seqs, HS.den, RE.den, NE.den, compressionStart, initState, listMem,
    listPtrs, PB, pz, toNat_mulc, iF, iNs, itJ, iL, iS2, iT, ieps]

theorem initA_other :
    let σA := (initA Γ cE).den E (compressionStart d k D v τ ξ δ')
    σA.mem = listMem [v, (D : ℝ), τ, ξ, δ', (d : ℝ), (k : ℝ)] ∧ σA.gused = 0 ∧ σA.calls = fun _ => 0 := by
  intro σA
  refine ⟨?_, ?_, ?_⟩ <;> rfl

end init

theorem pcInit_den (E : Env) (Γ cE : ℚ) (d k D : ℕ) (v τ ξ δ' : ℝ) (hd1 : 1 ≤ d) (hk1 : 1 ≤ k)
    (hD1 : 1 ≤ D) :
    let σ0 := (pcInit Γ cE).den E (compressionStart d k D v τ ξ δ')
    let p := pcPrm Γ cE d k D v τ ξ δ'
    σ0.ptrs PB < 0 ∧ σ0.ptrs pd = p.d ∧ σ0.ptrs pk = p.k ∧ σ0.ptrs pN = p.k * p.d ∧
    σ0.ptrs pD = p.D ∧ σ0.ptrs pm = 3 * p.D ∧ σ0.ptrs pOA = ((iF d k D + 5 : ℕ) : ℤ) ∧
    σ0.ptrs pn = p.n ∧ σ0.ptrs ptJ = p.tJ ∧ σ0.ptrs pt = 0 ∧ σ0.ptrs pc1 = 0 ∧ σ0.ptrs pc2 = 0 ∧
    σ0.ptrs pl = 0 ∧ σ0.ptrs pyl = 0 ∧ σ0.ptrs pit = 0 ∧ σ0.ptrs pix = 0 ∧
    σ0.regs rs2 = p.s2 ∧ σ0.regs rT = p.T ∧ σ0.regs rL = p.L ∧ σ0.regs rth = p.θ ∧
    σ0.gused = 0 ∧ σ0.calls 0 = 0 ∧ σ0.ptrs prp = 1 ∧ σ0.ptrs pF = iF d k D ∧
    σ0.regs rsg = Real.sqrt (3 * (D : ℝ) * v) ∧ (fun z : ℕ => σ0.mem z) = iCells p := by
  intro σ0 p
  obtain ⟨σA, hσA⟩ : ∃ σA, (initA Γ cE).den E (compressionStart d k D v τ ξ δ') = σA := ⟨_, rfl⟩
  have hA := initA_ptrs E Γ cE d k D v τ ξ δ'
  have hAr := initA_regs E Γ cE d k D v τ ξ δ'
  have hAo := initA_other E Γ cE d k D v τ ξ δ'
  simp only [hσA] at hA hAr hAo
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hA
  obtain ⟨r1, r2, r3, r4, r5⟩ := hAr
  obtain ⟨o1, o2, o3⟩ := hAo
  obtain ⟨mB, hmB⟩ : ∃ mB, fillR σA.mem (fun c => ((0 + c : ℕ) : ℤ)) (fun _ => 0) (iF d k D + 5) = mB :=
    ⟨_, rfl⟩
  have hB : initB.den E σA = { σA with mem := mB } := by
    have h := den_cfill1 E pc1 (.add (.var pF) (.lit 5)) (.lit 0) (.lit 0) σA
      (a11 pc1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)) (by simp [NE.NoVar]) (fun _ _ _ _ => by simp [RE.den])
    rw [initB, h, ← hmB]
    simp only [NE.den, a7, Int.toNat_natCast, RE.den, Rat.cast_zero]
  have hσ0 : σ0 = initC.den E { σA with mem := mB } := by
    show (pcInit Γ cE).den E _ = _
    rw [pcInit_eq, hσA, hB]
  have f_ptrs : (initC.den E { σA with mem := mB }).ptrs = Function.update σA.ptrs prp 1 := by
    simp only [initC, seqs, HS.den, NE.den, Nat.cast_one]
  have f_regs : (initC.den E { σA with mem := mB }).regs = σA.regs := by
    simp only [initC, seqs, HS.den]
  have f_gused : (initC.den E { σA with mem := mB }).gused = σA.gused := by
    simp only [initC, seqs, HS.den]
  have f_calls : (initC.den E { σA with mem := mB }).calls = σA.calls := by
    simp only [initC, seqs, HS.den]
  have f_mem : (initC.den E { σA with mem := mB }).mem =
      Function.update (Function.update (Function.update (Function.update (Function.update mB
        ((iF d k D : ℕ) : ℤ) (-5)) ((iF d k D + 1 : ℕ) : ℤ) (k : ℝ)) ((iF d k D + 2 : ℕ) : ℤ) (D : ℝ))
        ((iF d k D + 3 : ℕ) : ℤ) (3 * (D : ℝ) * v)) ((iF d k D + 4 : ℕ) : ℤ) (iT Γ d k D τ) := by
    simp only [initC, seqs, HS.den, NE.den, RE.den, a7, a3, a5, r1, r3, Int.toNat_natCast]
    norm_num
  have hF2 : 2 ≤ iF d k D := by
    unfold iF
    have : 1 ≤ k * (k * d) := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have hmB0 : ∀ z : ℕ, mB z = 0 := by
    intro z
    rw [← hmB]
    by_cases hz : z < iF d k D + 5
    · have h := fillR_get σA.mem (fun c => ((0 + c : ℕ) : ℤ)) (fun _ => 0) (iF d k D + 5)
        (fun c _ c' _ h => by simpa using h) z hz
      simpa using h
    · rw [fillR_other σA.mem _ _ (z : ℤ) _ (fun c hc h => by simp at h; omega), o1]
      simp only [listMem]
      rw [if_pos (by positivity), Int.toNat_natCast, List.getD_eq_default _ _ (by simp; omega)]
  rw [hσ0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [f_ptrs, Function.update_of_ne (by decide)]
       first
        | (rw [a1]; norm_num)
        | exact a2 | exact a3 | exact a4 | exact a5 | exact a6 | (rw [a8]; push_cast; ring)
        | exact a9 | exact a10
        | exact a11 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)
        | exact a7)
    | (rw [f_regs]; first | exact r1 | exact r2 | exact r3 | exact r4 | exact r5)
    | (rw [f_gused]; exact o2)
    | (rw [f_calls, o3])
    | (rw [f_ptrs]; simp)
    | skip
  funext z
  rw [f_mem]
  simp only [Function.update_apply]
  unfold iCells
  simp only [p, pcPrm]
  split_ifs <;> first | omega | simp [hmB0] | skip

/-! ### The whole construction -/

theorem pcHS_den (E : Env) (Γ cE : ℚ) (d k D : ℕ) (v τ ξ δ' : ℝ) (hd1 : 1 ≤ d) (hk1 : 1 ≤ k)
    (hD1 : 1 ≤ D) (hout : d ≤ (E.chan 0).outDim) (hin : (E.chan 0).inDim = 0) :
    let p := pcPrm Γ cE d k D v τ ξ δ'
    let σf := (pcHS Γ cE).den E (compressionStart d k D v τ ξ δ')
    σf.ptrs 0 = ((iF d k D + 5 : ℕ) : ℤ) ∧
      ∀ z : ℕ, z < iF d k D + 5 →
        σf.mem z = descM p E (Real.sqrt (3 * (D : ℝ) * v)) (iCells p) D z := by
  intro p σf
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, (pcInit Γ cE).den E (compressionStart d k D v τ ξ δ') = σ0 := ⟨_, rfl⟩
  have hI0 := pcInit_den E Γ cE d k D v τ ξ δ' hd1 hk1 hD1
  simp only [hσ0] at hI0
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20,
    i21, i22, i23, i24, i25, i26⟩ := hI0
  have hinit : ∀ z < p.D * (1 + p.k * (p.k * p.d)), σ0.mem z = 0 := by
    intro z hz
    have := congrFun i26 z
    rw [this]; unfold iCells; rw [if_pos (by exact hz)]
  have hstep := fun c hc τ' hI => stInv_step E σ0 p (iF d k D + 5) i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11
    i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 rfl hinit hout hin hd1 hk1 c hc τ' hI
  have hloop := loopIt_inv (stageBody.den E) pH σ0 (StInv E σ0 p (iF d k D + 5)) p.D
    (StInv.zero E σ0 p (iF d k D + 5) i23) hstep p.D le_rfl
  obtain ⟨τD, hτD⟩ : ∃ τD, HS.loopIt (stageBody.den E) pH p.D σ0 = τD := ⟨_, rfl⟩
  rw [hτD] at hloop
  have hσf : σf = (HS.pset 0 (.add (.var pF) (.lit 5))).den E
      { τD with ptrs := Function.update τD.ptrs pH 0 } := by
    show (pcHS Γ cE).den E _ = _
    simp only [pcHS, seqs, HS.den]
    rw [hσ0]
    have hn : (NE.var pD).den σ0 ev0 = p.D := by simp only [NE.den, i5, Int.toNat_natCast]; rfl
    rw [show HS.loopEnd (stageBody.den E) pH ((NE.var pD).den σ0 ev0) σ0 =
      { τD with ptrs := Function.update τD.ptrs pH 0 } by rw [hn, loopEnd_eq, hτD]]
  have hF : τD.ptrs pF = iF d k D := by
    rw [hloop.ptr pF (by decide)]; exact i24
  rw [hσf]
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [HS.den, NE.den, Function.update_self]
    rw [Function.update_of_ne (by decide), hF]
    simp
  · simp only [HS.den]
    rw [hloop.cells z hz, i25, i26]; rfl

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sem10` -/

section

/-!
# Semantics of the program pieces, part 10: the history evaluator

The evaluator first scans the description for the footer marker `−5` (a `while` loop of the
statement language), then runs `evHS`.
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! ### The footer scan -/

abbrev rW : ℕ := 40
abbrev rC : ℕ := 41

/-- `rW := (mem[pq] + 5)²`. -/
def scanUpd : Stmt := .seq (.ins (.core (.load rW pq))) (.seq (.ins (.core (.const rC 5)))
  (.seq (.ins (.core (.add rW rW rC))) (.ins (.core (.mul rW rW rW)))))

/-- One round of the scan: advance, then recompute the test. -/
def scanBody : Stmt := .seq (.ins (.core (.pinc pq))) scanUpd

/-- Scan for the first cell holding `−5`, starting at cell `ptrs pq = 0`. -/
def scan : Stmt := .seq scanUpd (.whr rW scanBody)

/-- The history evaluator. -/
def evProg : Program := prog (.seq scan (evHS.comp 500))

/-- The configuration of the scan at cell `j`. -/
def scanSt (σ : State) (j : ℕ) : State :=
  { σ with regs := Function.update (Function.update σ.regs rC 5) rW ((σ.mem j + 5) * (σ.mem j + 5)),
           ptrs := Function.update σ.ptrs pq j, work := σ.work + 4 + 7 * j }

theorem scanUpd_eval (e : Env) (τ : State) :
    scanUpd.eval e τ = { τ with
      regs := Function.update (Function.update τ.regs rC 5) rW
        ((τ.mem (τ.ptrs pq) + 5) * (τ.mem (τ.ptrs pq) + 5)),
      work := τ.work + 4 } := by
  simp only [scanUpd, eval, exec]
  congr 1
  · funext x
    simp only [Function.update_apply]
    split_ifs <;> simp_all

theorem scan_first (e : Env) (σ : State) (h0 : σ.ptrs pq = 0) :
    scanUpd.eval e σ = scanSt σ 0 := by
  rw [scanUpd_eval, h0]
  simp only [scanSt]
  congr 1
  · rw [Nat.cast_zero, ← h0, Function.update_eq_self]

theorem scan_round (e : Env) (σ : State) (j : ℕ) (hj : σ.mem j ≠ -5) :
    wIter rW (scanBody.eval e) (scanSt σ j) = scanSt σ (j + 1) := by
  have hpos : ¬ (scanSt σ j).regs rW ≤ 0 := by
    simp only [scanSt, Function.update_self, not_le]
    have : σ.mem j + 5 ≠ 0 := fun h => hj (by linarith)
    exact mul_self_pos.2 this
  rw [wIter, if_neg hpos]
  simp only [scanBody, eval, exec, bump, scanUpd_eval, scanSt]
  congr 1
  · funext x
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all

theorem scan_iter (e : Env) (σ : State) (F : ℕ) (hF : ∀ j < F, σ.mem j ≠ -5) :
    ∀ j ≤ F, (wIter rW (scanBody.eval e))^[j] (scanSt σ 0) = scanSt σ j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), scan_round e σ j (hF j (by omega))]

theorem scan_eval (e : Env) (σ : State) (F : ℕ) (h0 : σ.ptrs pq = 0) (hF : ∀ j < F, σ.mem j ≠ -5)
    (hFm : σ.mem F = -5) :
    scan.eval e σ = bump (scanSt σ F) 1 ∧ scan.Fits e σ := by
  have hit := scan_iter e σ F hF F le_rfl
  have hstop : ((wIter rW (scanBody.eval e))^[F] (scanSt σ 0)).regs rW ≤ 0 := by
    rw [hit]; simp [scanSt, hFm]
  refine ⟨?_, ?_⟩
  · show (Stmt.whr rW scanBody).eval e (scanUpd.eval e σ) = _
    rw [scan_first e σ h0, eval_whr_of e rW scanBody _ F hstop, hit]
  · refine ⟨by simp [Fits, scanUpd], ?_⟩
    rw [scan_first e σ h0]
    exact ⟨F, hstop, fun _ _ _ => by simp [Fits, scanBody, scanUpd]⟩

theorem scan_wf : scan.WF := by simp [scan, scanUpd, scanBody, WF, Plain]

theorem scan_adm : scan.Adm := by
  simp only [scan, scanUpd, scanBody, Adm]
  refine ⟨⟨⟨by simp, by simp⟩, ⟨fun dst c h => ⟨5, ?_⟩, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩,
    ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨fun dst c h => ⟨5, ?_⟩, by simp⟩, ⟨by simp, by simp⟩,
    ⟨by simp, by simp⟩⟩
  · injection h with h; injection h with _ h; rw [← h]; norm_num
  · injection h with h; injection h with _ h; rw [← h]; norm_num

theorem scan_ofree : scan.OFree := by simp [scan, scanUpd, scanBody, OFree]

/-! ### The views of the evaluator (the point sits in cells `−1, …, −d`) -/

theorem xfill_den_pt (E : Env) (σ : State) (m d : ℕ) (hBd : σ.ptrs PB < -(d : ℤ))
    (hm : σ.ptrs pm = m) (hd : σ.ptrs pd = d) (h10 : σ.ptrs pc1 = 0) (h20 : σ.ptrs pc2 = 0) :
    ∃ mem' : ℤ → ℝ, (xfill (.pt (.var pc2))).den E σ = { σ with mem := mem' } ∧
      (∀ z : ℤ, σ.ptrs PB < z → mem' z = σ.mem z) ∧
      (∀ ℓ < m, ∀ i < d, mem' (cell (σ.ptrs PB) RX (ℓ * d + i)) =
        σ.mem (-1 - (i : ℤ)) +
          σ.regs rsg * (rd σ RG (ℓ * d + i) - (∑ v ∈ Finset.range m, rd σ RG (v * d + i)) / (m : ℝ))) := by
  have hB : σ.ptrs PB < 0 := by omega
  have hmd : (σ.ptrs pm).toNat = m := by rw [hm]; simp
  have hdd : (σ.ptrs pd).toNat = d := by rw [hd]; simp
  have hf := HS.den_fill2 E pc1 pc2 RX (.var pm) (.var pd) (.lit 0) (.var pd) (xexpr (.pt (.var pc2))) σ
    (by decide) (by decide) (by decide) h10 h20 trivial trivial (by simp [NE.NoVar])
    (by simp [NE.NoVar]) (by simp [NE.NoVar]) (by decide) (by
      intro a _ c hc m' hm'
      have hcd : c < d := by simpa [NE.den, hdd] using hc
      have hPB : (Function.update (Function.update σ.ptrs pc1 a) pc2 c) PB = σ.ptrs PB := by
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      have hrest := (RE.den_offReg RX (by decide)
        (σ := { σ with ptrs := Function.update (Function.update σ.ptrs pc1 a) pc2 c })
        (τ := { σ with ptrs := Function.update (Function.update σ.ptrs pc1 a) pc2 c, mem := m' })
        (fun _ _ => rfl) (fun _ _ => rfl) (by simp only; rw [hPB]; exact hB)
        (by simp only; rw [hPB]; exact hm')
        (.mul (.var rsg) (.sub (.arr RG (ix (.var pc1) (.var pd) (.var pc2)))
          (.div (.sum (.var pm) (.arr RG (ix (.bv 0) (.var pd) (.var pc2)))) (.nat (.var pm)))))
        0 ev0 (by simp [ix, RE.ok, NE.ok, RR]) (by simp [ix, RE.NoRd])).1
      have hpt : m' (-1 - (c : ℤ)) = σ.mem (-1 - (c : ℤ)) :=
        (hm' _ fun i h => by have := cell_le (σ.ptrs PB) RX i; omega).symm
      simp only [xexpr, RE.den] at hrest ⊢
      rw [← hrest]
      congr 1)
  set mem' := fillR2 σ.mem (fun a c => cell (σ.ptrs PB) RX (0 + a * d + c))
    (fun a c => (xexpr (.pt (.var pc2))).den
      { σ with ptrs := Function.update (Function.update σ.ptrs pc1 a) pc2 c } ev0) d m with hmem'
  refine ⟨mem', ?_, ?_, ?_⟩
  · exact hf.trans (by simp only [NE.den, hmd, hdd, hmem'])
  · intro z hz
    exact fillR2_other σ.mem _ _ d z m fun a _ c _ h => by
      have := cell_le (σ.ptrs PB) RX (0 + a * d + c); omega
  · intro ℓ hℓ i hi
    have := rd_fill2_off σ RX 0 d (fun a c => (xexpr (.pt (.var pc2))).den
        { σ with ptrs := Function.update (Function.update σ.ptrs pc1 a) pc2 c } ev0) d m le_rfl
        ℓ i hℓ hi
    simp only [rd, zero_add] at this
    rw [hmem']
    simp only [zero_add]
    rw [this]
    rw [xexpr_den _ _ m d ℓ i (by simp [Function.update_apply, hm])
      (by simp [Function.update_apply, hd]) (by simp [Function.update_apply])
      (by simp)]
    simp [rd, Function.update_apply, PB, RE.den, NE.den]

/-! ### The evaluator body -/

/-- The scalar head of `evHS`: read the footer, set the sizes and the region base. -/
def evA : HS := seqs [
  .ceil pk (.cel (.add (.var pq) (.lit 1))),
  .ceil pD (.cel (.add (.var pq) (.lit 2))),
  .rset rs2 (.cel (.add (.var pq) (.lit 3))),
  .rset rT (.cel (.add (.var pq) (.lit 4))),
  .rset rsg (.sqrt (.var rs2)),
  .pset pN (.mul (.var pk) (.var pd)),
  .pset pm (.mul (.lit 3) (.var pD)),
  .negp PB pd]

theorem evHS_eq (E : Env) (σ : State) :
    evHS.den E σ = (HS.ceil 0 (.var rLEV)).den E ((gate (.var pD)).den E
      ((xfill (.pt (.var pc2))).den E (gfill.den E (evA.den E σ)))) := by
  simp only [evHS, evA, seqs, HS.den]

theorem evA_den (E : Env) (σ : State) (d k D F : ℕ) (s2 T : ℝ) (hq : σ.ptrs pq = F)
    (hd : σ.ptrs pd = d) (hk : σ.mem ((F + 1 : ℕ) : ℤ) = k) (hD : σ.mem ((F + 2 : ℕ) : ℤ) = D)
    (hs2 : σ.mem ((F + 3 : ℕ) : ℤ) = s2) (hT : σ.mem ((F + 4 : ℕ) : ℤ) = T) :
    let σA := evA.den E σ
    σA.ptrs pk = k ∧ σA.ptrs pD = D ∧ σA.ptrs pN = k * d ∧ σA.ptrs pm = 3 * D ∧
      σA.ptrs PB = -1 - d ∧ σA.ptrs pd = d ∧
      (∀ q, q ≠ pk → q ≠ pD → q ≠ pN → q ≠ pm → q ≠ PB → σA.ptrs q = σ.ptrs q) ∧
      σA.regs rs2 = s2 ∧ σA.regs rT = T ∧ σA.regs rsg = Real.sqrt s2 ∧
      σA.mem = σ.mem ∧ σA.gused = σ.gused ∧ σA.calls = σ.calls := by
  intro σA
  have hq' : (σ.ptrs pq).toNat = F := by rw [hq]; simp
  have hd' : (σ.ptrs pd).toNat = d := by rw [hd]; simp
  have hk' : σ.mem ((F : ℤ) + 1) = k := by rw [← hk]; push_cast; rfl
  have hD' : σ.mem ((F : ℤ) + 2) = D := by rw [← hD]; push_cast; rfl
  have hs2' : σ.mem ((F : ℤ) + 3) = s2 := by rw [← hs2]; push_cast; rfl
  have hT' : σ.mem ((F : ℤ) + 4) = T := by rw [← hT]; push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hq', hk', PB]
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hq', hD', PB]
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hq', hk', hd', PB]
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hq', hD', PB]
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hd', PB]
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hd, PB]
  · intro q h1 h2 h3 h4 h5
    simp only [σA, evA, seqs, HS.den]
    rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2, Function.update_of_ne h1]
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hq', hs2']
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hq', hT']
  · simp [σA, evA, seqs, HS.den, RE.den, NE.den, hq', hs2']
  all_goals rfl

theorem evHS_den (E : Env) (σ : State) (d k D F : ℕ) (s2 T : ℝ) (A : ℕ → ℝ) (hq : σ.ptrs pq = F)
    (hd : σ.ptrs pd = d) (hk : σ.mem ((F + 1 : ℕ) : ℤ) = k) (hD : σ.mem ((F + 2 : ℕ) : ℤ) = D)
    (hs2 : σ.mem ((F + 3 : ℕ) : ℤ) = s2) (hT : σ.mem ((F + 4 : ℕ) : ℤ) = T)
    (hA : ∀ i < d, σ.mem (-1 - (i : ℤ)) = A i)
    (h10 : σ.ptrs pc1 = 0) (h20 : σ.ptrs pc2 = 0) (hl0 : σ.ptrs pl = 0) (hD1 : 1 ≤ D)
    (hrows : ∀ l ≤ D, gRows (fun z : ℕ => σ.mem z) k (k * d) l ≤ k) :
    (evHS.den E σ).ptrs 0 = ((⌈gLEV (fun z : ℕ => σ.mem z)
      (vX A (fun c => E.gtape (σ.gused + c)) (Real.sqrt s2) (3 * D) d) d k (k * d) s2 T D⌉₊ : ℕ) : ℤ) := by
  set m := 3 * D with hm
  set G : ℕ → ℝ := fun c => E.gtape (σ.gused + c) with hG
  set X := vX A G (Real.sqrt s2) m d with hX
  set cellR : ℕ → ℝ := fun z : ℕ => σ.mem z with hcellR
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    evA_den E σ d k D F s2 T hq hd hk hD hs2 hT
  set σA := evA.den E σ with hσA
  have hBA : σA.ptrs PB < 0 := by rw [a5]; omega
  -- Gaussians
  obtain ⟨r2, hr2, hτ2⟩ := HS.den_gfill E pc1 RG rg (.mul (.var pm) (.var pd)) (.lit 0) σA
    (by decide) (by rw [a7 pc1 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10)
    (by simp [NE.NoVar])
  set τ2 := gfill.den E σA with hτ2def
  have hmd : (NE.mul (.var pm) (.var pd)).den σA ev0 = m * d := by
    simp only [NE.den, a4, a6, hm, Int.toNat_natCast]
    rw [show (3 * (D : ℤ)) = ((3 * D : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hO0 : (NE.lit 0).den σA ev0 = 0 := rfl
  rw [hmd, hO0] at hτ2
  set mem2 := fillR σA.mem (fun c => cell (σA.ptrs PB) RG (0 + c)) (fun c => E.gtape (σA.gused + c))
    (m * d) with hmem2
  have hτ2' : τ2 = { σA with regs := r2, mem := mem2, gused := σA.gused + m * d } := hτ2
  have h2p : τ2.ptrs = σA.ptrs := by rw [hτ2']
  have h2r : ∀ y, y ≠ rg → τ2.regs y = σA.regs y := fun y hy => by rw [hτ2']; exact hr2 y hy
  have h2m : ∀ z : ℤ, σA.ptrs PB < z → τ2.mem z = σA.mem z := fun z hz => by
    rw [hτ2']
    exact fillR_other σA.mem _ _ z _ fun c _ h => by
      have := cell_le (σA.ptrs PB) RG (0 + c); omega
  have h2G : ∀ c < m * d, rd τ2 RG c = G c := fun c hc => by
    have := rd_fillR_same σA RG (fun c => 0 + c) (fun c => E.gtape (σA.gused + c)) (m * d)
      (fun a _ b _ h => by omega) c hc
    rw [hτ2']
    simp only [hmem2]
    simpa [rd, hG, a12] using this
  -- views
  obtain ⟨mem3, hτ3, h3m, h3X⟩ := xfill_den_pt E τ2 m d
    (by rw [h2p, a5]; omega) (by rw [h2p, a4, hm]; push_cast; ring) (by rw [h2p]; exact a6)
    (by rw [h2p, a7 pc1 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10)
    (by rw [h2p, a7 pc2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
  set τ3 := (xfill (.pt (.var pc2))).den E τ2 with hτ3def
  have h3p : τ3.ptrs = σA.ptrs := by rw [hτ3, h2p]
  have h3r : ∀ y, y ≠ rg → τ3.regs y = σA.regs y := fun y hy => by rw [hτ3]; exact h2r y hy
  have h3c : ∀ z : ℤ, 0 ≤ z → τ3.mem z = σ.mem z := fun z hz => by
    rw [hτ3]; show mem3 z = _; rw [h3m z (by rw [h2p, a5]; omega), h2m z (by rw [a5]; omega), a11]
  have h3Xv : ∀ j < m * d, rd τ3 RX j = X j := by
    intro j hj
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hj
      · exact h
    have hj' : j = j / d * d + j % d := (Nat.div_add_mod' j d).symm
    have hℓ : j / d < m := by
      rw [Nat.div_lt_iff_lt_mul hd0]; exact hj
    have hi : j % d < d := Nat.mod_lt _ hd0
    rw [hj', hX, vX_idx _ _ _ _ _ _ _ hi]
    rw [hτ3]
    show mem3 (cell (τ2.ptrs PB) RX _) = _
    rw [h3X _ hℓ _ hi]
    rw [h2m _ (by rw [a5]; omega), a11, hA _ hi, h2r rsg (by decide), a10]
    simp only [xview]
    have hsum : (∑ v ∈ Finset.range m, rd τ2 RG (v * d + j % d)) =
        ∑ v ∈ Finset.range m, G (v * d + j % d) := Finset.sum_congr rfl fun v hv => by
      rw [Finset.mem_range] at hv
      exact h2G _ (by
        calc v * d + j % d < v * d + d := by omega
          _ = (v + 1) * d := by ring
          _ ≤ m * d := Nat.mul_le_mul_right _ hv)
    rw [hsum, h2G _ (by
      calc j / d * d + j % d < j / d * d + d := by omega
        _ = (j / d + 1) * d := by ring
        _ ≤ m * d := Nat.mul_le_mul_right _ hℓ)]
  -- the gate
  have hcells3 : (fun z : ℕ => τ3.mem z) = cellR := by
    funext z; exact h3c z (by positivity)
  have hrows3 : ∀ l ≤ D, gRows (fun z : ℕ => τ3.mem z) k (k * d) l ≤ k := by
    rw [hcells3]; exact hrows
  have hHd3 : (NE.var pD).den τ3 ev0 = D := by simp [NE.den, h3p, a2]
  obtain ⟨hG4, hl4⟩ := gate_den E (.var pD) τ3 d k (k * d) (by rw [h3p]; exact hBA)
    (by rw [h3p]; exact a6) (by rw [h3p]; exact a1) (by rw [h3p, a3]; push_cast; ring)
    (by rw [h3p, a7 pl (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hl0)
    (by rw [h3p, a7 pc1 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h10)
    (by rw [h3p, a7 pc2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20)
    (by simp [NE.NoVar]) (by intro l hl; rw [hHd3] at hl; exact hrows3 l hl)
  rw [hHd3] at hG4
  set τ4 := (gate (.var pD)).den E τ3 with hτ4def
  have hlev : τ4.regs rLEV = gLEV cellR X d k (k * d) s2 T D := by
    rw [hG4.lev, h3r rs2 (by decide), h3r rT (by decide), a8, a9, hcells3]
    obtain ⟨H, rfl⟩ : ∃ H, D = H + 1 := ⟨D - 1, by omega⟩
    exact gLEV_congr rfl (fun l hl => hrows l (by omega)) (fun _ _ => rfl)
      (fun j hj => h3Xv j (lt_of_lt_of_le hj (Nat.mul_le_mul_right _ (by omega)))) (H + 1) le_rfl
  rw [evHS_eq]
  simp only [HS.den, RE.den, Function.update_self]
  rw [hlev]

/-! ### The whole evaluator -/

theorem evStmt_wf : (Stmt.seq scan (evHS.comp 500)).WF :=
  ⟨scan_wf, HS.comp_wf evHS 500 evHS_ok evHS_need le_rfl⟩

theorem evProg_admissible : Admissible evProg :=
  prog_admissible _ ⟨scan_adm, HS.comp_adm evHS 500⟩

theorem evProg_oracleFree : OracleFree evProg :=
  prog_oracleFree _ ⟨scan_ofree, HS.comp_ofree evHS 500 evHS_noOrc⟩

/-- The evaluator on a description with footer at `F`: it halts, and its level is the gate level
of the description on the views of `A`. -/
theorem evProg_run (desc : List ℝ) (d : ℕ) (A : Fin d → ℝ) (g : ℕ → ℝ) (F k D : ℕ) (s2 T : ℝ)
    (hF : ∀ j < F, desc.getD j 0 ≠ -5) (hFm : desc.getD F 0 = -5)
    (hk : desc.getD (F + 1) 0 = k) (hD : desc.getD (F + 2) 0 = D)
    (hs2 : desc.getD (F + 3) 0 = s2) (hT : desc.getD (F + 4) 0 = T) (hD1 : 1 ≤ D)
    (hrows : ∀ l ≤ D, gRows (fun z : ℕ => desc.getD z 0) k (k * d) l ≤ k) :
    historyLevel evProg desc A g = ((⌈gLEV (fun z : ℕ => desc.getD z 0)
      (vX (fun i => if h : i < d then A ⟨i, h⟩ else 0) g (Real.sqrt s2) (3 * D) d) d k (k * d)
        s2 T D⌉₊ : ℕ) : ℤ) ∧
    ∃ w : ℕ, HaltsWithin evProg (samplerEnv g) (historyStart desc A) w ∧
      w = 7 * F + 6 + evHS.cost (samplerEnv g) (bump (scanSt (historyStart desc A) F) 1) := by
  set E := samplerEnv g with hE
  set σ := historyStart desc A with hσ
  have hcells : ∀ z : ℕ, σ.mem z = desc.getD z 0 := by
    intro z
    simp only [hσ, historyStart, initState, withPoint, listMem]
    rw [dif_neg (by omega), if_pos (by positivity), Int.toNat_natCast]
  have hq0 : σ.ptrs pq = 0 := by simp [hσ, historyStart, initState, listPtrs]
  obtain ⟨hsc, hfit⟩ := scan_eval E σ F hq0 (fun j hj => by rw [hcells]; exact hF j hj)
    (by rw [hcells]; exact hFm)
  set σS := bump (scanSt σ F) 1 with hσS
  obtain ⟨hag, hwork, hfit2⟩ := HS.comp_spec E evHS 500 σS evHS_ok evHS_need le_rfl
  have hpc : σ.pc = 0 := rfl
  obtain ⟨hfin, hhalt⟩ := prog_final E (.seq scan (evHS.comp 500)) evStmt_wf σ hpc
    ⟨hfit, by rw [hsc]; exact hfit2⟩
  have heval : (Stmt.seq scan (evHS.comp 500)).eval E σ = (evHS.comp 500).eval E σS := by
    show (evHS.comp 500).eval E (scan.eval E σ) = _; rw [hsc]
  -- facts on σS
  have hSm : σS.mem = σ.mem := rfl
  have hSp : σS.ptrs = Function.update σ.ptrs pq F := rfl
  have hSc : ∀ z : ℕ, σS.mem z = desc.getD z 0 := fun z => by rw [hSm]; exact hcells z
  have hlev := evHS_den E σS d k D F s2 T (fun i => if h : i < d then A ⟨i, h⟩ else 0)
    (by rw [hSp]; simp) (by rw [hSp, Function.update_of_ne (by decide)]; simp [hσ, historyStart, initState, listPtrs])
    (by rw [hSc]; exact hk) (by rw [hSc]; exact hD) (by rw [hSc]; exact hs2) (by rw [hSc]; exact hT)
    (by
      intro i hi
      rw [hSm]
      simp only [hσ, historyStart, initState, withPoint]
      rw [dif_pos (by constructor <;> omega)]
      simp only [hi, dif_pos]
      congr 2
      omega)
    (by rw [hSp, Function.update_of_ne (by decide)]; simp [hσ, historyStart, initState, listPtrs])
    (by rw [hSp, Function.update_of_ne (by decide)]; simp [hσ, historyStart, initState, listPtrs])
    (by rw [hSp, Function.update_of_ne (by decide)]; simp [hσ, historyStart, initState, listPtrs])
    hD1 (by
      have : (fun z : ℕ => σS.mem z) = fun z : ℕ => desc.getD z 0 := funext hSc
      rw [this]; exact hrows)
  have hSg : σS.gused = 0 := rfl
  have hcellsS : (fun z : ℕ => σS.mem z) = fun z : ℕ => desc.getD z 0 := funext hSc
  rw [hcellsS, hSg] at hlev
  simp only [zero_add] at hlev
  refine ⟨?_, ((Stmt.seq scan (evHS.comp 500)).eval E σ).work + 1,
    by unfold evProg; exact_mod_cast hhalt, ?_⟩
  · show (final evProg E σ).ptrs 0 = _
    unfold evProg
    rw [hfin]
    show ((Stmt.seq scan (evHS.comp 500)).eval E σ).ptrs 0 = _
    rw [heval, hag.ptrs 0 (by norm_num), hlev]
    rfl
  · rw [heval, hwork]
    simp [hσS, bump, scanSt, hσ, historyStart, initState]
    ring

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Orth` -/

section

/-!
# Orthogonality of the Jacobi eigenvector matrix and the selected rows
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! ### The rotation -/

theorem rotCS_sq (S : ℕ → ℕ → ℝ) (P Q : ℕ) :
    (rotCS S P Q).1 * (rotCS S P Q).1 + (rotCS S P Q).2 * (rotCS S P Q).2 = 1 := by
  unfold rotCS
  split_ifs with h
  · simp
  · set t := Real.sqrt ((S Q Q - S P P) / (2 * S P Q) * ((S Q Q - S P P) / (2 * S P Q)) + 1) -
      (S Q Q - S P P) / (2 * S P Q) with ht
    have hpos : 0 < 1 + t * t := by nlinarith [mul_self_nonneg t]
    have hs : Real.sqrt (1 + t * t) * Real.sqrt (1 + t * t) = 1 + t * t :=
      Real.mul_self_sqrt hpos.le
    have hs0 : Real.sqrt (1 + t * t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have key : ∀ y : ℝ, y * y = 1 + t * t → 0 < y →
        1 / y * (1 / y) + t * (1 / y) * (t * (1 / y)) = 1 := by
      intro y hy hy0
      field_simp
      nlinarith [hy]
    exact key _ hs (Real.sqrt_pos.2 hpos)

theorem jM_row (P Q : ℕ) (c s : ℝ) (hPQ : P ≠ Q) (a e : ℕ) :
    jM P Q c s a e =
      (if e = P then (if a = P then c else if a = Q then s else 0) else 0) +
      (if e = Q then (if a = P then -s else if a = Q then c else 0) else 0) +
      (if e = a then (if a = P then 0 else if a = Q then 0 else 1) else 0) := by
  simp only [jM, eqF_eq]
  by_cases h1 : a = P <;> by_cases h2 : a = Q <;> by_cases h3 : e = P <;> by_cases h4 : e = Q <;>
    by_cases h5 : a = e <;> simp_all <;> (try omega) <;> (try ring)

theorem sum_ind (n x : ℕ) (hx : x < n) (f : ℕ → ℝ) :
    ∑ e ∈ Finset.range n, (if e = x then f e else 0) = f x := by
  rw [Finset.sum_ite_eq' (Finset.range n) x f, if_pos (Finset.mem_range.2 hx)]

theorem jM_orth (n P Q : ℕ) (c s : ℝ) (hP : P < n) (hQ : Q < n) (hPQ : P ≠ Q)
    (hcs : c * c + s * s = 1) (a b : ℕ) (ha : a < n) (hb : b < n) :
    ∑ e ∈ Finset.range n, jM P Q c s a e * jM P Q c s b e = if a = b then 1 else 0 := by
  simp only [jM_row P Q c s hPQ]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_range, hP, hQ, ha, hb, if_true]
  have hQP : Q ≠ P := Ne.symm hPQ
  by_cases h1 : a = P <;> by_cases h2 : a = Q <;> by_cases h3 : b = P <;> by_cases h4 : b = Q <;>
    simp_all [sq] <;> (try omega) <;> (try nlinarith)
  all_goals rcases eq_or_ne a b with hab | hab
  all_goals (simp [hab]; try omega)

/-! ### Products -/

theorem mulTM_mulM (n : ℕ) (J V : ℕ → ℕ → ℝ)
    (hV : ∀ f < n, ∀ g < n, mulTM n V V f g = if f = g then 1 else 0) (a b : ℕ) :
    mulTM n (mulM n J V) (mulM n J V) a b = ∑ f ∈ Finset.range n, J a f * J b f := by
  simp only [mulTM, mulM]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [Finset.sum_comm]
  have : ∀ g ∈ Finset.range n, ∑ e ∈ Finset.range n, J a f * V f e * (J b g * V g e) =
      J a f * J b g * (if f = g then 1 else 0) := by
    intro g hg
    rw [← hV f (Finset.mem_range.1 hf) g (Finset.mem_range.1 hg), mulTM, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [Finset.sum_congr rfl this]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range n) f, if_pos hf]

theorem jacStep_orth (n : ℕ) (hn : 2 ≤ n) (S V : ℕ → ℕ → ℝ)
    (hV : ∀ f < n, ∀ g < n, mulTM n V V f g = if f = g then 1 else 0) :
    ∀ a < n, ∀ b < n, mulTM n (jacStepM n S V).2 (jacStepM n S V).2 a b = if a = b then 1 else 0 := by
  intro a ha b hb
  obtain ⟨hPQ, hQ⟩ := pivOut_lt S n hn n
  simp only [jacStepM]
  rw [mulTM_mulM n _ V hV a b]
  exact jM_orth n _ _ _ _ (by omega) hQ (by omega) (rotCS_sq S _ _) a b ha hb

theorem idM_orth (n : ℕ) : ∀ a < n, ∀ b < n, mulTM n idM idM a b = if a = b then 1 else 0 := by
  intro a ha b hb
  simp only [mulTM, idM]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases h : a = b
  · subst h; simp [Finset.sum_ite_eq, ha]
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)

theorem jacM_orth (n : ℕ) (hn : 2 ≤ n) (S V : ℕ → ℕ → ℝ)
    (hV : ∀ f < n, ∀ g < n, mulTM n V V f g = if f = g then 1 else 0) :
    ∀ t, ∀ a < n, ∀ b < n, mulTM n (jacM n S V t).2 (jacM n S V t).2 a b = if a = b then 1 else 0 := by
  intro t
  induction t with
  | zero => exact hV
  | succ t ih => exact jacStep_orth n hn _ _ ih

theorem jacFinal_orth (n tJ : ℕ) (S : ℕ → ℕ → ℝ) :
    ∀ a < n, ∀ b < n, mulTM n (jacFinal n tJ S).2 (jacFinal n tJ S).2 a b = if a = b then 1 else 0 := by
  unfold jacFinal
  split_ifs with h
  · exact jacM_orth n h S idM (idM_orth n) tJ
  · exact idM_orth n

/-- Entries of a matrix with orthonormal rows are bounded by `1`. -/
theorem orth_entry_le (n : ℕ) (V : ℕ → ℕ → ℝ)
    (hV : ∀ f < n, ∀ g < n, mulTM n V V f g = if f = g then 1 else 0) (a b : ℕ) (ha : a < n)
    (hb : b < n) : V a b * V a b ≤ 1 := by
  have h := hV a ha a ha
  simp only [mulTM, if_true] at h
  rw [← h]
  exact Finset.single_le_sum (f := fun e => V a e * V a e) (fun e _ => mul_self_nonneg _)
    (Finset.mem_range.2 hb)

/-! ### The selected rows -/

theorem selL_sorted (S : ℕ → ℕ → ℝ) (θ : ℝ) (k : ℕ) : ∀ i, (selL S θ k i).Nodup := by
  intro i
  induction i with
  | zero => simp [selL]
  | succ i ih =>
    simp only [selL]
    split_ifs with h1 h2
    · exact ih
    · exact ih
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton i, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      have := selL_lt S θ k i x hx
      omega

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Desc` -/

section

/-!
# The description produced by the construction: structure, co-isometry, residuals
-/

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-- The description produced by the construction. -/
def descOut (p : SPrm) (E : Env) (sg : ℝ) : List ℝ :=
  (List.range (iF p.d p.k p.D + 5)).map (descM p E sg (iCells p) p.D)

theorem descOut_getD (p : SPrm) (E : Env) (sg : ℝ) (z : ℕ) :
    (descOut p E sg).getD z 0 =
      if z < iF p.d p.k p.D + 5 then descM p E sg (iCells p) p.D z else 0 := by
  unfold descOut
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using h)]

theorem descOut_length (p : SPrm) (E : Env) (sg : ℝ) :
    (descOut p E sg).length = iF p.d p.k p.D + 5 := by simp [descOut]

theorem descM_stage (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) (H : ℕ) (hH : H < p.D) (z : ℕ)
    (hz : z < (H + 1) * (1 + p.k * (p.k * p.d))) :
    descM p E sg init p.D z = stageCells p (descM p E sg init H) (XsAt p E sg H) H z := by
  rw [descM_low p E sg init (H + 1) p.D (by omega) z hz]; rfl

theorem stage_V_orth (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H : ℕ) :
    ∀ a < stNh p cellR H, ∀ b < stNh p cellR H,
      mulTM (stNh p cellR H) (stSV p cellR Xs H).2 (stSV p cellR Xs H).2 a b =
        if a = b then 1 else 0 :=
  jacFinal_orth _ _ _

/-- No description cell before the footer holds the marker `−5`. -/
theorem descM_ne_neg5 (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) (hN0 : 0 < p.k * p.d)
    (hinit : ∀ z < p.D * (1 + p.k * (p.k * p.d)), init z = 0) (z : ℕ)
    (hz : z < p.D * (1 + p.k * (p.k * p.d))) : descM p E sg init p.D z ≠ -5 := by
  have hK0 : 0 < 1 + p.k * (p.k * p.d) := by omega
  obtain ⟨H, hH⟩ : ∃ H, z / (1 + p.k * (p.k * p.d)) = H := ⟨_, rfl⟩
  have hH1 : H * (1 + p.k * (p.k * p.d)) ≤ z := by rw [← hH]; exact Nat.div_mul_le_self z _
  have hH2 : z < (H + 1) * (1 + p.k * (p.k * p.d)) := by
    rw [Nat.succ_mul, ← hH]; exact Nat.lt_div_mul_add hK0
  have hHD : H < p.D := by rw [← hH]; exact (Nat.div_lt_iff_lt_mul hK0).2 hz
  rw [descM_stage p E sg init H hHD z hH2]
  unfold stageCells
  split_ifs with h1 h2
  · have : (0 : ℝ) ≤ ((stSel p (descM p E sg init H) (XsAt p E sg H) H).length : ℝ) :=
      Nat.cast_nonneg _
    intro heq; rw [heq] at this; norm_num at this
  · intro heq
    have hlt : (stSel p (descM p E sg init H) (XsAt p E sg H) H).getD
        ((z - (stB0 p H + 1)) / (p.k * p.d)) 0 < stNh p (descM p E sg init H) H :=
      getD_lt_of_selL (stSV p (descM p E sg init H) (XsAt p E sg H) H).1 p.θ p.k
        (stNh p (descM p E sg init H) H) _ h2.2.1
    have := orth_entry_le _ _ (stage_V_orth p (descM p E sg init H) (XsAt p E sg H) H) _ _ hlt h2.2.2
    rw [heq] at this; norm_num at this
  · rw [descM_high p E sg init hN0 H z hH1, hinit z hz]; norm_num

/-! ### The row counts -/

theorem descM_count (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) (H : ℕ) (hH : H < p.D) :
    descM p E sg init p.D (H * (1 + p.k * (p.k * p.d))) =
      ((stSel p (descM p E sg init H) (XsAt p E sg H) H).length : ℝ) := by
  rw [descM_stage p E sg init H hH _ (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self H) (by omega))]
  unfold stageCells
  rw [if_pos (show H * (1 + p.k * (p.k * p.d)) = stB0 p H from rfl)]

/-- The row count of stage `H` read by the model equals the stored count (both natural). -/
theorem gRows_descM (p : SPrm) (E : Env) (sg : ℝ) (init : ℕ → ℝ) (H : ℕ) (hH : H ≤ p.D) :
    gRows (descM p E sg init H) p.k (p.k * p.d) H =
      if H = 0 then 1 else ⌊descM p E sg init p.D ((H - 1) * (1 + p.k * (p.k * p.d)))⌋₊ := by
  cases H with
  | zero => rfl
  | succ H =>
    simp only [gRows, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    have e1 : descM p E sg init (H + 1) (H * (1 + p.k * (p.k * p.d))) =
        ((stSel p (descM p E sg init H) (XsAt p E sg H) H).length : ℝ) := by
      show stageCells p _ _ H _ = _
      unfold stageCells; rw [if_pos (show H * (1 + p.k * (p.k * p.d)) = stB0 p H from rfl)]
    rw [e1, descM_count p E sg init H (by omega)]
    simp

/-! ### The co-isometry property -/

theorem descOut_coisometry (p : SPrm) (E : Env) (sg : ℝ) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k) (h : ℕ)
    (h1 : 1 ≤ h) (hhD : h ≤ p.D) : IsCoisometryStage (descOut p E sg) p.d p.k h := by
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 1 := ⟨h - 1, by omega⟩
  have hHD : H < p.D := by omega
  have hN0 : 0 < p.k * p.d := Nat.mul_pos (by omega) (by omega)
  obtain ⟨M, hM⟩ : ∃ M, descM p E sg (iCells p) H = M := ⟨_, rfl⟩
  obtain ⟨Xs, hXs⟩ : ∃ Xs, XsAt p E sg H = Xs := ⟨_, rfl⟩
  have hF : (H + 1) * (1 + p.k * (p.k * p.d)) ≤ iF p.d p.k p.D := Nat.mul_le_mul_right _ hhD
  have hget : ∀ z < (H + 1) * (1 + p.k * (p.k * p.d)),
      (descOut p E sg).getD z 0 = stageCells p M Xs H z := by
    intro z hz
    rw [descOut_getD, if_pos (by omega), descM_stage p E sg (iCells p) H hHD z hz, hM, hXs]
  have hbo : blockOffset p.d p.k (H + 1) = stB0 p H := by simp [blockOffset, stB0]
  have hB0lt : stB0 p H < (H + 1) * (1 + p.k * (p.k * p.d)) := by
    simp only [stB0]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self H) (by omega)
  have hcnt : (descOut p E sg).getD (blockOffset p.d p.k (H + 1)) 0 =
      ((stSel p M Xs H).length : ℝ) := by
    rw [hbo, hget _ hB0lt]; unfold stageCells; rw [if_pos rfl]
  have hrows1 : stageRows (descOut p E sg) p.d p.k (H + 1) = (stSel p M Xs H).length := by
    unfold stageRows; rw [if_neg (by omega), hcnt, Nat.floor_natCast]
  have hrows0 : stageRows (descOut p E sg) p.d p.k H * p.d = stNh p M H := by
    unfold stNh
    congr 1
    rw [← hM, gRows_descM p E sg (iCells p) H hHD.le]
    unfold stageRows
    split_ifs with hH0
    · rfl
    · congr 1
      rw [descOut_getD, if_pos]
      · simp [blockOffset]
      · have : (H - 1) * (1 + p.k * (p.k * p.d)) < iF p.d p.k p.D := by
          unfold iF
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        simp only [blockOffset]; omega
  have hNhN : stNh p M H ≤ p.k * p.d := by
    unfold stNh
    apply Nat.mul_le_mul_right
    rw [← hM]
    exact descM_rows p E sg (iCells p) hN0 hk1 (fun z hz => by unfold iCells; rw [if_pos (by exact hz)])
      H hHD.le H (by omega) (by omega)
  have hent : ∀ a < (stSel p M Xs H).length, ∀ b < stNh p M H,
      stageEntry (descOut p E sg) p.d p.k (H + 1) a b =
        (stSV p M Xs H).2 ((stSel p M Xs H).getD a 0) b := by
    intro a ha b hb
    have hbN : b < p.k * p.d := lt_of_lt_of_le hb hNhN
    have hak : a + 1 ≤ p.k := by have := stSel_length_le p M Xs H; omega
    have hz : stB0 p H + 1 + a * (p.k * p.d) + b < (H + 1) * (1 + p.k * (p.k * p.d)) := by
      have : (a + 1) * (p.k * p.d) ≤ p.k * (p.k * p.d) := Nat.mul_le_mul_right _ hak
      simp only [stB0]; rw [Nat.succ_mul]; nlinarith
    unfold stageEntry
    rw [hbo, hget _ hz]
    have e : stB0 p H + 1 + a * (p.k * p.d) + b - (stB0 p H + 1) = a * (p.k * p.d) + b := by omega
    have ediv : (a * (p.k * p.d) + b) / (p.k * p.d) = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN0, Nat.div_eq_of_lt hbN, zero_add]
    have emod : (a * (p.k * p.d) + b) % (p.k * p.d) = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbN]
    unfold stageCells
    rw [if_neg (by omega), if_pos ⟨by omega, by rw [e, ediv]; exact ha, by rw [e, emod]; exact hb⟩,
      e, ediv, emod]
  refine ⟨⟨(stSel p M Xs H).length, stSel_length_le p M Xs H, hcnt⟩, ?_⟩
  intro a ha a' ha'
  rw [hrows1] at ha ha'
  simp only [Nat.add_sub_cancel]
  rw [hrows0]
  rw [Finset.sum_congr rfl (fun b hb => by
    rw [hent a ha b (Finset.mem_range.1 hb), hent a' ha' b (Finset.mem_range.1 hb)])]
  have hla : (stSel p M Xs H).getD a 0 < stNh p M H :=
    getD_lt_of_selL (stSV p M Xs H).1 p.θ p.k (stNh p M H) a ha
  have hla' : (stSel p M Xs H).getD a' 0 < stNh p M H :=
    getD_lt_of_selL (stSV p M Xs H).1 p.θ p.k (stNh p M H) a' ha'
  have horth := stage_V_orth p M Xs H _ hla _ hla'
  unfold mulTM at horth
  rw [horth]
  have hnd : (stSel p M Xs H).Nodup := selL_sorted _ _ _ _
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ ha']
  by_cases hab : a = a'
  · subst hab; simp
  · rw [if_neg (fun h => hab ((hnd.getElem_inj_iff).1 h)), if_neg hab]

/-! ### Bessel's inequality and the residuals -/

theorem bessel (r n : ℕ) (U : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hU : ∀ a < r, ∀ a' < r, ∑ b ∈ Finset.range n, U a b * U a' b = if a = a' then 1 else 0) :
    ∑ a ∈ Finset.range r, (∑ b ∈ Finset.range n, U a b * w b) ^ 2 ≤
      ∑ b ∈ Finset.range n, w b ^ 2 := by
  set v : ℕ → ℝ := fun a => ∑ b ∈ Finset.range n, U a b * w b with hv
  have h1 : ∑ b ∈ Finset.range n, w b * ∑ a ∈ Finset.range r, v a * U a b =
      ∑ a ∈ Finset.range r, v a ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, hv]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ b ∈ Finset.range n, (∑ a ∈ Finset.range r, v a * U a b) ^ 2 =
      ∑ a ∈ Finset.range r, v a ^ 2 := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    have : ∀ a' ∈ Finset.range r, ∑ b ∈ Finset.range n, v a * U a b * (v a' * U a' b) =
        v a * v a' * (if a = a' then 1 else 0) := by
      intro a' ha'
      rw [← hU a (Finset.mem_range.1 ha) a' (Finset.mem_range.1 ha'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl this]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range r) a, if_pos ha]
  have h0 : 0 ≤ ∑ b ∈ Finset.range n, (w b - ∑ a ∈ Finset.range r, v a * U a b) ^ 2 :=
    Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp : ∑ b ∈ Finset.range n, (w b - ∑ a ∈ Finset.range r, v a * U a b) ^ 2 =
      ∑ b ∈ Finset.range n, w b ^ 2 - 2 * ∑ b ∈ Finset.range n, w b * ∑ a ∈ Finset.range r, v a * U a b +
        ∑ b ∈ Finset.range n, (∑ a ∈ Finset.range r, v a * U a b) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hexp, h1, h2] at h0
  show ∑ a ∈ Finset.range r, v a ^ 2 ≤ _
  linarith

theorem sum_range_mul_split (r d : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ b ∈ Finset.range (r * d), f (b / d) (b % d) =
      ∑ c ∈ Finset.range r, ∑ i ∈ Finset.range d, f c i := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hd : 0 < d := by omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi', zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']

theorem residual_nonneg (Dl : List ℝ) (d k h : ℕ) (hh : 1 ≤ h) (hC : IsCoisometryStage Dl d k h)
    (x : Fin d → ℝ) : 0 ≤ compressionResidual Dl d k x h := by
  obtain ⟨H, rfl⟩ : ∃ H, h = H + 1 := ⟨h - 1, by omega⟩
  unfold compressionResidual
  simp only [Nat.add_sub_cancel]
  set y := compressedTensor Dl d k x H with hy
  set xs : ℕ → ℝ := fun i => if hb : i < d then x ⟨i, hb⟩ else 0 with hxs
  set w : ℕ → ℝ := fun b => y (b / d) * xs (b % d) with hw
  have hsq1 : compressedSq Dl d k x (H + 1) =
      ∑ a ∈ Finset.range (stageRows Dl d k (H + 1)),
        (∑ b ∈ Finset.range (stageRows Dl d k H * d), stageEntry Dl d k (H + 1) a b * w b) ^ 2 := by
    unfold compressedSq
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    simp only [compressedTensor, if_pos ha]
    rfl
  have hsq0 : sqNorm x * compressedSq Dl d k x H =
      ∑ b ∈ Finset.range (stageRows Dl d k H * d), w b ^ 2 := by
    have hx : sqNorm x = ∑ i ∈ Finset.range d, xs i ^ 2 := by
      unfold sqNorm
      rw [← Fin.sum_univ_eq_sum_range (fun i => xs i ^ 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hxs, i.isLt]
    have hsplit : ∑ b ∈ Finset.range (stageRows Dl d k H * d), w b ^ 2 =
        ∑ c ∈ Finset.range (stageRows Dl d k H), ∑ i ∈ Finset.range d, y c ^ 2 * xs i ^ 2 := by
      have := sum_range_mul_split (stageRows Dl d k H) d (fun c i => y c ^ 2 * xs i ^ 2)
      rw [← this]
      refine Finset.sum_congr rfl fun b _ => by simp only [hw]; ring
    rw [hx, hsplit]
    unfold compressedSq
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by rw [← hy]; ring
  rw [hsq1, hsq0, sub_nonneg]
  have hU := hC.2
  simp only [Nat.add_sub_cancel] at hU
  exact bessel _ _ _ w hU

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Jac` -/

section

open Finset

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # The Jacobi iteration and the selection -/

/-- The plane rotation applied to a vector. -/
def rotV (P Q : ℕ) (c s : ℝ) (x : ℕ → ℝ) (a : ℕ) : ℝ :=
  if a = P then c * x P - s * x Q else if a = Q then s * x P + c * x Q else x a

theorem jM_apply (n P Q : ℕ) (c s : ℝ) (hP : P < n) (hQ : Q < n) (hPQ : P ≠ Q) (a : ℕ)
    (ha : a < n) (x : ℕ → ℝ) :
    ∑ e ∈ range n, jM P Q c s a e * x e = rotV P Q c s x a := by
  simp only [jM_row P Q c s hPQ, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_range, hP, hQ, ha, if_true]
  unfold rotV
  by_cases h1 : a = P
  · subst h1; simp [hPQ]; ring
  · by_cases h2 : a = Q
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem rotV_norm (n P Q : ℕ) (c s : ℝ) (hP : P < n) (hQ : Q < n) (hPQ : P ≠ Q)
    (hcs : c * c + s * s = 1) (x : ℕ → ℝ) :
    ∑ a ∈ range n, rotV P Q c s x a ^ 2 = ∑ a ∈ range n, x a ^ 2 := by
  have h : ∑ a ∈ range n, (rotV P Q c s x a ^ 2 - x a ^ 2) = 0 := by
    rw [Finset.sum_eq_add P Q hPQ]
    · rw [show rotV P Q c s x P = c * x P - s * x Q by simp [rotV],
        show rotV P Q c s x Q = s * x P + c * x Q by simp [rotV, Ne.symm hPQ]]
      linear_combination (x P ^ 2 + x Q ^ 2) * hcs
    · intro a _ ⟨h1, h2⟩
      simp [rotV, h1, h2]
    · intro h; exact absurd (Finset.mem_range.2 hP) h
    · intro h; exact absurd (Finset.mem_range.2 hQ) h
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- One conjugation `J S Jᵀ`, entrywise. -/
theorem conj_entry (n P Q : ℕ) (c s : ℝ) (hP : P < n) (hQ : Q < n) (hPQ : P ≠ Q)
    (S : ℕ → ℕ → ℝ) (a b : ℕ) (ha : a < n) (hb : b < n) :
    mulTM n (mulM n (jM P Q c s) S) (jM P Q c s) a b =
      rotV P Q c s (fun e => rotV P Q c s (fun f => S f e) a) b := by
  unfold mulTM
  rw [← jM_apply n P Q c s hP hQ hPQ b hb]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [mul_comm]
  congr 1
  unfold mulM
  exact jM_apply n P Q c s hP hQ hPQ a ha _

def froN (n : ℕ) (S : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ range n, ∑ b ∈ range n, S a b ^ 2

def dgN (n : ℕ) (S : ℕ → ℕ → ℝ) : ℝ := ∑ a ∈ range n, S a a ^ 2

def offN (n : ℕ) (S : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ range n, ∑ b ∈ range n, if a = b then 0 else S a b ^ 2

theorem offN_eq (n : ℕ) (S : ℕ → ℕ → ℝ) : offN n S = froN n S - dgN n S := by
  unfold offN froN dgN
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h : ∑ b ∈ range n, S a b ^ 2 =
      ∑ b ∈ range n, (if a = b then 0 else S a b ^ 2) + ∑ b ∈ range n, if a = b then S a b ^ 2 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [h, Finset.sum_ite_eq, if_pos ha]
  ring

theorem offN_nonneg (n : ℕ) (S : ℕ → ℕ → ℝ) : 0 ≤ offN n S :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> positivity

theorem entry_sq_le_offN (n : ℕ) (S : ℕ → ℕ → ℝ) (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    S a b ^ 2 ≤ offN n S := by
  unfold offN
  have h1 : (if a = b then 0 else S a b ^ 2) ≤ ∑ b' ∈ range n, if a = b' then 0 else S a b' ^ 2 :=
    Finset.single_le_sum (f := fun b' => if a = b' then 0 else S a b' ^ 2)
      (fun b' _ => by split_ifs <;> positivity) (Finset.mem_range.2 hb)
  have h2 : ∑ b' ∈ range n, (if a = b' then 0 else S a b' ^ 2) ≤
      ∑ a' ∈ range n, ∑ b' ∈ range n, if a' = b' then 0 else S a' b' ^ 2 :=
    Finset.single_le_sum (f := fun a' => ∑ b' ∈ range n, if a' = b' then 0 else S a' b' ^ 2)
      (fun a' _ => Finset.sum_nonneg fun b' _ => by split_ifs <;> positivity) (Finset.mem_range.2 ha)
  rw [if_neg hab] at h1
  linarith

/-! ### The pivot -/

theorem pivStep_inv (S : ℕ → ℕ → ℝ) (acc : ℝ × ℕ × ℕ) (a b : ℕ)
    (h : acc.1 ≤ S acc.2.1 acc.2.2 * S acc.2.1 acc.2.2) :
    (pivStep S acc a b).1 ≤ S (pivStep S acc a b).2.1 (pivStep S acc a b).2.2 *
      S (pivStep S acc a b).2.1 (pivStep S acc a b).2.2 := by
  unfold pivStep
  split_ifs <;> simp_all

theorem pivStep_ge (S : ℕ → ℕ → ℝ) (acc : ℝ × ℕ × ℕ) (a b : ℕ) :
    acc.1 ≤ (pivStep S acc a b).1 ∧ (a < b → S a b * S a b ≤ (pivStep S acc a b).1) := by
  unfold pivStep
  split_ifs with h1 h2
  · exact ⟨le_rfl, fun h => absurd h (by omega)⟩
  · exact ⟨le_rfl, fun _ => by linarith⟩
  · exact ⟨by simp only; linarith, fun _ => le_rfl⟩

theorem pivIn_props (S : ℕ → ℕ → ℝ) (a : ℕ) (acc : ℝ × ℕ × ℕ) :
    ∀ b, (acc.1 ≤ S acc.2.1 acc.2.2 * S acc.2.1 acc.2.2 →
      (pivIn S a acc b).1 ≤ S (pivIn S a acc b).2.1 (pivIn S a acc b).2.2 *
        S (pivIn S a acc b).2.1 (pivIn S a acc b).2.2) ∧
      acc.1 ≤ (pivIn S a acc b).1 ∧
      ∀ b' < b, a < b' → S a b' * S a b' ≤ (pivIn S a acc b).1 := by
  intro b
  induction b with
  | zero => exact ⟨id, le_rfl, fun b' h => absurd h (by omega)⟩
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have g := pivStep_ge S (pivIn S a acc b) a b
    refine ⟨fun h => pivStep_inv S _ a b (h1 h), le_trans h2 g.1, fun b' hb' hab => ?_⟩
    simp only [pivIn]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb' with h | h
    · exact le_trans (h3 b' h hab) g.1
    · subst h; exact g.2 hab

theorem pivOut_props (S : ℕ → ℕ → ℝ) (n : ℕ) (hS01 : 0 ≤ S 0 1 * S 0 1) :
    ∀ a, (pivOut S n a).1 ≤ S (pivOut S n a).2.1 (pivOut S n a).2.2 *
        S (pivOut S n a).2.1 (pivOut S n a).2.2 ∧
      ∀ a' < a, ∀ b' < n, a' < b' → S a' b' * S a' b' ≤ (pivOut S n a).1 := by
  intro a
  induction a with
  | zero => exact ⟨hS01, fun a' h => absurd h (by omega)⟩
  | succ a ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨i1, i2, i3⟩ := pivIn_props S a (pivOut S n a) n
    refine ⟨i1 h1, fun a' ha' b' hb' hab => ?_⟩
    simp only [pivOut]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha' with h | h
    · exact le_trans (h2 a' h b' hb' hab) i2
    · subst h; exact i3 b' hb' hab

/-- The pivot is a largest off-diagonal entry. -/
theorem pivot_max (S : ℕ → ℕ → ℝ) (n : ℕ) (hS : ∀ a < n, ∀ b < n, S a b = S b a)
    (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    S a b ^ 2 ≤ S (pivOut S n n).2.1 (pivOut S n n).2.2 ^ 2 := by
  obtain ⟨h1, h2⟩ := pivOut_props S n (mul_self_nonneg _) n
  rw [sq, sq]
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact le_trans (h2 a ha b hb h) h1
  · rw [hS a ha b hb]; exact le_trans (h2 b hb a ha h) h1

theorem offN_le_pivot (S : ℕ → ℕ → ℝ) (n : ℕ) (hS : ∀ a < n, ∀ b < n, S a b = S b a) :
    offN n S ≤ (n : ℝ) * n * S (pivOut S n n).2.1 (pivOut S n n).2.2 ^ 2 := by
  unfold offN
  calc ∑ a ∈ range n, ∑ b ∈ range n, (if a = b then 0 else S a b ^ 2)
      ≤ ∑ a ∈ range n, ∑ b ∈ range n, S (pivOut S n n).2.1 (pivOut S n n).2.2 ^ 2 := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        split_ifs with h
        · positivity
        · exact pivot_max S n hS a b (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) h
    _ = (n : ℝ) * n * S (pivOut S n n).2.1 (pivOut S n n).2.2 ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-! ### One rotation -/

theorem rotCS_zero (S : ℕ → ℕ → ℝ) (P Q : ℕ) (hS : S P Q = S Q P) :
    (rotCS S P Q).2 * ((rotCS S P Q).1 * S P P - (rotCS S P Q).2 * S Q P) +
      (rotCS S P Q).1 * ((rotCS S P Q).1 * S P Q - (rotCS S P Q).2 * S Q Q) = 0 := by
  rw [← hS]
  by_cases h0 : S P Q * S P Q ≤ 0
  · have h00 : S P Q = 0 := by nlinarith [mul_self_nonneg (S P Q)]
    have hr : rotCS S P Q = (1, 0) := by unfold rotCS; rw [if_pos h0]
    rw [hr, h00]; ring
  · have hne : S P Q ≠ 0 := fun h => h0 (by rw [h]; simp)
    simp only [rotCS, if_neg h0]
    set θ' := (S Q Q - S P P) / (2 * S P Q) with hθ'
    set r := Real.sqrt (θ' * θ' + 1) with hr
    set t := r - θ' with ht
    set c0 := (1 : ℝ) / Real.sqrt (1 + t * t) with hc0
    have hr2 : r * r = θ' * θ' + 1 := Real.mul_self_sqrt (add_nonneg (mul_self_nonneg θ') zero_le_one)
    have hquad : t * t + 2 * θ' * t - 1 = 0 := by rw [ht]; linear_combination hr2
    have hdiff : S P P - S Q Q = -(2 * θ' * S P Q) := by rw [hθ']; field_simp; ring
    have key : t * c0 * (c0 * S P P - t * c0 * S P Q) + c0 * (c0 * S P Q - t * c0 * S Q Q) =
        c0 * c0 * (t * (S P P - S Q Q) + (1 - t * t) * S P Q) := by ring
    rw [key, hdiff]
    have key2 : t * -(2 * θ' * S P Q) + (1 - t * t) * S P Q =
        -(S P Q) * (t * t + 2 * θ' * t - 1) := by ring
    rw [key2, hquad]; ring

/-- The entries of one Jacobi step. -/
theorem jacStep_entry (n : ℕ) (hn : 2 ≤ n) (S V : ℕ → ℕ → ℝ) (a b : ℕ) (ha : a < n) (hb : b < n) :
    (jacStepM n S V).1 a b = rotV (pivOut S n n).2.1 (pivOut S n n).2.2
      (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).1
      (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).2
      (fun e => rotV (pivOut S n n).2.1 (pivOut S n n).2.2
        (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).1
        (rotCS S (pivOut S n n).2.1 (pivOut S n n).2.2).2 (fun f => S f e) a) b := by
  obtain ⟨hPQ, hQ⟩ := pivOut_lt S n hn n
  exact conj_entry n _ _ _ _ (by omega) hQ (by omega) S a b ha hb

theorem conj_symm (n : ℕ) (J S : ℕ → ℕ → ℝ) (hS : ∀ a < n, ∀ b < n, S a b = S b a) (a b : ℕ) :
    mulTM n (mulM n J S) J a b = mulTM n (mulM n J S) J b a := by
  unfold mulTM mulM
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [hS x (Finset.mem_range.1 hx) y (Finset.mem_range.1 hy)]
  ring

theorem jacStep_symm (n : ℕ) (S V : ℕ → ℕ → ℝ) (hS : ∀ a < n, ∀ b < n, S a b = S b a) :
    ∀ a < n, ∀ b < n, (jacStepM n S V).1 a b = (jacStepM n S V).1 b a :=
  fun a _ b _ => conj_symm n _ S hS a b

theorem jacStep_offN (n : ℕ) (hn : 2 ≤ n) (S V : ℕ → ℕ → ℝ) (hS : ∀ a < n, ∀ b < n, S a b = S b a) :
    offN n (jacStepM n S V).1 =
      offN n S - 2 * S (pivOut S n n).2.1 (pivOut S n n).2.2 ^ 2 := by
  obtain ⟨hPQ, hQ⟩ := pivOut_lt S n hn n
  set P := (pivOut S n n).2.1 with hPdef
  set Q := (pivOut S n n).2.2 with hQdef
  have hP : P < n := by omega
  have hne : P ≠ Q := by omega
  set c := (rotCS S P Q).1 with hc
  set s := (rotCS S P Q).2 with hs
  have hcs : c * c + s * s = 1 := rotCS_sq S P Q
  set S' := (jacStepM n S V).1 with hS'
  have hent : ∀ a < n, ∀ b < n,
      S' a b = rotV P Q c s (fun e => rotV P Q c s (fun f => S f e) a) b :=
    fun a ha b hb => jacStep_entry n hn S V a b ha hb
  -- Frobenius invariance
  have hfro : froN n S' = froN n S := by
    unfold froN
    calc ∑ a ∈ range n, ∑ b ∈ range n, S' a b ^ 2
        = ∑ a ∈ range n, ∑ b ∈ range n, rotV P Q c s (fun f => S f b) a ^ 2 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.sum_congr rfl fun b hb => by
            rw [hent a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb)]]
          exact rotV_norm n P Q c s hP hQ hne hcs _
      _ = ∑ b ∈ range n, ∑ a ∈ range n, rotV P Q c s (fun f => S f b) a ^ 2 := Finset.sum_comm
      _ = ∑ b ∈ range n, ∑ a ∈ range n, S a b ^ 2 :=
          Finset.sum_congr rfl fun b _ => rotV_norm n P Q c s hP hQ hne hcs _
      _ = ∑ a ∈ range n, ∑ b ∈ range n, S a b ^ 2 := Finset.sum_comm
  -- the pivot entry becomes zero
  have hzero : S' P Q = 0 := by
    rw [hent P hP Q hQ]
    have := rotCS_zero S P Q (hS P hP Q hQ)
    simp only [rotV, if_true, if_false, eq_self_iff_true, hne, Ne.symm hne]
    linear_combination this
  have hdg : dgN n S' = dgN n S + 2 * S P Q ^ 2 := by
    unfold dgN
    have h : ∑ a ∈ range n, (S' a a ^ 2 - S a a ^ 2) = 2 * S P Q ^ 2 := by
      rw [Finset.sum_eq_add P Q hne]
      · rw [hent P hP P hP, hent Q hQ Q hQ]
        have hz := hzero
        rw [hent P hP Q hQ] at hz
        simp only [rotV, if_true, if_false, eq_self_iff_true, hne, Ne.symm hne] at hz ⊢
        have hsym := hS P hP Q hQ
        rw [hsym] at hz ⊢
        linear_combination (c * c + s * s + 1) * (S P P ^ 2 + S Q Q ^ 2 + 2 * S Q P ^ 2) * hcs -
          2 * (s * (c * S P P - s * S Q P) + c * (c * S Q P - s * S Q Q)) * hz
      · intro a ha ⟨h1, h2⟩
        rw [hent a (Finset.mem_range.1 ha) a (Finset.mem_range.1 ha)]
        simp [rotV, h1, h2]
      · intro h; exact absurd (Finset.mem_range.2 hP) h
      · intro h; exact absurd (Finset.mem_range.2 hQ) h
    rw [Finset.sum_sub_distrib] at h
    linarith
  rw [offN_eq, offN_eq, hfro, hdg]
  ring

theorem jacStep_contract (n : ℕ) (hn : 2 ≤ n) (S V : ℕ → ℕ → ℝ)
    (hS : ∀ a < n, ∀ b < n, S a b = S b a) :
    offN n (jacStepM n S V).1 ≤ (1 - 2 / ((n : ℝ) * n)) * offN n S := by
  rw [jacStep_offN n hn S V hS]
  have h := offN_le_pivot S n hS
  have hn0 : (0 : ℝ) < (n : ℝ) * n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have : 2 / ((n : ℝ) * n) * offN n S ≤ 2 * S (pivOut S n n).2.1 (pivOut S n n).2.2 ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    nlinarith
  linarith

theorem jacM_symm_off (n : ℕ) (hn : 2 ≤ n) (S V : ℕ → ℕ → ℝ) (hS : ∀ a < n, ∀ b < n, S a b = S b a) :
    ∀ t, (∀ a < n, ∀ b < n, (jacM n S V t).1 a b = (jacM n S V t).1 b a) ∧
      offN n (jacM n S V t).1 ≤ (1 - 2 / ((n : ℝ) * n)) ^ t * offN n S := by
  intro t
  induction t with
  | zero => exact ⟨hS, by simp [jacM]⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have hn0 : 0 ≤ 1 - 2 / ((n : ℝ) * n) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [sub_nonneg, div_le_one (by nlinarith)]
      nlinarith
    refine ⟨jacStep_symm n _ _ h1, ?_⟩
    simp only [jacM]
    calc offN n (jacStepM n (jacM n S V t).1 (jacM n S V t).2).1
        ≤ (1 - 2 / ((n : ℝ) * n)) * offN n (jacM n S V t).1 := jacStep_contract n hn _ _ h1
      _ ≤ (1 - 2 / ((n : ℝ) * n)) * ((1 - 2 / ((n : ℝ) * n)) ^ t * offN n S) := by gcongr
      _ = (1 - 2 / ((n : ℝ) * n)) ^ (t + 1) * offN n S := by rw [pow_succ]; ring

/-! ### Conjugation by the accumulated rotation -/

def conjM (n : ℕ) (V S : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  ∑ e ∈ range n, ∑ f ∈ range n, V a e * S e f * V b f

theorem sum4_perm (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ e ∈ s, ∑ f ∈ s, ∑ g ∈ s, ∑ h ∈ s, F e f g h =
      ∑ g ∈ s, ∑ h ∈ s, ∑ f ∈ s, ∑ e ∈ s, F e f g h := by
  calc ∑ e ∈ s, ∑ f ∈ s, ∑ g ∈ s, ∑ h ∈ s, F e f g h
      = ∑ f ∈ s, ∑ e ∈ s, ∑ g ∈ s, ∑ h ∈ s, F e f g h := Finset.sum_comm
    _ = ∑ f ∈ s, ∑ g ∈ s, ∑ e ∈ s, ∑ h ∈ s, F e f g h :=
        Finset.sum_congr rfl fun f _ => Finset.sum_comm
    _ = ∑ f ∈ s, ∑ g ∈ s, ∑ h ∈ s, ∑ e ∈ s, F e f g h :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = ∑ g ∈ s, ∑ f ∈ s, ∑ h ∈ s, ∑ e ∈ s, F e f g h := Finset.sum_comm
    _ = ∑ g ∈ s, ∑ h ∈ s, ∑ f ∈ s, ∑ e ∈ s, F e f g h :=
        Finset.sum_congr rfl fun g _ => Finset.sum_comm

theorem conjM_step (n : ℕ) (J V S0 S : ℕ → ℕ → ℝ)
    (hS : ∀ a < n, ∀ b < n, S a b = conjM n V S0 a b) (a b : ℕ) :
    mulTM n (mulM n J S) J a b = conjM n (mulM n J V) S0 a b := by
  unfold mulTM mulM conjM
  have e1 : ∀ e ∈ range n, (∑ f ∈ range n, J a f * S f e) * J b e =
      ∑ f ∈ range n, ∑ g ∈ range n, ∑ h ∈ range n, J a f * V f g * S0 g h * V e h * J b e := by
    intro e he
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [hS f (Finset.mem_range.1 hf) e (Finset.mem_range.1 he)]
    unfold conjM
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [Finset.sum_congr rfl e1]
  have e2 : ∀ g ∈ range n, ∑ h ∈ range n, (∑ f ∈ range n, J a f * V f g) * S0 g h *
      (∑ e ∈ range n, J b e * V e h) =
      ∑ h ∈ range n, ∑ f ∈ range n, ∑ e ∈ range n, J a f * V f g * S0 g h * V e h * J b e := by
    intro g _
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [Finset.sum_congr rfl e2]
  exact sum4_perm (range n) (fun e f g h => J a f * V f g * S0 g h * V e h * J b e)

theorem conjM_id (n : ℕ) (S : ℕ → ℕ → ℝ) (a b : ℕ) (ha : a < n) (hb : b < n) :
    conjM n idM S a b = S a b := by
  unfold conjM
  rw [Finset.sum_eq_single a (fun e _ he => Finset.sum_eq_zero fun f _ => by simp [idM, Ne.symm he])
    (fun h => absurd (Finset.mem_range.2 ha) h)]
  rw [Finset.sum_eq_single b (fun f _ hf => by simp [idM, Ne.symm hf])
    (fun h => absurd (Finset.mem_range.2 hb) h)]
  simp [idM]

theorem jacM_conj (n : ℕ) (S V : ℕ → ℕ → ℝ) (hV : ∀ a < n, ∀ b < n, S a b = conjM n V S a b) :
    ∀ t, ∀ a < n, ∀ b < n, (jacM n S V t).1 a b = conjM n (jacM n S V t).2 S a b := by
  intro t
  induction t with
  | zero => exact hV
  | succ t ih =>
    intro a _ b _
    exact conjM_step n _ _ S _ ih a b

theorem jacFinal_conj (n tJ : ℕ) (S : ℕ → ℕ → ℝ) :
    ∀ a < n, ∀ b < n, (jacFinal n tJ S).1 a b = conjM n (jacFinal n tJ S).2 S a b := by
  unfold jacFinal
  split_ifs with h
  · exact jacM_conj n S idM (fun a ha b hb => (conjM_id n S a b ha hb).symm) tJ
  · exact fun a ha b hb => (conjM_id n S a b ha hb).symm

theorem jacFinal_symm (n tJ : ℕ) (S : ℕ → ℕ → ℝ) (hS : ∀ a < n, ∀ b < n, S a b = S b a) :
    ∀ a < n, ∀ b < n, (jacFinal n tJ S).1 a b = (jacFinal n tJ S).1 b a := by
  unfold jacFinal
  split_ifs with h
  · exact (jacM_symm_off n h S idM hS tJ).1
  · exact hS

/-- Columns of a square matrix with orthonormal rows are orthonormal. -/
theorem cols_orth (n : ℕ) (V : ℕ → ℕ → ℝ)
    (hV : ∀ a < n, ∀ b < n, mulTM n V V a b = if a = b then 1 else 0) :
    ∀ e < n, ∀ e' < n, ∑ a ∈ range n, V a e * V a e' = if e = e' then 1 else 0 := by
  intro e he e' he'
  have h1 : (Matrix.of fun a b : Fin n => V a b) * (Matrix.of fun a b : Fin n => V a b).transpose = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have := hV a a.2 b b.2
    simp only [mulTM] at this
    rw [Fin.sum_univ_eq_sum_range (fun e => V a e * V b e) n, this]
    simp [Fin.ext_iff]
  have h2 := mul_eq_one_comm.1 h1
  have := congrFun (congrFun h2 ⟨e, he⟩) ⟨e', he'⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] at this
  rw [Fin.sum_univ_eq_sum_range (fun a => V a e * V a e') n] at this
  rw [this]; simp [Fin.ext_iff]

/-- After `tJ ≥ N² log(N L / ε)` rotations the off-diagonal entries are at most `ε`. -/
theorem jacFinal_off (n N tJ : ℕ) (hnN : n ≤ N) (S : ℕ → ℕ → ℝ)
    (hS : ∀ a < n, ∀ b < n, S a b = S b a) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hSL : ∀ a < n, ∀ b < n, |S a b| ≤ L)
    (htJ : (N : ℝ) * N * Real.log (N * L / ε) ≤ tJ) :
    ∀ a < n, ∀ b < n, a ≠ b → |(jacFinal n tJ S).1 a b| ≤ ε := by
  intro a ha b hb hab
  unfold jacFinal
  split_ifs with hn
  · have hN : (2 : ℝ) ≤ N := by exact_mod_cast (le_trans hn hnN)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hNpos : (0 : ℝ) < N := by linarith
    obtain ⟨_, hoff⟩ := jacM_symm_off n hn S idM hS tJ
    have hentry := entry_sq_le_offN n (jacM n S idM tJ).1 a b ha hb hab
    have hoff0 : offN n S ≤ (n : ℝ) * n * L ^ 2 := by
      unfold offN
      calc ∑ a ∈ range n, ∑ b ∈ range n, (if a = b then 0 else S a b ^ 2)
          ≤ ∑ a ∈ range n, ∑ b ∈ range n, L ^ 2 := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
            split_ifs
            · positivity
            · have := hSL a (Finset.mem_range.1 ha) b (Finset.mem_range.1 hb)
              rw [← sq_abs]; gcongr
        _ = (n : ℝ) * n * L ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    -- the contraction factor
    set q := 1 - 2 / ((n : ℝ) * n) with hq
    have hq0 : 0 ≤ q := by
      rw [hq, sub_nonneg, div_le_one (by nlinarith)]; nlinarith
    have hqe : q ≤ Real.exp (-(2 / ((N : ℝ) * N))) := by
      have h1 : q ≤ Real.exp (-(2 / ((n : ℝ) * n))) := by
        have := Real.add_one_le_exp (-(2 / ((n : ℝ) * n))); rw [hq]; linarith
      refine le_trans h1 (Real.exp_le_exp.2 (neg_le_neg ?_))
      have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
      exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
    have hqt : q ^ tJ ≤ (ε / (N * L)) ^ 2 := by
      calc q ^ tJ ≤ Real.exp (-(2 / ((N : ℝ) * N))) ^ tJ := pow_le_pow_left₀ hq0 hqe tJ
        _ = Real.exp (-(2 / ((N : ℝ) * N)) * tJ) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(2 * Real.log (N * L / ε))) := by
            apply Real.exp_le_exp.2
            have hNN : (0 : ℝ) < (N : ℝ) * N := by positivity
            rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hNN]
            nlinarith [htJ]
        _ = (ε / (N * L)) ^ 2 := by
            rw [show -(2 * Real.log ((N : ℝ) * L / ε)) = Real.log ((ε / (N * L)) ^ 2) by
                  rw [Real.log_pow, ← inv_div, Real.log_inv]; push_cast; ring,
                Real.exp_log (by positivity)]
    have hfin : (jacM n S idM tJ).1 a b ^ 2 ≤ ε ^ 2 := by
      calc (jacM n S idM tJ).1 a b ^ 2 ≤ offN n (jacM n S idM tJ).1 := hentry
        _ ≤ q ^ tJ * offN n S := hoff
        _ ≤ (ε / (N * L)) ^ 2 * ((n : ℝ) * n * L ^ 2) :=
            mul_le_mul hqt hoff0 (offN_nonneg n S) (by positivity)
        _ ≤ (ε / (N * L)) ^ 2 * ((N : ℝ) * N * L ^ 2) := by
            have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
            have h1 : (n : ℝ) * n ≤ N * N := mul_le_mul hnN' hnN' (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε ^ 2 := by
            rw [div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    exact abs_le_of_sq_le_sq hfin hε.le
  · omega

/-! ### The selection -/

theorem selL_gt (S : ℕ → ℕ → ℝ) (θ : ℝ) (k : ℕ) : ∀ i, ∀ x ∈ selL S θ k i, θ < S x x := by
  intro i
  induction i with
  | zero => simp [selL]
  | succ i ih =>
    intro x hx
    simp only [selL] at hx
    split_ifs at hx with h1 h2
    · exact ih x hx
    · exact ih x hx
    · rcases List.mem_append.1 hx with h | h
      · exact ih x h
      · rw [List.mem_singleton] at h; subst h; linarith [not_le.1 h1]

theorem selL_full (S : ℕ → ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    ∀ i, ∀ b < i, θ < S b b → b ∉ selL S θ k i → (selL S θ k i).length = k := by
  intro i
  induction i with
  | zero => intro b hb; omega
  | succ i ih =>
    intro b hb hθ hnot
    have hle := selL_length_le S θ k (i + 1)
    simp only [selL] at hnot hle ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hbi | hbi
    · split_ifs at hnot hle ⊢ with h1 h2
      · exact ih b hbi hθ hnot
      · exact ih b hbi hθ hnot
      · exfalso
        have := ih b hbi hθ (fun h => hnot (List.mem_append_left _ h))
        omega
    · subst hbi
      have h1 : ¬ S b b - θ ≤ 0 := by linarith
      rw [if_neg h1] at hnot hle ⊢
      split_ifs at hnot hle ⊢ with h2
      · have := selL_length_le S θ k b; omega
      · exact absurd (List.mem_append_right _ (List.mem_singleton_self b)) hnot

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Sel` -/

section

open Finset

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # The selection and the residual -/

/-- The quadratic form `yᵀ A y` on the indices `< n`. -/
def qf (n : ℕ) (A : ℕ → ℕ → ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range n, ∑ a' ∈ range n, y a * y a' * A a a'

theorem sum22_swap {α β : Type*} (s : Finset α) (t : Finset β) (F : α → α → β → β → ℝ) :
    ∑ a ∈ s, ∑ a' ∈ s, ∑ j ∈ t, ∑ j' ∈ t, F a a' j j' =
      ∑ j ∈ t, ∑ j' ∈ t, ∑ a ∈ s, ∑ a' ∈ s, F a a' j j' := by
  calc ∑ a ∈ s, ∑ a' ∈ s, ∑ j ∈ t, ∑ j' ∈ t, F a a' j j'
      = ∑ a ∈ s, ∑ j ∈ t, ∑ a' ∈ s, ∑ j' ∈ t, F a a' j j' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ s, ∑ j ∈ t, ∑ j' ∈ t, ∑ a' ∈ s, F a a' j j' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j ∈ t, ∑ a ∈ s, ∑ j' ∈ t, ∑ a' ∈ s, F a a' j j' := Finset.sum_comm
    _ = ∑ j ∈ t, ∑ j' ∈ t, ∑ a ∈ s, ∑ a' ∈ s, F a a' j j' :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem qf_sub_le (n : ℕ) (A B : ℕ → ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a < n, ∀ b < n, |A a b - B a b| ≤ ε) (y : ℕ → ℝ) :
    qf n A y - qf n B y ≤ ε * n * ∑ a ∈ range n, y a ^ 2 := by
  have h1 : qf n A y - qf n B y ≤ ε * (∑ a ∈ range n, |y a|) ^ 2 := by
    unfold qf
    rw [← Finset.sum_sub_distrib]
    calc ∑ a ∈ range n, (∑ a' ∈ range n, y a * y a' * A a a' - ∑ a' ∈ range n, y a * y a' * B a a')
        = ∑ a ∈ range n, ∑ a' ∈ range n, y a * y a' * (A a a' - B a a') := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a' _ => by ring
      _ ≤ ∑ a ∈ range n, ∑ a' ∈ range n, |y a| * |y a'| * ε := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun a' ha' => ?_
          have := h a (Finset.mem_range.1 ha) a' (Finset.mem_range.1 ha')
          calc y a * y a' * (A a a' - B a a') ≤ |y a * y a' * (A a a' - B a a')| := le_abs_self _
            _ = |y a| * |y a'| * |A a a' - B a a'| := by rw [abs_mul, abs_mul]
            _ ≤ |y a| * |y a'| * ε := by gcongr
      _ = ε * (∑ a ∈ range n, |y a|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a' _ => by ring
  have h2 : (∑ a ∈ range n, |y a|) ^ 2 ≤ n * ∑ a ∈ range n, y a ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun a => |y a|)
    simp only [sq_abs, Finset.card_range] at this
    exact this
  calc qf n A y - qf n B y ≤ ε * (∑ a ∈ range n, |y a|) ^ 2 := h1
    _ ≤ ε * (n * ∑ a ∈ range n, y a ^ 2) := mul_le_mul_of_nonneg_left h2 hε
    _ = ε * n * ∑ a ∈ range n, y a ^ 2 := by ring

theorem qf_conj (n : ℕ) (V Sh : ℕ → ℕ → ℝ) (b : ℕ) :
    qf n Sh (fun a => V b a) = conjM n V Sh b b := by
  unfold qf conjM
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

theorem qf_rank {s : ℕ} (n : ℕ) (cc : Fin s → ℝ) (zz : Fin s → ℕ → ℝ) (y : ℕ → ℝ) :
    qf n (fun a a' => ∑ i, cc i * zz i a * zz i a') y =
      ∑ i, cc i * (∑ a ∈ range n, y a * zz i a) ^ 2 := by
  unfold qf
  calc ∑ a ∈ range n, ∑ a' ∈ range n, y a * y a' * ∑ i, cc i * zz i a * zz i a'
      = ∑ a ∈ range n, ∑ a' ∈ range n, ∑ i, cc i * ((y a * zz i a) * (y a' * zz i a')) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ a ∈ range n, ∑ i, ∑ a' ∈ range n, cc i * ((y a * zz i a) * (y a' * zz i a')) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a ∈ range n, ∑ a' ∈ range n, cc i * ((y a * zz i a) * (y a' * zz i a')) :=
        Finset.sum_comm
    _ = ∑ i, cc i * (∑ a ∈ range n, y a * zz i a) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]

/-- **The kernel argument.** When the moment matrix is close to a matrix of rank `≤ k` and the
rotated matrix is nearly diagonal, every unselected index has a small diagonal entry. -/
theorem sel_complete (n N k s : ℕ) (hnN : n ≤ N) (hsk : s ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Sh : ℕ → ℕ → ℝ) (cc : Fin s → ℝ) (hc : ∀ i, 0 ≤ cc i) (zz : Fin s → ℕ → ℝ)
    (hclose : ∀ a < n, ∀ b < n, |Sh a b - ∑ i, cc i * zz i a * zz i b| ≤ ε)
    (S' V : ℕ → ℕ → ℝ) (hconj : ∀ a < n, ∀ b < n, S' a b = conjM n V Sh a b)
    (hrow : ∀ a < n, ∀ b < n, mulTM n V V a b = if a = b then 1 else 0)
    (hoff : ∀ a < n, ∀ b < n, a ≠ b → |S' a b| ≤ ε) :
    ∀ b < n, b ∉ selL S' (3 * N * ε) k n → S' b b ≤ 3 * N * ε := by
  intro b₀ hb₀ hnot
  by_contra hgt
  push Not at hgt
  set θ := 3 * (N : ℝ) * ε with hθ
  have hfull := selL_full S' θ k n b₀ hb₀ hgt hnot
  set B := b₀ :: selL S' θ k n with hB
  have hBlen : B.length = k + 1 := by simp [hB, hfull]
  have hBnd : B.Nodup := List.nodup_cons.2 ⟨hnot, selL_sorted S' θ k n⟩
  have hBlt : ∀ x ∈ B, x < n := by
    intro x hx
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; exact hb₀
    · exact selL_lt S' θ k n x h
  have hBgt : ∀ x ∈ B, θ < S' x x := by
    intro x hx
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; exact hgt
    · exact selL_gt S' θ k n x h
  have hkn : k + 1 ≤ n := by
    have h1 : B.toFinset.card = B.length := List.toFinset_card_of_nodup hBnd
    have h2 : B.toFinset ⊆ range n := fun x hx =>
      Finset.mem_range.2 (hBlt x (List.mem_toFinset.1 hx))
    have := Finset.card_le_card h2
    rw [Finset.card_range, h1, hBlen] at this
    exact this
  -- the coefficient vectors `(⟨V_b, z_i⟩)_i` of the `k + 1` rows are dependent
  let f : Fin B.length → (Fin s → ℝ) := fun j i => ∑ a ∈ range n, V (B.get j) a * zz i a
  have hnli : ¬ LinearIndependent ℝ f := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun, hBlen] at this
    omega
  obtain ⟨g, hg0, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.1 hnli
  set x : ℕ → ℝ := fun a => ∑ j, g j * V (B.get j) a with hx
  have hxz : ∀ i, ∑ a ∈ range n, x a * zz i a = 0 := by
    intro i
    have h := congrFun hg0 i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f] at h
    rw [← h]
    simp only [hx, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  have hrowB : ∀ j j' : Fin B.length,
      ∑ a ∈ range n, V (B.get j) a * V (B.get j') a = if j = j' then 1 else 0 := by
    intro j j'
    have := hrow (B.get j) (hBlt _ (List.get_mem B j)) (B.get j') (hBlt _ (List.get_mem B j'))
    simp only [mulTM] at this
    rw [this]
    by_cases hjj : j = j'
    · subst hjj; simp
    · rw [if_neg (fun h => hjj (hBnd.get_inj_iff.1 h)), if_neg hjj]
  have hxx : ∑ a ∈ range n, x a ^ 2 = ∑ j, g j ^ 2 := by
    calc ∑ a ∈ range n, x a ^ 2
        = ∑ a ∈ range n, ∑ j, ∑ j', g j * g j' * (V (B.get j) a * V (B.get j') a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [hx, sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
      _ = ∑ j, ∑ a ∈ range n, ∑ j', g j * g j' * (V (B.get j) a * V (B.get j') a) :=
          Finset.sum_comm
      _ = ∑ j, ∑ j', ∑ a ∈ range n, g j * g j' * (V (B.get j) a * V (B.get j') a) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j, ∑ j', g j * g j' * (if j = j' then 1 else 0) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [← Finset.mul_sum, hrowB]
      _ = ∑ j, g j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), sq]
  -- the quadratic form of `Ŝ` at `x`
  have hq : qf n Sh x = ∑ j, ∑ j', g j * g j' * S' (B.get j) (B.get j') := by
    unfold qf
    calc ∑ a ∈ range n, ∑ a' ∈ range n, x a * x a' * Sh a a'
        = ∑ a ∈ range n, ∑ a' ∈ range n, ∑ j, ∑ j',
            g j * g j' * (V (B.get j) a * Sh a a' * V (B.get j') a') := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
          have e : x a * x a' = ∑ j, ∑ j', (g j * V (B.get j) a) * (g j' * V (B.get j') a') := by
            simp only [hx, Finset.sum_mul_sum]
          rw [e, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j' _ => by ring
      _ = ∑ j, ∑ j', ∑ a ∈ range n, ∑ a' ∈ range n,
            g j * g j' * (V (B.get j) a * Sh a a' * V (B.get j') a') :=
          sum22_swap (range n) Finset.univ _
      _ = ∑ j, ∑ j', g j * g j' * S' (B.get j) (B.get j') := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          rw [hconj _ (hBlt _ (List.get_mem B j)) _ (hBlt _ (List.get_mem B j')), conjM,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  -- lower bound from the near-diagonal structure
  have hlow : θ * ∑ j, g j ^ 2 - ε * (∑ j, |g j|) ^ 2 ≤ qf n Sh x := by
    rw [hq]
    have h1 : ∀ j j', (if j = j' then θ * g j ^ 2 else 0) - ε * (|g j| * |g j'|) ≤
        g j * g j' * S' (B.get j) (B.get j') := by
      intro j j'
      by_cases hjj : j = j'
      · subst hjj
        rw [if_pos rfl]
        have h2 := hBgt _ (List.get_mem B j)
        have h3 : 0 ≤ ε * (|g j| * |g j|) := by positivity
        have h4 : θ * g j ^ 2 ≤ g j * g j * S' (B.get j) (B.get j) := by
          rw [sq]; nlinarith [mul_self_nonneg (g j)]
        linarith
      · rw [if_neg hjj]
        have hne : B.get j ≠ B.get j' := fun h => hjj (hBnd.get_inj_iff.1 h)
        have h2 := hoff _ (hBlt _ (List.get_mem B j)) _ (hBlt _ (List.get_mem B j')) hne
        have h3 : -(g j * g j' * S' (B.get j) (B.get j')) ≤ ε * (|g j| * |g j'|) := by
          calc -(g j * g j' * S' (B.get j) (B.get j'))
              ≤ |g j * g j' * S' (B.get j) (B.get j')| := neg_le_abs _
            _ = |g j| * |g j'| * |S' (B.get j) (B.get j')| := by rw [abs_mul, abs_mul]
            _ ≤ |g j| * |g j'| * ε := by gcongr
            _ = ε * (|g j| * |g j'|) := by ring
        linarith
    calc θ * ∑ j, g j ^ 2 - ε * (∑ j, |g j|) ^ 2
        = ∑ j, ∑ j', ((if j = j' then θ * g j ^ 2 else 0) - ε * (|g j| * |g j'|)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ j, ∑ j', g j * g j' * S' (B.get j) (B.get j') :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => h1 j j'
  -- upper bound from `x ⊥ z_i`
  have hM0 : qf n (fun a a' => ∑ i, cc i * zz i a * zz i a') x = 0 := by
    rw [qf_rank]
    exact Finset.sum_eq_zero fun i _ => by rw [hxz i]; ring
  have hup : qf n Sh x ≤ ε * n * ∑ j, g j ^ 2 := by
    have := qf_sub_le n Sh (fun a a' => ∑ i, cc i * zz i a * zz i a') hε.le hclose x
    rw [hM0, hxx] at this
    linarith
  -- comparison
  have hcs : (∑ j, |g j|) ^ 2 ≤ (k + 1 : ℕ) * ∑ j, g j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin B.length)))
      (f := fun j => |g j|)
    simp only [sq_abs, Finset.card_univ, Fintype.card_fin, hBlen] at this
    exact this
  have hG : 0 < ∑ j, g j ^ 2 := by
    have h1 : g j₀ ^ 2 ≤ ∑ j, g j ^ 2 :=
      Finset.single_le_sum (f := fun j => g j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
    have h2 : 0 < g j₀ ^ 2 := by positivity
    linarith
  have hkn' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith
  have key : (θ - ε * (k + 1 : ℕ) - ε * n) * ∑ j, g j ^ 2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hcs hε.le
    nlinarith
  have key2 : θ - ε * (k + 1 : ℕ) - ε * n ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos hcon hG
    linarith
  rw [hθ] at key2
  nlinarith

/-- **The residual bound** after the selection. -/
theorem resid_bound (n N k s : ℕ) (hnN : n ≤ N) (hsk : s ≤ k) {ε : ℝ} (hε : 0 < ε)
    (Sh : ℕ → ℕ → ℝ) (cc : Fin s → ℝ) (hc : ∀ i, 0 ≤ cc i) (zz : Fin s → ℕ → ℝ)
    (hclose : ∀ a < n, ∀ b < n, |Sh a b - ∑ i, cc i * zz i a * zz i b| ≤ ε)
    (S' V : ℕ → ℕ → ℝ) (hconj : ∀ a < n, ∀ b < n, S' a b = conjM n V Sh a b)
    (hrow : ∀ a < n, ∀ b < n, mulTM n V V a b = if a = b then 1 else 0)
    (hoff : ∀ a < n, ∀ b < n, a ≠ b → |S' a b| ≤ ε) :
    ∑ b ∈ (range n).filter (fun b => b ∉ selL S' (3 * N * ε) k n),
      ∑ i, cc i * (∑ a ∈ range n, V b a * zz i a) ^ 2 ≤ 4 * N * N * ε := by
  have hsel := sel_complete n N k s hnN hsk hε Sh cc hc zz hclose S' V hconj hrow hoff
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hterm : ∀ b ∈ (range n).filter (fun b => b ∉ selL S' (3 * N * ε) k n),
      ∑ i, cc i * (∑ a ∈ range n, V b a * zz i a) ^ 2 ≤ 4 * N * ε := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    have h1 := qf_rank n cc zz (fun a => V b a)
    have h2 : qf n Sh (fun a => V b a) = S' b b := by rw [qf_conj, hconj b hb.1 b hb.1]
    have h3 := qf_sub_le n (fun a a' => ∑ i, cc i * zz i a * zz i a') Sh hε.le
      (fun a ha b' hb' => by rw [abs_sub_comm]; exact hclose a ha b' hb') (fun a => V b a)
    have h4 : ∑ a ∈ range n, V b a ^ 2 = 1 := by
      have := hrow b hb.1 b hb.1
      simp only [mulTM, if_true] at this
      rw [← this]
      exact Finset.sum_congr rfl fun a _ => sq _
    have h5 := hsel b hb.1 hb.2
    rw [h4, h2] at h3
    rw [← h1]
    nlinarith
  calc ∑ b ∈ (range n).filter (fun b => b ∉ selL S' (3 * N * ε) k n),
        ∑ i, cc i * (∑ a ∈ range n, V b a * zz i a) ^ 2
      ≤ ∑ b ∈ (range n).filter (fun b => b ∉ selL S' (3 * N * ε) k n), 4 * N * ε :=
        Finset.sum_le_sum hterm
    _ = ((range n).filter (fun b => b ∉ selL S' (3 * N * ε) k n)).card * (4 * N * ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (4 * N * ε) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 := Finset.card_filter_le (range n) (fun b => b ∉ selL S' (3 * N * ε) k n)
        rw [Finset.card_range] at h1
        exact le_trans (by exact_mod_cast h1) hnN'
    _ = 4 * N * N * ε := by ring

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Cost` -/

section

/-!
# Running-time bounds: the generic part

`PBnd β σ`: every pointer register `p` holds at most `β p` (after `toNat`).
Under `PBnd`, the work of an expression is bounded by a syntactic function `cb` of `β`
(`NE.cost_le`, `RE.cost_le`).  For statements, `HS.Safe` collects what is needed along the
execution (pointer bounds at every evaluated statement, the values of `ceil`, the channel costs),
and `HS.cost_le_cb` bounds the work by `HS.cb`.  `HS.SynOK` is a syntactic sufficient condition
(no `ceil`, bounded pointer assignments, loops keep their counter) under which `Safe` and `PBnd`
propagate (`HS.synOK_safe`).  Finally `cb ≤ X ^ deg` for `X` above all bounds and literals.
-/

open MeasureTheory

namespace GaussMixGated.ExactReal
namespace P41

open Stmt

/-- Every pointer register `p` is bounded by `β p`. -/
def PBnd (β : ℕ → ℕ) (σ : State) : Prop := ∀ p, (σ.ptrs p).toNat ≤ β p

namespace NE

/-- A bound on the value. -/
def vb (β ρ : ℕ → ℕ) : NE → ℕ
  | lit c => c
  | var p => β p
  | bv i => ρ i
  | add a b => a.vb β ρ + b.vb β ρ
  | mul a b => a.vb β ρ * b.vb β ρ

/-- A bound on the work. -/
def cb (β ρ : ℕ → ℕ) : NE → ℕ
  | lit _ => 1
  | var _ => 4
  | bv _ => 1
  | add a b => a.cb β ρ + b.cb β ρ + (4 * b.vb β ρ + 3)
  | mul a b => a.cb β ρ + b.cb β ρ + (a.vb β ρ * (4 * b.vb β ρ + 5) + 3)

theorem den_le {β ρ : ℕ → ℕ} {σ : State} {ev : ℕ → ℕ} (hβ : PBnd β σ) (hρ : ∀ i, ev i ≤ ρ i) :
    ∀ e : NE, e.den σ ev ≤ e.vb β ρ
  | lit _ => le_rfl
  | var p => hβ p
  | bv i => hρ i
  | add a b => Nat.add_le_add (den_le hβ hρ a) (den_le hβ hρ b)
  | mul a b => Nat.mul_le_mul (den_le hβ hρ a) (den_le hβ hρ b)

theorem cost_le {β ρ : ℕ → ℕ} {σ : State} {ev : ℕ → ℕ} (hβ : PBnd β σ) (hρ : ∀ i, ev i ≤ ρ i) :
    ∀ e : NE, e.cost σ ev ≤ e.cb β ρ
  | lit _ => le_rfl
  | var p => by simp only [cost, cb]; split_ifs <;> omega
  | bv _ => le_rfl
  | add a b => by
      have h1 := cost_le hβ hρ a; have h2 := cost_le hβ hρ b; have h3 := den_le hβ hρ b
      simp only [cost, cb]; omega
  | mul a b => by
      have h1 := cost_le hβ hρ a; have h2 := cost_le hβ hρ b
      have h3 : a.den σ ev * (4 * b.den σ ev + 5) ≤ a.vb β ρ * (4 * b.vb β ρ + 5) :=
        Nat.mul_le_mul (den_le hβ hρ a) (by have := den_le hβ hρ b; omega)
      simp only [cost, cb]; omega

end NE

namespace RE

/-- A bound on the work (`ρ` bounds the bound variables). -/
def cb (β : ℕ → ℕ) : RE → (ℕ → ℕ) → ℕ
  | lit _, _ => 1
  | var _, _ => 2
  | arr j i, ρ => i.cb β ρ + (i.vb β ρ * (RR + 4) + j + 4) + 1
  | cel i, ρ => i.cb β ρ + 1
  | pt i, ρ => i.cb β ρ + (4 * i.vb β ρ + 3) + 1
  | nat i, ρ => i.cb β ρ + (4 * i.vb β ρ + 4)
  | add a b, ρ => a.cb β ρ + b.cb β ρ + 1
  | sub a b, ρ => a.cb β ρ + b.cb β ρ + 1
  | mul a b, ρ => a.cb β ρ + b.cb β ρ + 1
  | div a b, ρ => a.cb β ρ + b.cb β ρ + 1
  | sqrt a, ρ => a.cb β ρ + 1
  | exp a, ρ => a.cb β ρ + 1
  | log a, ρ => a.cb β ρ + 1
  | ifle c a b, ρ => c.cb β ρ + (a.cb β ρ + b.cb β ρ + 2)
  | ifn i j a b, ρ => i.cb β ρ + j.cb β ρ + (a.cb β ρ + b.cb β ρ + 2)
  | sum m b, ρ => m.cb β ρ + 1 + (2 + m.vb β ρ * (b.cb β (cons (m.vb β ρ) ρ) + 4)) + 2

theorem cost_le {β : ℕ → ℕ} {σ : State} (hβ : PBnd β σ) :
    ∀ (e : RE) (ev ρ : ℕ → ℕ), (∀ i, ev i ≤ ρ i) → e.cost σ ev ≤ e.cb β ρ := by
  intro e
  induction e with
  | lit _ => intro ev ρ _; simp [cost, cb]
  | var _ => intro ev ρ _; simp [cost, cb]
  | arr j i =>
    intro ev ρ hρ
    have h1 := NE.cost_le hβ hρ i
    have h2 := Nat.mul_le_mul_right (RR + 4) (NE.den_le hβ hρ i)
    simp only [cost, cb]; omega
  | cel i =>
    intro ev ρ hρ
    have h1 := NE.cost_le hβ hρ i
    simp only [cost, cb]; omega
  | pt i =>
    intro ev ρ hρ
    have h1 := NE.cost_le hβ hρ i; have h2 := NE.den_le hβ hρ i
    simp only [cost, cb]; omega
  | nat i =>
    intro ev ρ hρ
    have h1 := NE.cost_le hβ hρ i; have h2 := NE.den_le hβ hρ i
    simp only [cost, cb]; omega
  | add a b iha ihb =>
    intro ev ρ hρ; have := iha ev ρ hρ; have := ihb ev ρ hρ; simp only [cost, cb]; omega
  | sub a b iha ihb =>
    intro ev ρ hρ; have := iha ev ρ hρ; have := ihb ev ρ hρ; simp only [cost, cb]; omega
  | mul a b iha ihb =>
    intro ev ρ hρ; have := iha ev ρ hρ; have := ihb ev ρ hρ; simp only [cost, cb]; omega
  | div a b iha ihb =>
    intro ev ρ hρ; have := iha ev ρ hρ; have := ihb ev ρ hρ; simp only [cost, cb]; omega
  | sqrt a iha => intro ev ρ hρ; have := iha ev ρ hρ; simp only [cost, cb]; omega
  | exp a iha => intro ev ρ hρ; have := iha ev ρ hρ; simp only [cost, cb]; omega
  | log a iha => intro ev ρ hρ; have := iha ev ρ hρ; simp only [cost, cb]; omega
  | ifle c a b ihc iha ihb =>
    intro ev ρ hρ
    have := ihc ev ρ hρ; have := iha ev ρ hρ; have := ihb ev ρ hρ
    simp only [cost, cb]; split_ifs <;> omega
  | ifn i j a b iha ihb =>
    intro ev ρ hρ
    have := NE.cost_le hβ hρ i; have := NE.cost_le hβ hρ j
    have := iha ev ρ hρ; have := ihb ev ρ hρ
    simp only [cost, cb]; split_ifs <;> omega
  | sum m b ihb =>
    intro ev ρ hρ
    have h1 := NE.cost_le hβ hρ m
    have h2 := NE.den_le hβ hρ m
    have h3 : ∑ v ∈ Finset.range (m.den σ ev), (b.cost σ (cons v ev) + 4) ≤
        m.vb β ρ * (b.cb β (cons (m.vb β ρ) ρ) + 4) := by
      calc ∑ v ∈ Finset.range (m.den σ ev), (b.cost σ (cons v ev) + 4)
          ≤ ∑ v ∈ Finset.range (m.den σ ev), (b.cb β (cons (m.vb β ρ) ρ) + 4) := by
            apply Finset.sum_le_sum
            intro v hv
            have hv' := Finset.mem_range.1 hv
            have : b.cost σ (cons v ev) ≤ b.cb β (cons (m.vb β ρ) ρ) := ihb _ _ (by
              intro i
              cases i with
              | zero => simp only [cons]; omega
              | succ i => simp only [cons]; exact hρ i)
            omega
        _ = m.den σ ev * (b.cb β (cons (m.vb β ρ) ρ) + 4) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    simp only [cost, cb]; omega

end RE

namespace HS

/-- A bound on the work of a statement (`β`: pointer bounds, `cO`: channel cost bound). -/
def cb (β : ℕ → ℕ) (cO : ℕ) : HS → ℕ
  | .skip => 1
  | .rset _ e => e.cb β ev0
  | .pset _ e => e.cb β ev0
  | .aset j i e => i.cb β ev0 + e.cb β ev0 + (i.vb β ev0 * (RR + 4) + j + 4) + 1
  | .cset i e => i.cb β ev0 + e.cb β ev0 + 1
  | .negp _ q => 4 + (4 * β q + 3)
  | .ceil p e => e.cb β ev0 + (4 + 4 * β p + 1)
  | .gauss _ => 1
  | .orc _ _ => 1 + cO
  | .seq a b => a.cb β cO + b.cb β cO
  | .ifle c a b => c.cb β ev0 + (a.cb β cO + b.cb β cO + 2)
  | .ifn i j a b => i.cb β ev0 + j.cb β ev0 + (a.cb β cO + b.cb β cO + 2)
  | .loop _ n a => n.cb β ev0 + 1 + n.vb β ev0 * (a.cb β cO + 3) + 2

/-- What the bound needs along the execution. -/
def Safe (E : Env) (β : ℕ → ℕ) (cO : ℕ) : HS → State → Prop
  | .ceil p e, σ => PBnd β σ ∧ ⌈e.den σ ev0⌉₊ ≤ β p
  | .orc j _, _ => (E.chan j).cost + (E.chan j).outDim ≤ cO
  | .seq a b, σ => Safe E β cO a σ ∧ Safe E β cO b (a.den E σ)
  | .ifle c a b, σ => PBnd β σ ∧
      (if c.den σ ev0 ≤ 0 then Safe E β cO a σ else Safe E β cO b σ)
  | .ifn i j a b, σ => PBnd β σ ∧
      (if i.den σ ev0 ≤ j.den σ ev0 then Safe E β cO a σ else Safe E β cO b σ)
  | .loop p n a, σ => PBnd β σ ∧ ∀ c < n.den σ ev0, Safe E β cO a (loopIt (a.den E) p c σ)
  | _, σ => PBnd β σ

theorem cost_le_cb (E : Env) (β : ℕ → ℕ) (cO : ℕ) :
    ∀ (s : HS) (σ : State), s.Safe E β cO σ → s.cost E σ ≤ s.cb β cO := by
  intro s
  induction s with
  | skip => intro σ _; simp [cost, cb]
  | rset x e =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    exact RE.cost_le h e ev0 ev0 (fun _ => le_rfl)
  | pset p e =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    exact NE.cost_le (ρ := ev0) h (fun _ => le_rfl) e
  | aset j i e =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    have h1 := NE.cost_le (ρ := ev0) (ev := ev0) h (fun _ => le_rfl) i
    have h2 := RE.cost_le h e ev0 ev0 (fun _ => le_rfl)
    have h3 := Nat.mul_le_mul_right (RR + 4) (NE.den_le (ρ := ev0) (ev := ev0) h (fun _ => le_rfl) i)
    omega
  | cset i e =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    have h1 := NE.cost_le (ρ := ev0) (ev := ev0) h (fun _ => le_rfl) i
    have h2 := RE.cost_le h e ev0 ev0 (fun _ => le_rfl)
    omega
  | negp p q =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    have := h q
    split_ifs <;> omega
  | ceil p e =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    have := RE.cost_le h.1 e ev0 ev0 (fun _ => le_rfl)
    have := h.2
    omega
  | gauss x => intro σ _; simp [cost, cb]
  | orc j p => intro σ h; simp only [Safe] at h; simp only [cost, cb]; omega
  | seq a b iha ihb =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    have := iha σ h.1; have := ihb _ h.2; omega
  | ifle c a b iha ihb =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    have := RE.cost_le h.1 c ev0 ev0 (fun _ => le_rfl)
    obtain ⟨_, h2⟩ := h
    split_ifs at h2 ⊢
    · have := iha σ h2; omega
    · have := ihb σ h2; omega
  | ifn i j a b iha ihb =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    have := NE.cost_le (ρ := ev0) (ev := ev0) h.1 (fun _ => le_rfl) i
    have := NE.cost_le (ρ := ev0) (ev := ev0) h.1 (fun _ => le_rfl) j
    obtain ⟨_, h2⟩ := h
    split_ifs at h2 ⊢
    · have := iha σ h2; omega
    · have := ihb σ h2; omega
  | loop p n a iha =>
    intro σ h; simp only [Safe] at h; simp only [cost, cb]
    have h1 := NE.cost_le (ρ := ev0) (ev := ev0) h.1 (fun _ => le_rfl) n
    have h2 := NE.den_le (ρ := ev0) (ev := ev0) h.1 (fun _ => le_rfl) n
    have h3 : ∑ j ∈ Finset.range (n.den σ ev0), (a.cost E (loopIt (a.den E) p j σ) + 3) ≤
        n.vb β ev0 * (a.cb β cO + 3) := by
      calc ∑ j ∈ Finset.range (n.den σ ev0), (a.cost E (loopIt (a.den E) p j σ) + 3)
          ≤ ∑ j ∈ Finset.range (n.den σ ev0), (a.cb β cO + 3) := by
            apply Finset.sum_le_sum
            intro j hj
            have := iha _ (h.2 j (Finset.mem_range.1 hj))
            omega
        _ = n.den σ ev0 * (a.cb β cO + 3) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    omega

/-- A syntactic sufficient condition for `Safe` (with channel `0` only). -/
def SynOK (β : ℕ → ℕ) : HS → Prop
  | .pset p e => e.vb β ev0 ≤ β p
  | .ceil _ _ => False
  | .orc j _ => j = 0
  | .seq a b => a.SynOK β ∧ b.SynOK β
  | .ifle _ a b => a.SynOK β ∧ b.SynOK β
  | .ifn _ _ a b => a.SynOK β ∧ b.SynOK β
  | .loop p n a => n.vb β ev0 ≤ β p + 1 ∧ a.PW p ∧ a.SynOK β
  | _ => True

theorem synOK_safe (E : Env) (β : ℕ → ℕ) (cO : ℕ)
    (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO) :
    ∀ (s : HS), s.SynOK β → ∀ σ, PBnd β σ → s.Safe E β cO σ ∧ PBnd β (s.den E σ) := by
  intro s
  induction s with
  | skip => intro _ σ h; exact ⟨h, h⟩
  | rset x e => intro _ σ h; exact ⟨h, h⟩
  | pset p e =>
    intro hs σ h
    refine ⟨h, fun q => ?_⟩
    simp only [SynOK] at hs
    simp only [den]
    rcases eq_or_ne q p with rfl | hq
    · simp only [Function.update_self, Int.toNat_natCast]
      exact le_trans (NE.den_le (ρ := ev0) h (fun _ => le_rfl) e) hs
    · simp only [Function.update_of_ne hq]; exact h q
  | aset j i e => intro _ σ h; exact ⟨h, h⟩
  | cset i e => intro _ σ h; exact ⟨h, h⟩
  | negp p q =>
    intro _ σ h
    refine ⟨h, fun q' => ?_⟩
    simp only [den]
    rcases eq_or_ne q' p with rfl | hq
    · simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne hq]; exact h q'
  | ceil p e => intro hs; exact hs.elim
  | gauss x => intro _ σ h; exact ⟨h, h⟩
  | orc j p =>
    intro hs σ h
    simp only [SynOK] at hs; subst hs
    exact ⟨hE, h⟩
  | seq a b iha ihb =>
    intro hs σ h
    obtain ⟨h1, h2⟩ := iha hs.1 σ h
    obtain ⟨h3, h4⟩ := ihb hs.2 _ h2
    exact ⟨⟨h1, h3⟩, h4⟩
  | ifle c a b iha ihb =>
    intro hs σ h
    simp only [Safe, den]
    split_ifs
    · exact ⟨⟨h, (iha hs.1 σ h).1⟩, (iha hs.1 σ h).2⟩
    · exact ⟨⟨h, (ihb hs.2 σ h).1⟩, (ihb hs.2 σ h).2⟩
  | ifn i j a b iha ihb =>
    intro hs σ h
    simp only [Safe, den]
    split_ifs
    · exact ⟨⟨h, (iha hs.1 σ h).1⟩, (iha hs.1 σ h).2⟩
    · exact ⟨⟨h, (ihb hs.2 σ h).1⟩, (ihb hs.2 σ h).2⟩
  | loop p n a iha =>
    intro hs σ h
    obtain ⟨hn, hpw, ha⟩ := hs
    have hN : n.den σ ev0 ≤ β p + 1 := le_trans (NE.den_le (ρ := ev0) h (fun _ => le_rfl) n) hn
    have key : ∀ c ≤ n.den σ ev0, (∀ q, q ≠ p → ((loopIt (a.den E) p c σ).ptrs q).toNat ≤ β q) ∧
        (loopIt (a.den E) p c σ).ptrs p = c := by
      intro c
      induction c with
      | zero =>
        intro _
        refine ⟨fun q hq => ?_, ?_⟩
        · simp only [loopIt, Function.iterate_zero, id, Function.update_of_ne hq]; exact h q
        · simp [loopIt]
      | succ c ihc =>
        intro hc
        obtain ⟨h1, h2⟩ := ihc (by omega)
        have hb : PBnd β (loopIt (a.den E) p c σ) := fun q => by
          rcases eq_or_ne q p with rfl | hq
          · rw [h2]; simp; omega
          · exact h1 q hq
        obtain ⟨_, h4⟩ := iha ha _ hb
        rw [loopIt_succ]
        have hpw' := pw_den E a p hpw (loopIt (a.den E) p c σ)
        refine ⟨fun q hq => ?_, ?_⟩
        · simp only [loopStep, Function.update_of_ne hq]; exact h4 q
        · simp only [loopStep, Function.update_self, hpw', h2]; push_cast; ring
    have hsafe : ∀ c < n.den σ ev0, PBnd β (loopIt (a.den E) p c σ) := by
      intro c hc q
      obtain ⟨h1, h2⟩ := key c hc.le
      rcases eq_or_ne q p with rfl | hq
      · rw [h2]; simp; omega
      · exact h1 q hq
    refine ⟨⟨h, fun c hc => (iha ha _ (hsafe c hc)).1⟩, fun q => ?_⟩
    simp only [den, loopEnd]
    rcases eq_or_ne q p with rfl | hq
    · simp
    · simp only [Function.update_of_ne hq]; exact (key _ le_rfl).1 q hq

/-- Composition helper: a syntactically safe first statement. -/
theorem safe_seq_syn {E : Env} {β : ℕ → ℕ} {cO : ℕ} (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    {a b : HS} {σ : State} (ha : a.SynOK β) (hσ : PBnd β σ)
    (hb : PBnd β (a.den E σ) → b.Safe E β cO (a.den E σ)) : (HS.seq a b).Safe E β cO σ :=
  ⟨(synOK_safe E β cO hE a ha σ hσ).1, hb (synOK_safe E β cO hE a ha σ hσ).2⟩

end HS

/-! ### Polynomial bounds -/

theorem pow_le_pow_of_le {X a b : ℕ} (hX : 1 ≤ X) (h : a ≤ b) : X ^ a ≤ X ^ b :=
  Nat.pow_le_pow_right hX h

theorem one_le_pow' {X a : ℕ} (hX : 1 ≤ X) : 1 ≤ X ^ a := Nat.one_le_pow _ _ hX

theorem pow_succ_ge {X M c : ℕ} (hX : c ≤ X) : c * X ^ M ≤ X ^ (M + 1) := by
  rw [pow_succ, mul_comm c]; exact Nat.mul_le_mul_left _ hX

namespace NE

/-- Degree of the value bound. -/
def vdeg : NE → ℕ
  | lit _ => 1
  | var _ => 1
  | bv _ => 1
  | add a b => max a.vdeg b.vdeg + 1
  | mul a b => a.vdeg + b.vdeg

/-- Degree of the work bound (bound variables `≤ X ^ r`). -/
def cdeg (r : ℕ) : NE → ℕ
  | lit _ => 0
  | var _ => 1
  | bv _ => 0
  | add a b => max (a.cdeg r) (max (b.cdeg r) (r * b.vdeg)) + 1
  | mul a b => max (a.cdeg r) (max (b.cdeg r) (r * (a.vdeg + b.vdeg))) + 1

/-- The largest literal. -/
def maxLit : NE → ℕ
  | lit c => c
  | var _ => 0
  | bv _ => 0
  | add a b => max a.maxLit b.maxLit
  | mul a b => max a.maxLit b.maxLit

theorem vb_le_pow {β ρ : ℕ → ℕ} {X r : ℕ} (hX : 2 ≤ X) (hr : 1 ≤ r) (hβ : ∀ p, β p ≤ X)
    (hρ : ∀ i, ρ i ≤ X ^ r) : ∀ e : NE, e.maxLit ≤ X → e.vb β ρ ≤ X ^ (r * e.vdeg)
  | lit c, h => by
    simp only [vb, vdeg, maxLit, mul_one] at *
    exact le_trans h (le_trans (le_of_eq (pow_one X).symm) (pow_le_pow_of_le (by omega) hr))
  | var p, _ => by
    simp only [vb, vdeg, mul_one]
    exact le_trans (hβ p) (le_trans (le_of_eq (pow_one X).symm) (pow_le_pow_of_le (by omega) hr))
  | bv i, _ => by simp only [vb, vdeg, mul_one]; exact hρ i
  | add a b, h => by
    simp only [maxLit, max_le_iff] at h
    have ha := vb_le_pow hX hr hβ hρ a h.1
    have hb := vb_le_pow hX hr hβ hρ b h.2
    have e1 : X ^ (r * a.vdeg) ≤ X ^ (r * max a.vdeg b.vdeg) :=
      pow_le_pow_of_le (by omega) (Nat.mul_le_mul_left _ (le_max_left _ _))
    have e2 : X ^ (r * b.vdeg) ≤ X ^ (r * max a.vdeg b.vdeg) :=
      pow_le_pow_of_le (by omega) (Nat.mul_le_mul_left _ (le_max_right _ _))
    have e3 := pow_succ_ge (M := r * max a.vdeg b.vdeg) hX
    have e4 : X ^ (r * max a.vdeg b.vdeg + 1) ≤ X ^ (r * (max a.vdeg b.vdeg + 1)) :=
      pow_le_pow_of_le (by omega) (by rw [Nat.mul_add, mul_one]; omega)
    simp only [vb, vdeg]
    omega
  | mul a b, h => by
    simp only [maxLit, max_le_iff] at h
    have ha := vb_le_pow hX hr hβ hρ a h.1
    have hb := vb_le_pow hX hr hβ hρ b h.2
    simp only [vb, vdeg]
    calc a.vb β ρ * b.vb β ρ ≤ X ^ (r * a.vdeg) * X ^ (r * b.vdeg) := Nat.mul_le_mul ha hb
      _ = X ^ (r * (a.vdeg + b.vdeg)) := by rw [← pow_add, Nat.mul_add]

theorem cb_le_pow {β ρ : ℕ → ℕ} {X r : ℕ} (hX : 16 ≤ X) (hr : 1 ≤ r) (hβ : ∀ p, β p ≤ X)
    (hρ : ∀ i, ρ i ≤ X ^ r) : ∀ e : NE, e.maxLit ≤ X → e.cb β ρ ≤ X ^ (e.cdeg r)
  | lit c, _ => by simp [cb, cdeg]
  | var p, _ => by simp only [cb, cdeg, pow_one]; omega
  | bv i, _ => by simp [cb, cdeg]
  | add a b, h => by
    simp only [maxLit, max_le_iff] at h
    have ha := cb_le_pow hX hr hβ hρ a h.1
    have hb := cb_le_pow hX hr hβ hρ b h.2
    have hv := vb_le_pow (by omega) hr hβ hρ b h.2
    simp only [cb, cdeg]
    set M := max (a.cdeg r) (max (b.cdeg r) (r * b.vdeg))
    have e1 : X ^ (a.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (b.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e3 : X ^ (r * b.vdeg) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | mul a b, h => by
    simp only [maxLit, max_le_iff] at h
    have ha := cb_le_pow hX hr hβ hρ a h.1
    have hb := cb_le_pow hX hr hβ hρ b h.2
    have hva := vb_le_pow (by omega) hr hβ hρ a h.1
    have hvb := vb_le_pow (by omega) hr hβ hρ b h.2
    simp only [cb, cdeg]
    set M := max (a.cdeg r) (max (b.cdeg r) (r * (a.vdeg + b.vdeg)))
    have e1 : X ^ (a.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (b.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e3 : X ^ (r * (a.vdeg + b.vdeg)) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    have e6 : 1 ≤ X ^ (r * b.vdeg) := one_le_pow' (by omega)
    have e7 : a.vb β ρ * (4 * b.vb β ρ + 5) ≤ 9 * X ^ (r * (a.vdeg + b.vdeg)) := by
      calc a.vb β ρ * (4 * b.vb β ρ + 5) ≤ X ^ (r * a.vdeg) * (9 * X ^ (r * b.vdeg)) :=
            Nat.mul_le_mul hva (by omega)
        _ = 9 * X ^ (r * (a.vdeg + b.vdeg)) := by rw [Nat.mul_add, pow_add]; ring
    omega

end NE

namespace RE

/-- Degree of the work bound (bound variables `≤ X ^ r`). -/
def rdeg : RE → ℕ → ℕ
  | lit _, _ => 0
  | var _, _ => 1
  | arr _ i, r => max (i.cdeg r) (max (r * i.vdeg) 1) + 1
  | cel i, r => i.cdeg r + 1
  | pt i, r => max (i.cdeg r) (r * i.vdeg) + 1
  | nat i, r => max (i.cdeg r) (r * i.vdeg) + 1
  | add a b, r => max (a.rdeg r) (b.rdeg r) + 1
  | sub a b, r => max (a.rdeg r) (b.rdeg r) + 1
  | mul a b, r => max (a.rdeg r) (b.rdeg r) + 1
  | div a b, r => max (a.rdeg r) (b.rdeg r) + 1
  | sqrt a, r => a.rdeg r + 1
  | exp a, r => a.rdeg r + 1
  | log a, r => a.rdeg r + 1
  | ifle c a b, r => max (c.rdeg r) (max (a.rdeg r) (b.rdeg r)) + 1
  | ifn i j a b, r => max (i.cdeg r) (max (j.cdeg r) (max (a.rdeg r) (b.rdeg r))) + 1
  | sum m b, r => max (m.cdeg r) (r * m.vdeg + b.rdeg (r * max 1 m.vdeg)) + 1

/-- The largest literal (natural literals and region indices). -/
def maxLit : RE → ℕ
  | lit _ => 0
  | var _ => 0
  | arr j i => max j i.maxLit
  | cel i => i.maxLit
  | pt i => i.maxLit
  | nat i => i.maxLit
  | add a b => max a.maxLit b.maxLit
  | sub a b => max a.maxLit b.maxLit
  | mul a b => max a.maxLit b.maxLit
  | div a b => max a.maxLit b.maxLit
  | sqrt a => a.maxLit
  | exp a => a.maxLit
  | log a => a.maxLit
  | ifle c a b => max c.maxLit (max a.maxLit b.maxLit)
  | ifn i j a b => max i.maxLit (max j.maxLit (max a.maxLit b.maxLit))
  | sum m b => max m.maxLit b.maxLit

theorem cb_le_pow {β : ℕ → ℕ} {X : ℕ} (hX : 64 ≤ X) (hβ : ∀ p, β p ≤ X) :
    ∀ (e : RE) (r : ℕ) (ρ : ℕ → ℕ), 1 ≤ r → (∀ i, ρ i ≤ X ^ r) → e.maxLit ≤ X →
      e.cb β ρ ≤ X ^ (e.rdeg r) := by
  intro e
  induction e with
  | lit _ => intro r ρ _ _ _; simp [cb, rdeg]
  | var _ => intro r ρ _ _ _; simp only [cb, rdeg, pow_one]; omega
  | arr j i =>
    intro r ρ hr hρ h
    simp only [maxLit, max_le_iff] at h
    have h1 := NE.cb_le_pow (by omega) hr hβ hρ i h.2
    have h2 := NE.vb_le_pow (by omega) hr hβ hρ i h.2
    simp only [cb, rdeg, pow_one]
    set M := max (i.cdeg r) (max (r * i.vdeg) 1)
    have e1 : X ^ (i.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (r * i.vdeg) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e3 : X ≤ X ^ M := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    have e6 : i.vb β ρ * (RR + 4) ≤ 36 * X ^ M := by
      have : i.vb β ρ * (RR + 4) = 36 * i.vb β ρ := by simp only [RR]; ring
      omega
    omega
  | cel i =>
    intro r ρ hr hρ h
    simp only [maxLit] at h
    have h1 := NE.cb_le_pow (by omega) hr hβ hρ i h
    have e4 := pow_succ_ge (M := i.cdeg r) hX
    have e5 : 1 ≤ X ^ (i.cdeg r) := one_le_pow' (by omega)
    simp only [cb, rdeg]; omega
  | pt i =>
    intro r ρ hr hρ h
    simp only [maxLit] at h
    have h1 := NE.cb_le_pow (by omega) hr hβ hρ i h
    have h2 := NE.vb_le_pow (by omega) hr hβ hρ i h
    simp only [cb, rdeg]
    set M := max (i.cdeg r) (r * i.vdeg)
    have e1 : X ^ (i.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (r * i.vdeg) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | nat i =>
    intro r ρ hr hρ h
    simp only [maxLit] at h
    have h1 := NE.cb_le_pow (by omega) hr hβ hρ i h
    have h2 := NE.vb_le_pow (by omega) hr hβ hρ i h
    simp only [cb, rdeg]
    set M := max (i.cdeg r) (r * i.vdeg)
    have e1 : X ^ (i.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (r * i.vdeg) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | add a b iha ihb =>
    intro r ρ hr hρ h
    simp only [maxLit, max_le_iff] at h
    have h1 := iha r ρ hr hρ h.1; have h2 := ihb r ρ hr hρ h.2
    simp only [cb, rdeg]
    set M := max (a.rdeg r) (b.rdeg r)
    have e1 : X ^ (a.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (b.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | sub a b iha ihb =>
    intro r ρ hr hρ h
    simp only [maxLit, max_le_iff] at h
    have h1 := iha r ρ hr hρ h.1; have h2 := ihb r ρ hr hρ h.2
    simp only [cb, rdeg]
    set M := max (a.rdeg r) (b.rdeg r)
    have e1 : X ^ (a.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (b.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | mul a b iha ihb =>
    intro r ρ hr hρ h
    simp only [maxLit, max_le_iff] at h
    have h1 := iha r ρ hr hρ h.1; have h2 := ihb r ρ hr hρ h.2
    simp only [cb, rdeg]
    set M := max (a.rdeg r) (b.rdeg r)
    have e1 : X ^ (a.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (b.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | div a b iha ihb =>
    intro r ρ hr hρ h
    simp only [maxLit, max_le_iff] at h
    have h1 := iha r ρ hr hρ h.1; have h2 := ihb r ρ hr hρ h.2
    simp only [cb, rdeg]
    set M := max (a.rdeg r) (b.rdeg r)
    have e1 : X ^ (a.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (b.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | sqrt a iha =>
    intro r ρ hr hρ h
    simp only [maxLit] at h
    have h1 := iha r ρ hr hρ h
    have e4 := pow_succ_ge (M := a.rdeg r) hX
    have e5 : 1 ≤ X ^ (a.rdeg r) := one_le_pow' (by omega)
    simp only [cb, rdeg]; omega
  | exp a iha =>
    intro r ρ hr hρ h
    simp only [maxLit] at h
    have h1 := iha r ρ hr hρ h
    have e4 := pow_succ_ge (M := a.rdeg r) hX
    have e5 : 1 ≤ X ^ (a.rdeg r) := one_le_pow' (by omega)
    simp only [cb, rdeg]; omega
  | log a iha =>
    intro r ρ hr hρ h
    simp only [maxLit] at h
    have h1 := iha r ρ hr hρ h
    have e4 := pow_succ_ge (M := a.rdeg r) hX
    have e5 : 1 ≤ X ^ (a.rdeg r) := one_le_pow' (by omega)
    simp only [cb, rdeg]; omega
  | ifle c a b ihc iha ihb =>
    intro r ρ hr hρ h
    simp only [maxLit, max_le_iff] at h
    have h0 := ihc r ρ hr hρ h.1; have h1 := iha r ρ hr hρ h.2.1; have h2 := ihb r ρ hr hρ h.2.2
    simp only [cb, rdeg]
    set M := max (c.rdeg r) (max (a.rdeg r) (b.rdeg r))
    have e0 : X ^ (c.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e1 : X ^ (a.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (b.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | ifn i j a b iha ihb =>
    intro r ρ hr hρ h
    simp only [maxLit, max_le_iff] at h
    have h0 := NE.cb_le_pow (by omega) hr hβ hρ i h.1
    have h0' := NE.cb_le_pow (by omega) hr hβ hρ j h.2.1
    have h1 := iha r ρ hr hρ h.2.2.1; have h2 := ihb r ρ hr hρ h.2.2.2
    simp only [cb, rdeg]
    set M := max (i.cdeg r) (max (j.cdeg r) (max (a.rdeg r) (b.rdeg r)))
    have e0 : X ^ (i.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e0' : X ^ (j.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e1 : X ^ (a.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e2 : X ^ (b.rdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega
  | sum m b ihb =>
    intro r ρ hr hρ h
    simp only [maxLit, max_le_iff] at h
    have h0 := NE.cb_le_pow (by omega) hr hβ hρ m h.1
    have hv := NE.vb_le_pow (by omega) hr hβ hρ m h.1
    set r' := r * max 1 m.vdeg
    have hr' : 1 ≤ r' := by
      show 1 ≤ r * max 1 m.vdeg
      calc 1 = 1 * 1 := rfl
        _ ≤ r * max 1 m.vdeg := Nat.mul_le_mul hr (le_max_left _ _)
    have hρ' : ∀ i, cons (m.vb β ρ) ρ i ≤ X ^ r' := by
      intro i
      cases i with
      | zero =>
        simp only [cons]
        exact le_trans hv (pow_le_pow_of_le (by omega) (Nat.mul_le_mul_left _ (le_max_right _ _)))
      | succ i =>
        simp only [cons]
        exact le_trans (hρ i) (pow_le_pow_of_le (by omega)
          (by have : r * 1 ≤ r * max 1 m.vdeg := Nat.mul_le_mul_left _ (le_max_left _ _); omega))
    have h1 := ihb r' (cons (m.vb β ρ) ρ) hr' hρ' h.2
    simp only [cb, rdeg]
    set M := max (m.cdeg r) (r * m.vdeg + b.rdeg r')
    have e0 : X ^ (m.cdeg r) ≤ X ^ M := pow_le_pow_of_le (by omega) (by omega)
    have e1 : X ^ (r * m.vdeg) * X ^ (b.rdeg r') ≤ X ^ M := by
      rw [← pow_add]; exact pow_le_pow_of_le (by omega) (by omega)
    have e2 : 1 ≤ X ^ (b.rdeg r') := one_le_pow' (by omega)
    have e3 : m.vb β ρ * (b.cb β (cons (m.vb β ρ) ρ) + 4) ≤ 5 * X ^ M := by
      calc m.vb β ρ * (b.cb β (cons (m.vb β ρ) ρ) + 4)
          ≤ X ^ (r * m.vdeg) * (5 * X ^ (b.rdeg r')) := Nat.mul_le_mul hv (by omega)
        _ = 5 * (X ^ (r * m.vdeg) * X ^ (b.rdeg r')) := by ring
        _ ≤ 5 * X ^ M := Nat.mul_le_mul_left _ e1
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' (by omega)
    omega

end RE

namespace HS

/-- Degree of the work bound. -/
def hdeg : HS → ℕ
  | .skip => 0
  | .rset _ e => e.rdeg 1
  | .pset _ e => e.cdeg 1
  | .aset _ i e => max (i.cdeg 1) (max (e.rdeg 1) (max i.vdeg 1)) + 1
  | .cset i e => max (i.cdeg 1) (e.rdeg 1) + 1
  | .negp _ _ => 2
  | .ceil _ e => max (e.rdeg 1) 1 + 1
  | .gauss _ => 0
  | .orc _ _ => 2
  | .seq a b => max a.hdeg b.hdeg + 1
  | .ifle c a b => max (c.rdeg 1) (max a.hdeg b.hdeg) + 1
  | .ifn i j a b => max (i.cdeg 1) (max (j.cdeg 1) (max a.hdeg b.hdeg)) + 1
  | .loop _ n a => max (n.cdeg 1) (n.vdeg + a.hdeg) + 1

/-- The largest literal (natural literals and region indices). -/
def maxLit : HS → ℕ
  | .skip => 0
  | .rset _ e => e.maxLit
  | .pset _ e => e.maxLit
  | .aset j i e => max j (max i.maxLit e.maxLit)
  | .cset i e => max i.maxLit e.maxLit
  | .negp _ _ => 0
  | .ceil _ e => e.maxLit
  | .gauss _ => 0
  | .orc _ _ => 0
  | .seq a b => max a.maxLit b.maxLit
  | .ifle c a b => max c.maxLit (max a.maxLit b.maxLit)
  | .ifn i j a b => max i.maxLit (max j.maxLit (max a.maxLit b.maxLit))
  | .loop _ n a => max n.maxLit a.maxLit

theorem cb_le_pow {β : ℕ → ℕ} {X cO : ℕ} (hX : 64 ≤ X) (hβ : ∀ p, β p ≤ X) (hcO : cO ≤ X) :
    ∀ s : HS, s.maxLit ≤ X → s.cb β cO ≤ X ^ s.hdeg := by
  have hρ : ∀ i, ev0 i ≤ X ^ 1 := fun _ => by simp [ev0]
  have hX1 : 1 ≤ X := by omega
  intro s
  induction s with
  | skip => intro _; simp [cb, hdeg]
  | rset x e => intro h; exact RE.cb_le_pow hX hβ e 1 ev0 le_rfl hρ h
  | pset p e => intro h; exact NE.cb_le_pow (by omega) le_rfl hβ hρ e h
  | aset j i e =>
    intro h
    simp only [maxLit, max_le_iff] at h
    have h1 := NE.cb_le_pow (by omega) le_rfl hβ hρ i h.2.1
    have h2 := NE.vb_le_pow (by omega) le_rfl hβ hρ i h.2.1
    have h3 := RE.cb_le_pow hX hβ e 1 ev0 le_rfl hρ h.2.2
    simp only [cb, hdeg, pow_one]
    set M := max (i.cdeg 1) (max (e.rdeg 1) (max i.vdeg 1))
    have e1 : X ^ (i.cdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e2 : X ^ (1 * i.vdeg) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e3 : X ^ (e.rdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e6 : X ≤ X ^ M := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' hX1
    have e7 : i.vb β ev0 * (RR + 4) ≤ 36 * X ^ M := by
      have : i.vb β ev0 * (RR + 4) = 36 * i.vb β ev0 := by simp only [RR]; ring
      omega
    omega
  | cset i e =>
    intro h
    simp only [maxLit, max_le_iff] at h
    have h1 := NE.cb_le_pow (by omega) le_rfl hβ hρ i h.1
    have h3 := RE.cb_le_pow hX hβ e 1 ev0 le_rfl hρ h.2
    simp only [cb, hdeg]
    set M := max (i.cdeg 1) (e.rdeg 1)
    have e1 : X ^ (i.cdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e3 : X ^ (e.rdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' hX1
    omega
  | negp p q =>
    intro _
    have := hβ q
    have e4 : 64 * X ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hX
    simp only [cb, hdeg]; omega
  | ceil p e =>
    intro h
    simp only [maxLit] at h
    have h3 := RE.cb_le_pow hX hβ e 1 ev0 le_rfl hρ h
    have := hβ p
    simp only [cb, hdeg, pow_one]
    set M := max (e.rdeg 1) 1
    have e3 : X ^ (e.rdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e6 : X ≤ X ^ M := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e4 := pow_succ_ge (M := M) hX
    omega
  | gauss x => intro _; simp [cb, hdeg]
  | orc j p =>
    intro _
    have e4 : 64 * X ≤ X ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hX
    simp only [cb, hdeg]; omega
  | seq a b iha ihb =>
    intro h
    simp only [maxLit, max_le_iff] at h
    have h1 := iha h.1; have h2 := ihb h.2
    simp only [cb, hdeg]
    set M := max a.hdeg b.hdeg
    have e1 : X ^ a.hdeg ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e2 : X ^ b.hdeg ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e4 := pow_succ_ge (M := M) hX
    omega
  | ifle c a b iha ihb =>
    intro h
    simp only [maxLit, max_le_iff] at h
    have h0 := RE.cb_le_pow hX hβ c 1 ev0 le_rfl hρ h.1
    have h1 := iha h.2.1; have h2 := ihb h.2.2
    simp only [cb, hdeg]
    set M := max (c.rdeg 1) (max a.hdeg b.hdeg)
    have e0 : X ^ (c.rdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e1 : X ^ a.hdeg ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e2 : X ^ b.hdeg ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' hX1
    omega
  | ifn i j a b iha ihb =>
    intro h
    simp only [maxLit, max_le_iff] at h
    have h0 := NE.cb_le_pow (by omega) le_rfl hβ hρ i h.1
    have h0' := NE.cb_le_pow (by omega) le_rfl hβ hρ j h.2.1
    have h1 := iha h.2.2.1; have h2 := ihb h.2.2.2
    simp only [cb, hdeg]
    set M := max (i.cdeg 1) (max (j.cdeg 1) (max a.hdeg b.hdeg))
    have e0 : X ^ (i.cdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e0' : X ^ (j.cdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e1 : X ^ a.hdeg ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e2 : X ^ b.hdeg ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' hX1
    omega
  | loop p n a iha =>
    intro h
    simp only [maxLit, max_le_iff] at h
    have h0 := NE.cb_le_pow (by omega) le_rfl hβ hρ n h.1
    have hv := NE.vb_le_pow (by omega) le_rfl hβ hρ n h.1
    have h1 := iha h.2
    simp only [cb, hdeg]
    set M := max (n.cdeg 1) (n.vdeg + a.hdeg)
    have e0 : X ^ (n.cdeg 1) ≤ X ^ M := pow_le_pow_of_le hX1 (by omega)
    have e1 : X ^ (1 * n.vdeg) * X ^ a.hdeg ≤ X ^ M := by
      rw [← pow_add]; exact pow_le_pow_of_le hX1 (by omega)
    have e2 : 1 ≤ X ^ a.hdeg := one_le_pow' hX1
    have e3 : n.vb β ev0 * (a.cb β cO + 3) ≤ 4 * X ^ M := by
      calc n.vb β ev0 * (a.cb β cO + 3) ≤ X ^ (1 * n.vdeg) * (4 * X ^ a.hdeg) :=
            Nat.mul_le_mul hv (by omega)
        _ = 4 * (X ^ (1 * n.vdeg) * X ^ a.hdeg) := by ring
        _ ≤ 4 * X ^ M := Nat.mul_le_mul_left _ e1
    have e4 := pow_succ_ge (M := M) hX
    have e5 : 1 ≤ X ^ M := one_le_pow' hX1
    omega

end HS

end P41
end GaussMixGated.ExactReal

end

/-! ## Part `P41_CostP` -/

section

/-!
# Running-time bounds for the programs: the execution conditions

`bnd B b0 k D` bounds every pointer register along the runs of `Pc` and of the evaluator body.
`SP s σ` = `Safe` of `s` from `σ` together with the pointer bounds after `s`.
-/

open MeasureTheory

namespace GaussMixGated.ExactReal
namespace P41

open Stmt

/-! ### The pointer bounds -/

/-- Register `0` gets `b0`, the parameter registers their values, row-count registers `k`,
`pc1` gets `B²`, all others `B`. -/
def bnd (B b0 k D : ℕ) : ℕ → ℕ := fun p =>
  if p = 0 then b0 else if p = 1 then k else if p = 2 then D else if p = 3 then k * b0
  else if p = 4 then D * (1 + k * (k * b0)) else if p = 5 then D * (1 + k * (k * b0)) + 5
  else if p = 8 then 3 * D else if p = 10 then k else if p = 11 then k * b0
  else if p = 28 then k else if p = 18 then k else if p = 17 then k else if p = 21 then k
  else if p = 20 then k else if p = 13 then B * B else B

section bndLemmas
variable (B b0 k D : ℕ)
@[simp] theorem bnd_0 : bnd B b0 k D 0 = b0 := by simp [bnd]
@[simp] theorem bnd_1 : bnd B b0 k D 1 = k := by simp [bnd]
@[simp] theorem bnd_2 : bnd B b0 k D 2 = D := by simp [bnd]
@[simp] theorem bnd_3 : bnd B b0 k D 3 = k * b0 := by simp [bnd]
@[simp] theorem bnd_4 : bnd B b0 k D 4 = D * (1 + k * (k * b0)) := by simp [bnd]
@[simp] theorem bnd_5 : bnd B b0 k D 5 = D * (1 + k * (k * b0)) + 5 := by simp [bnd]
@[simp] theorem bnd_6 : bnd B b0 k D 6 = B := by simp [bnd]
@[simp] theorem bnd_7 : bnd B b0 k D 7 = B := by simp [bnd]
@[simp] theorem bnd_8 : bnd B b0 k D 8 = 3 * D := by simp [bnd]
@[simp] theorem bnd_9 : bnd B b0 k D 9 = B := by simp [bnd]
@[simp] theorem bnd_10 : bnd B b0 k D 10 = k := by simp [bnd]
@[simp] theorem bnd_11 : bnd B b0 k D 11 = k * b0 := by simp [bnd]
@[simp] theorem bnd_12 : bnd B b0 k D 12 = B := by simp [bnd]
@[simp] theorem bnd_13 : bnd B b0 k D 13 = B * B := by simp [bnd]
@[simp] theorem bnd_14 : bnd B b0 k D 14 = B := by simp [bnd]
@[simp] theorem bnd_16 : bnd B b0 k D 16 = B := by simp [bnd]
@[simp] theorem bnd_17 : bnd B b0 k D 17 = k := by simp [bnd]
@[simp] theorem bnd_18 : bnd B b0 k D 18 = k := by simp [bnd]
@[simp] theorem bnd_19 : bnd B b0 k D 19 = B := by simp [bnd]
@[simp] theorem bnd_20 : bnd B b0 k D 20 = k := by simp [bnd]
@[simp] theorem bnd_21 : bnd B b0 k D 21 = k := by simp [bnd]
@[simp] theorem bnd_22 : bnd B b0 k D 22 = B := by simp [bnd]
@[simp] theorem bnd_23 : bnd B b0 k D 23 = B := by simp [bnd]
@[simp] theorem bnd_24 : bnd B b0 k D 24 = B := by simp [bnd]
@[simp] theorem bnd_25 : bnd B b0 k D 25 = B := by simp [bnd]
@[simp] theorem bnd_26 : bnd B b0 k D 26 = B := by simp [bnd]
@[simp] theorem bnd_27 : bnd B b0 k D 27 = B := by simp [bnd]
@[simp] theorem bnd_28 : bnd B b0 k D 28 = k := by simp [bnd]
end bndLemmas

/-! ### Combinators -/

/-- `Safe` from `σ`, and the pointer bounds after the statement. -/
def SP (E : Env) (β : ℕ → ℕ) (cO : ℕ) (s : HS) (σ : State) : Prop :=
  s.Safe E β cO σ ∧ PBnd β (s.den E σ)

section comb
variable {E : Env} {β : ℕ → ℕ} {cO : ℕ}

theorem SP.seq {a b : HS} {σ : State} (ha : SP E β cO a σ) (hb : SP E β cO b (a.den E σ)) :
    SP E β cO (.seq a b) σ := ⟨⟨ha.1, hb.1⟩, hb.2⟩

theorem SP.syn (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO) {a : HS} {σ : State}
    (ha : a.SynOK β) (hσ : PBnd β σ) : SP E β cO a σ :=
  HS.synOK_safe E β cO hE a ha σ hσ

theorem SP.seq_syn (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO) {a b : HS} {σ : State}
    (ha : a.SynOK β) (hσ : PBnd β σ) (hb : PBnd β (a.den E σ) → SP E β cO b (a.den E σ)) :
    SP E β cO (.seq a b) σ :=
  SP.seq (SP.syn hE ha hσ) (hb (SP.syn hE ha hσ).2)

theorem SP.skip {σ : State} (hσ : PBnd β σ) : SP E β cO .skip σ := ⟨hσ, hσ⟩

theorem SP.ceil {p : ℕ} {e : RE} {σ : State} (hσ : PBnd β σ) (hv : ⌈e.den σ HS.ev0⌉₊ ≤ β p) :
    SP E β cO (.ceil p e) σ := by
  refine ⟨⟨hσ, hv⟩, fun q => ?_⟩
  simp only [HS.den]
  rcases eq_or_ne q p with rfl | hq
  · simp only [Function.update_self, Int.toNat_natCast]; exact hv
  · simp only [Function.update_of_ne hq]; exact hσ q

/-- Two consecutive `ceil`s, from the bound after both. -/
theorem SP.ceil2 {p p' : ℕ} {e e' : RE} {σ : State} (hpp : p ≠ p') (hσ : PBnd β σ)
    (hpost : PBnd β ((HS.ceil p' e').den E ((HS.ceil p e).den E σ))) :
    SP E β cO (.seq (.ceil p e) (.ceil p' e')) σ := by
  have h1 : ⌈e.den σ HS.ev0⌉₊ ≤ β p := by
    have := hpost p
    simp only [HS.den, Function.update_of_ne hpp, Function.update_self, Int.toNat_natCast] at this
    exact this
  have hc := SP.ceil (E := E) (cO := cO) hσ h1
  refine SP.seq hc (SP.ceil hc.2 ?_)
  have := hpost p'
  simp only [HS.den, Function.update_self, Int.toNat_natCast] at this
  exact this

/-- A `ceil` from the bound after it. -/
theorem SP.ceil_post {p : ℕ} {e : RE} {σ : State} (hσ : PBnd β σ)
    (hpost : PBnd β ((HS.ceil p e).den E σ)) : SP E β cO (.ceil p e) σ := by
  refine SP.ceil hσ ?_
  have := hpost p
  simp only [HS.den, Function.update_self, Int.toNat_natCast] at this
  exact this

theorem SP.ifn {i j : NE} {a b : HS} {σ : State} (hσ : PBnd β σ)
    (ha : i.den σ HS.ev0 ≤ j.den σ HS.ev0 → SP E β cO a σ)
    (hb : ¬ i.den σ HS.ev0 ≤ j.den σ HS.ev0 → SP E β cO b σ) : SP E β cO (.ifn i j a b) σ := by
  by_cases h : i.den σ HS.ev0 ≤ j.den σ HS.ev0
  · have := ha h
    refine ⟨⟨hσ, ?_⟩, ?_⟩
    · rw [if_pos h]; exact this.1
    · simp only [HS.den, if_pos h]; exact this.2
  · have := hb h
    refine ⟨⟨hσ, ?_⟩, ?_⟩
    · rw [if_neg h]; exact this.1
    · simp only [HS.den, if_neg h]; exact this.2

theorem SP.ifle {c : RE} {a b : HS} {σ : State} (hσ : PBnd β σ)
    (ha : c.den σ HS.ev0 ≤ 0 → SP E β cO a σ) (hb : ¬ c.den σ HS.ev0 ≤ 0 → SP E β cO b σ) :
    SP E β cO (.ifle c a b) σ := by
  by_cases h : c.den σ HS.ev0 ≤ 0
  · have := ha h
    refine ⟨⟨hσ, ?_⟩, ?_⟩
    · rw [if_pos h]; exact this.1
    · simp only [HS.den, if_pos h]; exact this.2
  · have := hb h
    refine ⟨⟨hσ, ?_⟩, ?_⟩
    · rw [if_neg h]; exact this.1
    · simp only [HS.den, if_neg h]; exact this.2

theorem SP.loop {p : ℕ} {n : NE} {a : HS} {σ : State} (I : ℕ → State → Prop)
    (hσ : PBnd β σ) (h0 : I 0 { σ with ptrs := Function.update σ.ptrs p 0 })
    (hstep : ∀ c < n.den σ HS.ev0, ∀ τ, I c τ →
      SP E β cO a τ ∧ I (c + 1) (HS.loopStep (a.den E) p τ))
    (hend : ∀ τ, I (n.den σ HS.ev0) τ → PBnd β { τ with ptrs := Function.update τ.ptrs p 0 }) :
    SP E β cO (.loop p n a) σ := by
  have hinv := loopIt_inv (a.den E) p σ I (n.den σ HS.ev0) h0 (fun c hc τ hτ => (hstep c hc τ hτ).2)
  refine ⟨⟨hσ, fun c hc => (hstep c hc _ (hinv c hc.le)).1.1⟩, ?_⟩
  exact hend _ (hinv _ le_rfl)

end comb

/-! ### `seqs` -/

theorem seqs_cons_ne (a : HS) (l : List HS) (hl : l ≠ []) : seqs (a :: l) = .seq a (seqs l) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rfl

theorem seqs_append_den (E : Env) : ∀ (l1 l2 : List HS), l1 ≠ [] → l2 ≠ [] → ∀ σ,
    (seqs (l1 ++ l2)).den E σ = (seqs l2).den E ((seqs l1).den E σ)
  | [], _, h, _, _ => absurd rfl h
  | [a], l2, _, h2, σ => by
    rw [List.singleton_append, seqs_cons_ne a l2 h2]; rfl
  | a :: b :: l, l2, _, h2, σ => by
    rw [List.cons_append, seqs_cons_ne a _ (by simp), seqs_cons_ne a (b :: l) (by simp)]
    exact seqs_append_den E (b :: l) l2 (by simp) h2 (a.den E σ)

theorem SP.seqs_append {E : Env} {β : ℕ → ℕ} {cO : ℕ} :
    ∀ (l1 l2 : List HS), l1 ≠ [] → l2 ≠ [] → ∀ σ, SP E β cO (seqs l1) σ →
      SP E β cO (seqs l2) ((seqs l1).den E σ) → SP E β cO (seqs (l1 ++ l2)) σ
  | [], _, h, _, _, _, _ => absurd rfl h
  | [a], l2, _, h2, σ, h1, h3 => by
    rw [List.singleton_append, seqs_cons_ne a l2 h2]; exact SP.seq h1 h3
  | a :: b :: l, l2, _, h2, σ, h1, h3 => by
    rw [List.cons_append, seqs_cons_ne a _ (by simp)]
    rw [seqs_cons_ne a (b :: l) (by simp)] at h1 h3
    have hrec := SP.seqs_append (b :: l) l2 (by simp) h2 (a.den E σ) ⟨h1.1.2, h1.2⟩ h3
    exact ⟨⟨h1.1.1, hrec.1⟩, hrec.2⟩

theorem SP.seq_ceil {E : Env} {β : ℕ → ℕ} {cO : ℕ} {p : ℕ} {e : RE} {b : HS} {σ : State}
    (hσ : PBnd β σ) (hv : ⌈e.den σ HS.ev0⌉₊ ≤ β p)
    (hb : PBnd β ((HS.ceil p e).den E σ) → SP E β cO b ((HS.ceil p e).den E σ)) :
    SP E β cO (.seq (.ceil p e) b) σ :=
  SP.seq (SP.ceil hσ hv) (hb (SP.ceil (E := E) (cO := cO) hσ hv).2)

@[simp] theorem rset_mem (E : Env) (x : ℕ) (e : RE) (σ : State) :
    ((HS.rset x e).den E σ).mem = σ.mem := rfl

@[simp] theorem rset_ptrs (E : Env) (x : ℕ) (e : RE) (σ : State) :
    ((HS.rset x e).den E σ).ptrs = σ.ptrs := rfl

theorem pset_ptrs (E : Env) (p : ℕ) (e : NE) (σ : State) :
    ((HS.pset p e).den E σ).ptrs = Function.update σ.ptrs p (e.den σ HS.ev0 : ℤ) := rfl

/-- The size conditions on the bound `B`. -/
structure BndOK (B b0 k D : ℕ) : Prop where
  k1 : 1 ≤ k
  hk : k ≤ B
  hb0 : b0 ≤ B
  hD : D + 1 ≤ B
  hN : k * b0 ≤ B
  hm : 3 * D * b0 ≤ B
  hF : D * (1 + k * (k * b0)) + 5 ≤ B
  h3D : 3 * D ≤ B

theorem BndOK.sq {B b0 k D : ℕ} (_ : BndOK B b0 k D) : B ≤ B * B := Nat.le_mul_self B

/-! ### The gate -/

theorem gateBody_PW (q : ℕ) (h1 : q ≠ pc1) (h2 : q ≠ pc2) (h3 : q ≠ pRN) (h4 : q ≠ pRP) :
    gateBody.PW q := by
  simp only [pc1, pc2, pRN, pRP] at h1 h2 h3 h4
  simp [gateBody, seqs, HS.PW]
  omega

theorem gateBody_CW : gateBody.CW := by simp [gateBody, seqs, HS.CW]

theorem gateBody_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (τ : State) (hτ : PBnd (bnd B b0 k D) τ)
    (hcell : ⌈τ.mem (((τ.ptrs pl).toNat * (1 + (τ.ptrs pk).toNat * (τ.ptrs pN).toNat) : ℕ) : ℤ)⌉₊ ≤ k) :
    SP E (bnd B b0 k D) cO gateBody τ := by
  have hsq := hB.sq
  have hk := hB.hk
  simp only [gateBody, seqs]
  refine SP.seq_syn hE trivial hτ (fun h1 => ?_)
  refine SP.seq_syn hE trivial h1 (fun h2 => ?_)
  refine SP.seq_syn hE trivial h2 (fun h3 => ?_)
  refine SP.seq_ceil h3 ?_ (fun h4 => ?_)
  · simp only [RE.den, NE.den, blk, rset_mem, rset_ptrs, pRN, bnd_18]
    exact hcell
  refine SP.seq_syn hE ?_ h4 (fun h5 => ?_)
  · simp [HS.SynOK, HS.PW, NE.vb]; omega
  refine SP.seq_syn hE ?_ h5 (fun h6 => ?_)
  · simp [HS.SynOK, HS.PW, NE.vb]; omega
  exact SP.syn hE (by simp [HS.SynOK, NE.vb]) h6

theorem gate_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (H : NE) (σ : State) (hσ : PBnd (bnd B b0 k D) σ) (hPB : σ.ptrs PB < 0)
    (hH : H.NoVar pRP) (hHB : H.den σ HS.ev0 ≤ B)
    (hcells : ∀ l < H.den σ HS.ev0,
      ⌈σ.mem ((l * (1 + (σ.ptrs pk).toNat * (σ.ptrs pN).toNat) : ℕ) : ℤ)⌉₊ ≤ k) :
    SP E (bnd B b0 k D) cO (gate H) σ := by
  simp only [gate, seqs]
  refine SP.seq_syn hE trivial hσ (fun h1 => ?_)
  refine SP.seq_syn hE trivial h1 (fun h2 => ?_)
  refine SP.seq_syn hE trivial h2 (fun h3 => ?_)
  refine SP.seq_syn hE (by simp [HS.SynOK, NE.vb]; exact hB.k1) h3 (fun h4 => ?_)
  set σ1 := (HS.pset pRP (.lit 1)).den E ((HS.aset RCP (.lit 0) (.lit 1)).den E
    ((HS.rset rLEV (.lit 0)).den E ((HS.rset rAL (.lit 1)).den E σ))) with hσ1
  have hp1 : σ1.ptrs = Function.update σ.ptrs pRP 1 := by simp [σ1, HS.den, NE.den]
  have hm1 : ∀ z : ℤ, 0 ≤ z → σ1.mem z = σ.mem z := by
    intro z hz
    simp only [σ1, HS.den, NE.den]
    rw [Function.update_of_ne]
    simp only [cell]; omega
  have hHσ : H.den σ1 HS.ev0 = H.den σ HS.ev0 :=
    NE.den_noVar (fun q hq => by rw [hp1, Function.update_of_ne hq]) HS.ev0 H hH
  refine SP.loop (fun c τ => PBnd (bnd B b0 k D) τ ∧ τ.ptrs pl = c ∧ τ.ptrs pk = σ.ptrs pk ∧
      τ.ptrs pN = σ.ptrs pN ∧ τ.ptrs PB = σ.ptrs PB ∧ ∀ z : ℤ, 0 ≤ z → τ.mem z = σ.mem z)
    h4 ?_ ?_ ?_
  · refine ⟨fun q => ?_, by simp, ?_, ?_, ?_, fun z hz => hm1 z hz⟩
    · rcases eq_or_ne q pl with rfl | hq
      · simp
      · simp only [Function.update_of_ne hq]; exact h4 q
    · simp [hp1]
    · simp [hp1]
    · simp [hp1, PB]
  · intro c hc τ ⟨hτ, hpl, hpk, hpN, hPBτ, hmem⟩
    rw [hHσ] at hc
    have hgb := gateBody_SP E B b0 k D cO hE hB τ hτ (by
      rw [hpl, hpk, hpN, Int.toNat_natCast, hmem _ (Int.natCast_nonneg _)]
      exact hcells c hc)
    refine ⟨hgb, ?_⟩
    have hpw : ∀ q, q ≠ pc1 → q ≠ pc2 → q ≠ pRN → q ≠ pRP → (gateBody.den E τ).ptrs q = τ.ptrs q :=
      fun q h1 h2 h3 h4 => HS.pw_den E gateBody q (gateBody_PW q h1 h2 h3 h4) τ
    have hcel := HS.den_cells E gateBody gateBody_CW (by simp [gateBody, seqs, HS.PW, PB]) τ
      (by rw [hPBτ]; exact hPB)
    refine ⟨fun q => ?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
    · simp only [HS.loopStep]
      rcases eq_or_ne q pl with rfl | hq
      · simp only [Function.update_self]
        rw [hpw pl (by decide) (by decide) (by decide) (by decide), hpl]
        simp only [bnd_16]; omega
      · simp only [Function.update_of_ne hq]; exact hgb.2 q
    · simp only [HS.loopStep, Function.update_self]
      rw [hpw pl (by decide) (by decide) (by decide) (by decide), hpl]; push_cast; ring
    · simp only [HS.loopStep]
      rw [Function.update_of_ne (by decide), hpw pk (by decide) (by decide) (by decide) (by decide), hpk]
    · simp only [HS.loopStep]
      rw [Function.update_of_ne (by decide), hpw pN (by decide) (by decide) (by decide) (by decide), hpN]
    · simp only [HS.loopStep]
      rw [Function.update_of_ne (by decide), hpw PB (by decide) (by decide) (by decide) (by decide), hPBτ]
    · simp only [HS.loopStep]; rw [hcel z hz, hmem z hz]
  · intro τ ⟨hτ, _⟩ q
    rcases eq_or_ne q pl with rfl | hq
    · simp
    · simp only [Function.update_of_ne hq]; exact hτ q

/-! ### The estimator chain -/

theorem ychainBody_PW (o q : ℕ) (h1 : q ≠ pc1) (h2 : q ≠ pyn) (h3 : q ≠ pyr) :
    (ychainBody o).PW q := by
  simp only [pc1, pyn, pyr] at h1 h2 h3
  simp [ychainBody, seqs, HS.PW]
  omega

theorem ychainBody_CW (o : ℕ) : (ychainBody o).CW := by simp [ychainBody, seqs, HS.CW]

theorem ychainBody_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (o : ℕ) (τ : State) (hτ : PBnd (bnd B b0 k D) τ)
    (hcell : ⌈τ.mem (((τ.ptrs pyl).toNat * (1 + (τ.ptrs pk).toNat * (τ.ptrs pN).toNat) : ℕ) : ℤ)⌉₊ ≤ k) :
    SP E (bnd B b0 k D) cO (ychainBody o) τ := by
  have hsq := hB.sq
  have hk := hB.hk
  simp only [ychainBody, seqs]
  refine SP.seq_ceil hτ ?_ (fun h1 => ?_)
  · simp only [RE.den, NE.den, blk, pyn, bnd_21]
    exact hcell
  refine SP.seq_syn hE ?_ h1 (fun h2 => ?_)
  · simp [HS.SynOK, HS.PW, NE.vb]; omega
  refine SP.seq_syn hE ?_ h2 (fun h3 => ?_)
  · simp [HS.SynOK, HS.PW, NE.vb]; omega
  exact SP.syn hE (by simp [HS.SynOK, NE.vb]) h3

theorem ychain_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (o Z : ℕ) (σ : State) (hσ : PBnd (bnd B b0 k D) σ) (hPB : σ.ptrs PB < 0)
    (hHB : (σ.ptrs pH).toNat ≤ B)
    (hcells : ∀ l < (σ.ptrs pH).toNat,
      ⌈σ.mem ((l * (1 + (σ.ptrs pk).toNat * (σ.ptrs pN).toNat) : ℕ) : ℤ)⌉₊ ≤ k) :
    SP E (bnd B b0 k D) cO (ychain o Z) σ := by
  have hsq := hB.sq
  have hk := hB.hk
  have hb0 := hB.hb0
  simp only [ychain, seqs]
  refine SP.seq_syn hE trivial hσ (fun h1 => ?_)
  refine SP.seq_syn hE (by simp [HS.SynOK, NE.vb]; exact hB.k1) h1 (fun h2 => ?_)
  set σ1 := (HS.pset pyr (.lit 1)).den E ((HS.aset RYP (.lit 0) (.lit 1)).den E σ) with hσ1
  have hp1 : σ1.ptrs = Function.update σ.ptrs pyr 1 := by simp [σ1, HS.den, NE.den]
  have hm1 : ∀ z : ℤ, 0 ≤ z → σ1.mem z = σ.mem z := by
    intro z hz
    simp only [σ1, HS.den, NE.den]
    rw [Function.update_of_ne]
    simp only [cell]; omega
  have hHσ : (NE.var pH).den σ1 HS.ev0 = (σ.ptrs pH).toNat := by
    simp [NE.den, hp1]
  have hfill : HS.SynOK (bnd B b0 k D) (.loop pc1 (.var pyr) (.loop pc2 (.var pd)
      (.aset Z (.add (.add (.mul (.var pt) (.var pN)) (.mul (.var pc1) (.var pd))) (.var pc2))
        (zexpr o)))) := by
    simp [HS.SynOK, HS.PW, NE.vb]; omega
  suffices hloop : SP E (bnd B b0 k D) cO (.loop pyl (.var pH) (ychainBody o)) σ1 from
    SP.seq hloop (SP.syn hE hfill hloop.2)
  refine SP.loop (fun c τ => PBnd (bnd B b0 k D) τ ∧ τ.ptrs pyl = c ∧ τ.ptrs pk = σ.ptrs pk ∧
      τ.ptrs pN = σ.ptrs pN ∧ τ.ptrs PB = σ.ptrs PB ∧ ∀ z : ℤ, 0 ≤ z → τ.mem z = σ.mem z)
    h2 ?_ ?_ ?_
  · refine ⟨fun q => ?_, by simp, ?_, ?_, ?_, fun z hz => hm1 z hz⟩
    · rcases eq_or_ne q pyl with rfl | hq
      · simp
      · simp only [Function.update_of_ne hq]; exact h2 q
    · simp [hp1]
    · simp [hp1]
    · simp [hp1, PB]
  · intro c hc τ ⟨hτ, hpl, hpk, hpN, hPBτ, hmem⟩
    rw [hHσ] at hc
    have hgb := ychainBody_SP E B b0 k D cO hE hB o τ hτ (by
      rw [hpl, hpk, hpN, Int.toNat_natCast, hmem _ (Int.natCast_nonneg _)]
      exact hcells c hc)
    refine ⟨hgb, ?_⟩
    have hpw : ∀ q, q ≠ pc1 → q ≠ pyn → q ≠ pyr → ((ychainBody o).den E τ).ptrs q = τ.ptrs q :=
      fun q h1 h2 h3 => HS.pw_den E (ychainBody o) q (ychainBody_PW o q h1 h2 h3) τ
    have hcel := HS.den_cells E (ychainBody o) (ychainBody_CW o)
      (by simp [ychainBody, seqs, HS.PW, PB]) τ (by rw [hPBτ]; exact hPB)
    refine ⟨fun q => ?_, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
    · simp only [HS.loopStep]
      rcases eq_or_ne q pyl with rfl | hq
      · simp only [Function.update_self]
        rw [hpw pyl (by decide) (by decide) (by decide), hpl]
        simp only [bnd_19]; omega
      · simp only [Function.update_of_ne hq]; exact hgb.2 q
    · simp only [HS.loopStep, Function.update_self]
      rw [hpw pyl (by decide) (by decide) (by decide), hpl]; push_cast; ring
    · simp only [HS.loopStep]
      rw [Function.update_of_ne (by decide), hpw pk (by decide) (by decide) (by decide), hpk]
    · simp only [HS.loopStep]
      rw [Function.update_of_ne (by decide), hpw pN (by decide) (by decide) (by decide), hpN]
    · simp only [HS.loopStep]
      rw [Function.update_of_ne (by decide), hpw PB (by decide) (by decide) (by decide), hPBτ]
    · simp only [HS.loopStep]; rw [hcel z hz, hmem z hz]
  · intro τ ⟨hτ, _⟩ q
    rcases eq_or_ne q pyl with rfl | hq
    · simp
    · simp only [Function.update_of_ne hq]; exact hτ q

/-! ### Frames of the sample loop -/

/-- Parameters, `PB`, `pOA`, `pH` and the cells below `OA` are unchanged. -/
structure Fr (σ τ : State) : Prop where
  fpk : τ.ptrs pk = σ.ptrs pk
  fpN : τ.ptrs pN = σ.ptrs pN
  fpH : τ.ptrs pH = σ.ptrs pH
  fpB : τ.ptrs PB = σ.ptrs PB
  fpOA : τ.ptrs pOA = σ.ptrs pOA
  fmem : ∀ z : ℤ, 0 ≤ z → z < σ.ptrs pOA → τ.mem z = σ.mem z

theorem Fr.refl (σ : State) : Fr σ σ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem Fr.trans {σ τ ρ : State} (h1 : Fr σ τ) (h2 : Fr τ ρ) : Fr σ ρ :=
  ⟨h2.fpk.trans h1.fpk, h2.fpN.trans h1.fpN, h2.fpH.trans h1.fpH, h2.fpB.trans h1.fpB,
    h2.fpOA.trans h1.fpOA, fun z hz hz' => by rw [h2.fmem z hz (by rw [h1.fpOA]; exact hz'), h1.fmem z hz hz']⟩

/-- Statements without cell writes that keep the frame registers. -/
def FrOK (s : HS) : Prop := s.CW ∧ s.PW pk ∧ s.PW pN ∧ s.PW pH ∧ s.PW PB ∧ s.PW pOA

theorem Fr.step (E : Env) {s : HS} (hs : FrOK s) {σ τ : State} (hPB : σ.ptrs PB < 0)
    (h : Fr σ τ) : Fr σ (s.den E τ) := by
  obtain ⟨hcw, h1, h2, h3, h4, h5⟩ := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, fun z hz hz' => ?_⟩
  · rw [HS.pw_den E s _ h1, h.fpk]
  · rw [HS.pw_den E s _ h2, h.fpN]
  · rw [HS.pw_den E s _ h3, h.fpH]
  · rw [HS.pw_den E s _ h4, h.fpB]
  · rw [HS.pw_den E s _ h5, h.fpOA]
  · rw [HS.den_cells E s hcw h4 τ (by rw [h.fpB]; exact hPB) z hz, h.fmem z hz hz']

theorem Fr.orc (E : Env) {σ τ : State} (h : Fr σ τ) : Fr σ ((HS.orc 0 pOA).den E τ) := by
  refine ⟨h.fpk, h.fpN, h.fpH, h.fpB, h.fpOA, fun z hz hz' => ?_⟩
  simp only [HS.den, writeBlock]
  rw [if_neg (by rw [h.fpOA]; omega)]
  exact h.fmem z hz hz'

theorem Fr.upd {σ τ : State} (h : Fr σ τ) (q : ℕ) (v : ℤ) (h1 : q ≠ pk) (h2 : q ≠ pN)
    (h3 : q ≠ pH) (h4 : q ≠ PB) (h5 : q ≠ pOA) :
    Fr σ { τ with ptrs := Function.update τ.ptrs q v } :=
  ⟨by simp [Function.update_of_ne h1.symm, h.fpk], by simp [Function.update_of_ne h2.symm, h.fpN],
    by simp [Function.update_of_ne h3.symm, h.fpH], by simp [Function.update_of_ne h4.symm, h.fpB],
    by simp [Function.update_of_ne h5.symm, h.fpOA], h.fmem⟩

theorem frOK_gfill : FrOK gfill := by simp [FrOK, gfill, HS.CW, HS.PW, PB]
theorem frOK_xfill (Ai : RE) : FrOK (xfill Ai) := by simp [FrOK, xfill, HS.CW, HS.PW, PB]
theorem frOK_gate (H : NE) : FrOK (gate H) := by
  simp [FrOK, gate, gateBody, seqs, HS.CW, HS.PW, PB]
theorem frOK_ychain (o Z : ℕ) : FrOK (ychain o Z) := by
  simp [FrOK, ychain, ychainBody, seqs, HS.CW, HS.PW, PB]
theorem frOK_aset (j : ℕ) (i : NE) (e : RE) : FrOK (.aset j i e) := by simp [FrOK, HS.CW, HS.PW]

/-! ### Syntactic pieces -/

section syn
variable {B b0 k D : ℕ}

theorem syn_gfill (hB : BndOK B b0 k D) : gfill.SynOK (bnd B b0 k D) := by
  have := hB.hm; have := hB.sq
  simp [gfill, HS.SynOK, HS.PW, NE.vb]; omega

theorem syn_xfill (hB : BndOK B b0 k D) (Ai : RE) : (xfill Ai).SynOK (bnd B b0 k D) := by
  have := hB.h3D; have := hB.sq; have := hB.hb0
  simp [xfill, HS.SynOK, HS.PW, NE.vb]; omega

theorem syn_mfill (hB : BndOK B b0 k D) (j : ℕ) (e : RE) : (mfill j e).SynOK (bnd B b0 k D) := by
  have := hB.hN; have := hB.sq
  simp [mfill, HS.SynOK, HS.PW, NE.vb]; omega

theorem syn_jac (hB : BndOK B b0 k D) :
    (HS.ifn (.var pNh) (.lit 1) .skip (.loop pit (.var ptJ) jacobiStep)).SynOK (bnd B b0 k D) := by
  have := hB.hN; have := hB.sq; have := hB.hk; have := hB.k1
  simp [jacobiStep, pivot, rotParams, mfill, seqs, HS.SynOK, HS.PW, NE.vb]
  omega

end syn

/-! ### One sample -/

theorem sampleBody_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (σ : State) (hσ : PBnd (bnd B b0 k D) σ) (hPB : σ.ptrs PB < 0)
    (hHB : (σ.ptrs pH).toNat + 1 ≤ B)
    (hcells : ∀ l ≤ (σ.ptrs pH).toNat,
      ⌈σ.mem ((l * (1 + (σ.ptrs pk).toNat * (σ.ptrs pN).toNat) : ℕ) : ℤ)⌉₊ ≤ k ∧
      ((l * (1 + (σ.ptrs pk).toNat * (σ.ptrs pN).toNat) : ℕ) : ℤ) < σ.ptrs pOA) :
    SP E (bnd B b0 k D) cO sampleBody σ := by
  simp only [sampleBody, seqs]
  refine SP.seq_syn hE (by simp [HS.SynOK]) hσ (fun h1 => ?_)
  have F1 : Fr σ ((HS.orc 0 pOA).den E σ) := Fr.orc E (Fr.refl σ)
  refine SP.seq_syn hE (syn_gfill hB) h1 (fun h2 => ?_)
  have F2 := Fr.step E frOK_gfill hPB F1
  refine SP.seq_syn hE (syn_xfill hB _) h2 (fun h3 => ?_)
  have F3 := Fr.step E (frOK_xfill (.cel (.add (.var pOA) (.var pc2)))) hPB F2
  have hg := gate_SP E B b0 k D cO hE hB (.add (.var pH) (.lit 1)) _ h3
    (by rw [F3.fpB]; exact hPB) (by simp [NE.NoVar]) (by simp only [NE.den, F3.fpH]; omega)
    (fun l hl => by
      simp only [NE.den, F3.fpH] at hl
      rw [F3.fpk, F3.fpN, F3.fmem _ (Int.natCast_nonneg _) (hcells l (by omega)).2]
      exact (hcells l (by omega)).1)
  refine SP.seq hg ?_
  have F4 := Fr.step E (frOK_gate (.add (.var pH) (.lit 1))) hPB F3
  refine SP.seq_syn hE trivial hg.2 (fun h5 => ?_)
  have F5 := Fr.step E (frOK_aset RPS (.var pt) (.var rAL)) hPB F4
  have hy1 := ychain_SP E B b0 k D cO hE hB 1 RZ1 _ h5 (by rw [F5.fpB]; exact hPB)
    (by rw [F5.fpH]; omega)
    (fun l hl => by
      rw [F5.fpH] at hl
      rw [F5.fpk, F5.fpN, F5.fmem _ (Int.natCast_nonneg _) (hcells l (by omega)).2]
      exact (hcells l (by omega)).1)
  refine SP.seq hy1 ?_
  have F6 := Fr.step E (frOK_ychain 1 RZ1) hPB F5
  exact ychain_SP E B b0 k D cO hE hB 2 RZ2 _ hy1.2 (by rw [F6.fpB]; exact hPB)
    (by rw [F6.fpH]; omega)
    (fun l hl => by
      rw [F6.fpH] at hl
      rw [F6.fpk, F6.fpN, F6.fmem _ (Int.natCast_nonneg _) (hcells l (by omega)).2]
      exact (hcells l (by omega)).1)

theorem sampleBody_Fr (E : Env) (σ : State) (hPB : σ.ptrs PB < 0) :
    Fr σ (sampleBody.den E σ) := by
  simp only [sampleBody, seqs, HS.den]
  have F1 : Fr σ ((HS.orc 0 pOA).den E σ) := Fr.orc E (Fr.refl σ)
  have F2 := Fr.step E frOK_gfill hPB F1
  have F3 := Fr.step E (frOK_xfill (.cel (.add (.var pOA) (.var pc2)))) hPB F2
  have F4 := Fr.step E (frOK_gate (.add (.var pH) (.lit 1))) hPB F3
  have F5 := Fr.step E (frOK_aset RPS (.var pt) (.var rAL)) hPB F4
  have F6 := Fr.step E (frOK_ychain 1 RZ1) hPB F5
  exact Fr.step E (frOK_ychain 2 RZ2) hPB F6

theorem sampleBody_PW_pt : sampleBody.PW pt := by
  simp [sampleBody, seqs, gfill, xfill, gate, gateBody, ychain, ychainBody, HS.PW]

theorem sampleLoop_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (σ : State) (hσ : PBnd (bnd B b0 k D) σ) (hPB : σ.ptrs PB < 0)
    (hHB : (σ.ptrs pH).toNat + 1 ≤ B)
    (hcells : ∀ l ≤ (σ.ptrs pH).toNat,
      ⌈σ.mem ((l * (1 + (σ.ptrs pk).toNat * (σ.ptrs pN).toNat) : ℕ) : ℤ)⌉₊ ≤ k ∧
      ((l * (1 + (σ.ptrs pk).toNat * (σ.ptrs pN).toNat) : ℕ) : ℤ) < σ.ptrs pOA) :
    SP E (bnd B b0 k D) cO (.loop pt (.var pn) sampleBody) σ := by
  refine SP.loop (fun c τ => PBnd (bnd B b0 k D) τ ∧ τ.ptrs pt = c ∧ Fr σ τ) hσ ?_ ?_ ?_
  · refine ⟨fun q => ?_, by simp, Fr.upd (Fr.refl σ) pt 0 (by decide) (by decide) (by decide)
      (by decide) (by decide)⟩
    rcases eq_or_ne q pt with rfl | hq
    · simp
    · simp only [Function.update_of_ne hq]; exact hσ q
  · intro c hc τ ⟨hτ, hpt, hF⟩
    have hsb := sampleBody_SP E B b0 k D cO hE hB τ hτ (by rw [hF.fpB]; exact hPB)
      (by rw [hF.fpH]; exact hHB)
      (fun l hl => by
        rw [hF.fpH] at hl
        rw [hF.fpk, hF.fpN, hF.fpOA, hF.fmem _ (Int.natCast_nonneg _) (hcells l hl).2]
        exact hcells l hl)
    refine ⟨hsb, fun q => ?_, ?_, ?_⟩
    · simp only [HS.loopStep]
      rcases eq_or_ne q pt with rfl | hq
      · simp only [Function.update_self]
        rw [HS.pw_den E sampleBody pt sampleBody_PW_pt τ, hpt]
        have := hσ pn
        simp only [NE.den, pn, pt, bnd_6, bnd_12] at hc this ⊢
        omega
      · simp only [Function.update_of_ne hq]; exact hsb.2 q
    · simp only [HS.loopStep, Function.update_self]
      rw [HS.pw_den E sampleBody pt sampleBody_PW_pt τ, hpt]; push_cast; ring
    · exact (hF.trans (sampleBody_Fr E τ (by rw [hF.fpB]; exact hPB))).upd pt _ (by decide)
        (by decide) (by decide) (by decide) (by decide)
  · intro τ ⟨hτ, _⟩ q
    rcases eq_or_ne q pt with rfl | hq
    · simp
    · simp only [Function.update_of_ne hq]; exact hτ q

/-! ### The selection -/

theorem selBody_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (ρ : State) (hρ : PBnd (bnd B b0 k D) ρ) :
    SP E (bnd B b0 k D) cO selBody ρ := by
  have := hB.hN; have := hB.sq
  refine SP.ifle hρ (fun _ => SP.skip hρ) (fun _ => SP.ifn hρ (fun _ => SP.skip hρ) (fun hlt => ?_))
  refine SP.seq_syn hE (by simp [HS.SynOK, HS.PW, NE.vb]; omega) hρ (fun hL => ⟨hL, fun q => ?_⟩)
  rw [pset_ptrs]
  rcases eq_or_ne q pcnt with rfl | hq
  · simp only [Function.update_self, Int.toNat_natCast, NE.den]
    have hpw1 := HS.pw_den E (.loop pc1 (.var pNh)
        (.cset (.add (.add (.add (blk (.var pH)) (.lit 1)) (.mul (.var pcnt) (.var pN)))
          (.var pc1)) (mat RV (.var pix) (.var pc1)))) pcnt (by simp [HS.PW]) ρ
    rw [hpw1]
    have := hρ pk
    simp only [NE.den, not_le] at hlt
    simp only [pcnt, pk, bnd_28, bnd_1] at this hlt ⊢
    omega
  · simp only [Function.update_of_ne hq]; exact hL q

theorem select_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (σ : State) (hσ : PBnd (bnd B b0 k D) σ) :
    SP E (bnd B b0 k D) cO select σ := by
  have := hB.hN; have := hB.sq; have := hB.k1
  rw [select_eq]
  simp only [seqs]
  refine SP.seq_syn hE (by simp [HS.SynOK, NE.vb]) hσ (fun h1 => ?_)
  have hloop : SP E (bnd B b0 k D) cO (.loop pix (.var pNh) selBody)
      ((HS.pset pcnt (.lit 0)).den E σ) := by
    refine SP.loop (fun c τ => PBnd (bnd B b0 k D) τ ∧ τ.ptrs pix = c) h1 ?_ ?_ ?_
    · refine ⟨fun q => ?_, by simp⟩
      rcases eq_or_ne q pix with rfl | hq
      · simp
      · simp only [Function.update_of_ne hq]; exact h1 q
    · intro c hc τ ⟨hτ, hpix⟩
      have hsb := selBody_SP E B b0 k D cO hE hB τ hτ
      have hpw := HS.pw_den E selBody pix (by simp [selBody, HS.PW]) τ
      refine ⟨hsb, fun q => ?_, ?_⟩
      · simp only [HS.loopStep]
        rcases eq_or_ne q pix with rfl | hq
        · simp only [Function.update_self]
          rw [hpw, hpix]
          have := h1 pNh
          simp only [NE.den, pNh, pix, bnd_11, bnd_27] at hc this ⊢
          omega
        · simp only [Function.update_of_ne hq]; exact hsb.2 q
      · simp only [HS.loopStep, Function.update_self]
        rw [hpw, hpix]; push_cast; ring
    · intro τ ⟨hτ, _⟩ q
      rcases eq_or_ne q pix with rfl | hq
      · simp
      · simp only [Function.update_of_ne hq]; exact hτ q
  exact SP.seq hloop (SP.seq_syn hE trivial hloop.2
    (fun h3 => SP.syn hE (by simp [HS.SynOK, NE.vb]) h3))

/-! ### One stage, and the stage loop -/

theorem stageBody_SP (E : Env) (B b0 k D cO : ℕ) (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B b0 k D) (σ : State) (hσ : PBnd (bnd B b0 k D) σ) (hPB : σ.ptrs PB < 0)
    (hHB : (σ.ptrs pH).toNat + 1 ≤ B)
    (hcells : ∀ l ≤ (σ.ptrs pH).toNat,
      ⌈σ.mem ((l * (1 + (σ.ptrs pk).toNat * (σ.ptrs pN).toNat) : ℕ) : ℤ)⌉₊ ≤ k ∧
      ((l * (1 + (σ.ptrs pk).toNat * (σ.ptrs pN).toNat) : ℕ) : ℤ) < σ.ptrs pOA) :
    SP E (bnd B b0 k D) cO stageBody σ := by
  simp only [stageBody, seqs]
  refine SP.seq_syn hE (by simp [HS.SynOK, NE.vb]) hσ (fun h1 => ?_)
  have F1 : Fr σ ((HS.pset pNh (.mul (.var prp) (.var pd))).den E σ) :=
    Fr.upd (Fr.refl σ) pNh _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs := sampleLoop_SP E B b0 k D cO hE hB _ h1 (by rw [F1.fpB]; exact hPB)
    (by rw [F1.fpH]; exact hHB)
    (fun l hl => by
      rw [F1.fpH] at hl
      rw [F1.fpk, F1.fpN, F1.fpOA, F1.fmem _ (Int.natCast_nonneg _) (hcells l hl).2]
      exact hcells l hl)
  refine SP.seq hs ?_
  refine SP.seq_syn hE (syn_mfill hB _ _) hs.2 (fun h3 => ?_)
  refine SP.seq_syn hE (syn_mfill hB _ _) h3 (fun h4 => ?_)
  refine SP.seq_syn hE (syn_jac hB) h4 (fun h5 => ?_)
  exact select_SP E B b0 k D cO hE hB _ h5

theorem stageBody_PW_pH : stageBody.PW pH := by
  simp [stageBody, sampleBody, gfill, xfill, gate, gateBody, ychain, ychainBody, mfill, jacobiStep,
    pivot, rotParams, select, seqs, HS.PW, pH, pNh, pt, pc1, pc2, pl, pRP, pRN, pyl, pyr, pyn, pit,
    pP, pQ, pa, pb, pix, pcnt, prp]

theorem stageLoop_SP (E : Env) (B cO : ℕ) (σ0 : State) (p : SPrm) (OA : ℕ)
    (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hB : BndOK B p.d p.k p.D) (hσ0 : PBnd (bnd B p.d p.k p.D) σ0)
    (hBn : σ0.ptrs PB < 0) (hd : σ0.ptrs pd = p.d) (hk : σ0.ptrs pk = p.k)
    (hN : σ0.ptrs pN = p.k * p.d) (hD : σ0.ptrs pD = p.D) (hm : σ0.ptrs pm = 3 * p.D)
    (hOA : σ0.ptrs pOA = OA) (hn : σ0.ptrs pn = p.n) (htJ : σ0.ptrs ptJ = p.tJ)
    (hpt : σ0.ptrs pt = 0) (h10 : σ0.ptrs pc1 = 0) (h20 : σ0.ptrs pc2 = 0) (hl0 : σ0.ptrs pl = 0)
    (hyl : σ0.ptrs pyl = 0) (hit : σ0.ptrs pit = 0) (hix : σ0.ptrs pix = 0)
    (hs2 : σ0.regs rs2 = p.s2) (hT : σ0.regs rT = p.T) (hL : σ0.regs rL = p.L)
    (hth : σ0.regs rth = p.θ) (hg0 : σ0.gused = 0) (hc0 : σ0.calls 0 = 0)
    (hOAe : OA = p.D * (1 + p.k * (p.k * p.d)) + 5)
    (hinit : ∀ z < p.D * (1 + p.k * (p.k * p.d)), σ0.mem z = 0)
    (hout : p.d ≤ (E.chan 0).outDim) (hin : (E.chan 0).inDim = 0) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k)
    (hrp : σ0.ptrs prp = 1) :
    SP E (bnd B p.d p.k p.D) cO (.loop pH (.var pD) stageBody) σ0 := by
  have hN0 : 0 < p.k * p.d := Nat.mul_pos (by omega) (by omega)
  have hDB := hB.hD
  have hDv : (NE.var pD).den σ0 HS.ev0 = p.D := by simp only [NE.den, hD, Int.toNat_natCast]
  refine SP.loop (fun c τ => StInv E σ0 p OA c τ ∧ PBnd (bnd B p.d p.k p.D) τ) hσ0
    ⟨StInv.zero E σ0 p OA hrp, ?_⟩ ?_ ?_
  · intro q
    rcases eq_or_ne q pH with rfl | hq
    · simp
    · simp only [Function.update_of_ne hq]; exact hσ0 q
  · intro c hc τ ⟨hI, hτ⟩
    rw [hDv] at hc
    have hτPB : τ.ptrs PB = σ0.ptrs PB := hI.ptr PB (by decide)
    have hτpk : τ.ptrs pk = p.k := by rw [hI.ptr pk (by decide), hk]
    have hτpN : τ.ptrs pN = p.k * p.d := by rw [hI.ptr pN (by decide), hN]
    have hτpOA : τ.ptrs pOA = OA := by rw [hI.ptr pOA (by decide), hOA]
    have hsb := stageBody_SP E B p.d p.k p.D cO hE hB τ hτ (by rw [hτPB]; exact hBn)
      (by rw [hI.H, Int.toNat_natCast]; omega)
      (fun l hl => by
        rw [hI.H, Int.toNat_natCast] at hl
        have hlz : l * (1 + p.k * (p.k * p.d)) < OA := by
          have := Nat.mul_le_mul_right (1 + p.k * (p.k * p.d)) (show l ≤ p.D by omega)
          omega
        rw [hτpk, hτpN, hτpOA, ← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast]
        refine ⟨?_, by exact_mod_cast hlz⟩
        rw [hI.cells _ hlz]
        have := descM_rows p E (σ0.regs rsg) (fun z : ℕ => σ0.mem z) hN0 hk1
          (fun z hz => hinit z hz) c hc.le (l + 1) (by omega) (by omega)
        simp only [gRows] at this
        exact this)
    refine ⟨hsb, stInv_step E σ0 p OA hBn hd hk hN hD hm hOA hn htJ hpt h10 h20 hl0 hyl hit hix
      hs2 hT hL hth hg0 hc0 hOAe hinit hout hin hd1 hk1 c hc τ hI, fun q => ?_⟩
    simp only [HS.loopStep]
    rcases eq_or_ne q pH with rfl | hq
    · simp only [Function.update_self]
      rw [HS.pw_den E stageBody pH stageBody_PW_pH τ, hI.H]
      simp only [bnd_9, pH]
      omega
    · simp only [Function.update_of_ne hq]; exact hsb.2 q
  · intro τ ⟨_, hτ⟩ q
    rcases eq_or_ne q pH with rfl | hq
    · simp
    · simp only [Function.update_of_ne hq]; exact hτ q

/-! ### The initialization -/

/-- The statements of `initA`. -/
def initAL (Γ cE : ℚ) : List HS := [
  .rset rv (.cel (.lit 0)), .rset rtau (.cel (.lit 2)), .rset rxi (.cel (.lit 3)),
  .rset rdel (.cel (.lit 4)),
  .pset pN (.mul (.var pk) (.var pd)),
  .pset pF (.mul (.var pD) (.add (.lit 1) (.mul (.var pk) (.var pN)))),
  .pset pOA (.add (.var pF) (.lit 5)),
  .pset pm (.mul (.lit 3) (.var pD)),
  .negp PB pz,
  .rset rs2 (.mul (.mul (.lit 3) (.nat (.var pD))) (.var rv)),
  .rset rsg (.sqrt (.var rs2)),
  .rset rT (.div (.mul (.mul (.nat (.var pD)) (.nat (.var pN)))
      (.exp (.mul (.nat (.var pD)) (.log (.lit Γ))))) (.var rtau)),
  .rset rS2 (.mul (.mul (.lit 4) (.mul (.var rT) (.var rT)))
      (.exp (.mul (.nat (.var pD)) (.log (.lit cE))))),
  .rset reps (.div (.mul (.nat (.var pk)) (.var rxi))
      (.mul (.lit 2) (.mul (.nat (.var pN)) (.nat (.var pN))))),
  .rset rL (.div (.mul (.lit 2) (.var rS2)) (.var reps)),
  .rset rth (.mul (.mul (.lit 3) (.nat (.var pN))) (.var reps)),
  .ceil pn (.mul (.div (.mul (.lit 8) (.mul (.var rL) (.var rL))) (.mul (.var reps) (.var reps)))
      (.log (.div (.mul (.mul (.lit 2) (.mul (.nat (.var pN)) (.nat (.var pN)))) (.nat (.var pD)))
        (.var rdel)))),
  .ceil ptJ (.mul (.mul (.nat (.var pN)) (.nat (.var pN)))
      (.log (.div (.mul (.nat (.var pN)) (.var rL)) (.var reps))))]

theorem initA_eq (Γ cE : ℚ) : initA Γ cE = seqs (initAL Γ cE) := rfl

/-- The statements of `initC`. -/
def initCL : List HS := [
  .cset (.var pF) (.lit (-5)),
  .cset (.add (.var pF) (.lit 1)) (.nat (.var pk)),
  .cset (.add (.var pF) (.lit 2)) (.nat (.var pD)),
  .cset (.add (.var pF) (.lit 3)) (.var rs2),
  .cset (.add (.var pF) (.lit 4)) (.var rT),
  .pset prp (.lit 1)]

theorem pcInit_eq' (Γ cE : ℚ) : pcInit Γ cE = seqs (initAL Γ cE ++ initB :: initCL) := rfl

theorem initAL_split (Γ cE : ℚ) : initAL Γ cE = (initAL Γ cE).take 16 ++ (initAL Γ cE).drop 16 :=
  (List.take_append_drop 16 _).symm

theorem initAL_drop (Γ cE : ℚ) : (initAL Γ cE).drop 16 = [
  .ceil pn (.mul (.div (.mul (.lit 8) (.mul (.var rL) (.var rL))) (.mul (.var reps) (.var reps)))
      (.log (.div (.mul (.mul (.lit 2) (.mul (.nat (.var pN)) (.nat (.var pN)))) (.nat (.var pD)))
        (.var rdel)))),
  .ceil ptJ (.mul (.mul (.nat (.var pN)) (.nat (.var pN)))
      (.log (.div (.mul (.nat (.var pN)) (.var rL)) (.var reps))))] := rfl

theorem compressionStart_PBnd (B d k D : ℕ) (v τ ξ δ' : ℝ) :
    PBnd (bnd B d k D) (compressionStart d k D v τ ξ δ') := by
  intro q
  simp only [compressionStart, initState, listPtrs]
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | rfl | h3
  · simp
  · simp
  · simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp

theorem initA_PBnd (E : Env) (Γ cE : ℚ) (d k D : ℕ) (v τ ξ δ' : ℝ) (B : ℕ)
    (hn : iNs Γ cE d k D τ ξ δ' ≤ B) (htJ : itJ Γ cE d k D τ ξ ≤ B) :
    PBnd (bnd B d k D) ((initA Γ cE).den E (compressionStart d k D v τ ξ δ')) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := initA_ptrs E Γ cE d k D v τ ξ δ'
  intro q
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | rfl | h3
  · rw [show (0 : ℕ) = pd from rfl, a2]; simp [pd]
  · rw [show (1 : ℕ) = pk from rfl, a3]; simp [pk]
  · rw [show (2 : ℕ) = pD from rfl, a5]; simp [pD]
  by_cases e1 : q = PB
  · subst e1; rw [a1]; simp
  by_cases e2 : q = pN
  · subst e2; rw [a4, toNat_mulc]; simp [pN]
  by_cases e3 : q = pF
  · subst e3; rw [a7, Int.toNat_natCast]; simp [pF, iF]
  by_cases e4 : q = pOA
  · subst e4; rw [a8]; simp only [pOA, bnd_5, iF]; omega
  by_cases e5 : q = pm
  · subst e5; rw [a6]; simp only [pm, bnd_8]; omega
  by_cases e6 : q = pn
  · subst e6; rw [a9, Int.toNat_natCast]; simp only [pn, bnd_6]; exact hn
  by_cases e7 : q = ptJ
  · subst e7; rw [a10, Int.toNat_natCast]; simp only [ptJ, bnd_7]; exact htJ
  rw [a11 q e1 e2 e3 e4 e5 e6 e7 h3]; simp

/-! ### The construction: execution conditions -/

theorem pcHS_safe (E : Env) (Γ cE : ℚ) (d k D : ℕ) (v τ ξ δ' : ℝ) (B cO : ℕ)
    (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hd1 : 1 ≤ d) (hk1 : 1 ≤ k) (hD1 : 1 ≤ D)
    (hout : d ≤ (E.chan 0).outDim) (hin : (E.chan 0).inDim = 0)
    (hB : BndOK B d k D) (hn : iNs Γ cE d k D τ ξ δ' ≤ B) (htJ : itJ Γ cE d k D τ ξ ≤ B) :
    (pcHS Γ cE).Safe E (bnd B d k D) cO (compressionStart d k D v τ ξ δ') := by
  have hσ : PBnd (bnd B d k D) (compressionStart d k D v τ ξ δ') :=
    compressionStart_PBnd B d k D v τ ξ δ'
  have hsq := hB.sq
  have hA : SP E (bnd B d k D) cO (seqs (initAL Γ cE)) (compressionStart d k D v τ ξ δ') := by
    rw [initAL_split]
    refine SP.seqs_append _ _ (by simp [initAL]) (by simp [initAL]) _
      (SP.syn hE ?_ hσ) ?_
    · have := hB.hN; have := hB.hF; have := hB.h3D
      simp [initAL, seqs, HS.SynOK, NE.vb, pN, pF, pOA, pm, pk, pd, pD]
    · rw [initAL_drop]
      simp only [seqs]
      refine SP.ceil2 (by decide) (SP.syn (E := E) (cO := cO) hE ?_ hσ).2 ?_
      · have := hB.hN; have := hB.hF; have := hB.h3D
        simp [initAL, seqs, HS.SynOK, NE.vb, pN, pF, pOA, pm, pk, pd, pD]
      · have h := initA_PBnd E Γ cE d k D v τ ξ δ' B hn htJ
        rw [initA_eq, initAL_split, seqs_append_den E _ _ (by simp [initAL]) (by simp [initAL]),
          initAL_drop] at h
        exact h
  have hInit : SP E (bnd B d k D) cO (pcInit Γ cE) (compressionStart d k D v τ ξ δ') := by
    rw [pcInit_eq']
    refine SP.seqs_append _ _ (by simp [initAL]) (by simp) _ hA (SP.syn hE ?_ ?_)
    · have := hB.hF; have := hB.k1
      simp [initB, initCL, seqs, HS.SynOK, HS.PW, NE.vb, pF, pc1, prp]
      omega
    · have h := initA_PBnd E Γ cE d k D v τ ξ δ' B hn htJ
      rw [initA_eq] at h
      exact h
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, (pcInit Γ cE).den E (compressionStart d k D v τ ξ δ') = σ0 := ⟨_, rfl⟩
  have hI0 := pcInit_den E Γ cE d k D v τ ξ δ' hd1 hk1 hD1
  simp only [hσ0] at hI0
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20,
    i21, i22, i23, i24, i25, i26⟩ := hI0
  have hinit : ∀ z < (pcPrm Γ cE d k D v τ ξ δ').D * (1 + (pcPrm Γ cE d k D v τ ξ δ').k *
      ((pcPrm Γ cE d k D v τ ξ δ').k * (pcPrm Γ cE d k D v τ ξ δ').d)), σ0.mem z = 0 := by
    intro z hz
    have := congrFun i26 z
    rw [this]; unfold iCells; rw [if_pos (by exact hz)]
  have hσ0B : PBnd (bnd B (pcPrm Γ cE d k D v τ ξ δ').d (pcPrm Γ cE d k D v τ ξ δ').k
      (pcPrm Γ cE d k D v τ ξ δ').D) σ0 := by rw [← hσ0]; exact hInit.2
  have hL := stageLoop_SP E B cO σ0 (pcPrm Γ cE d k D v τ ξ δ') (iF d k D + 5) hE hB hσ0B i1 i2 i3
    i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 rfl hinit hout hin hd1 hk1
    i23
  simp only [pcHS, seqs]
  refine ⟨hInit.1, ?_, ?_⟩
  · rw [hσ0]; exact hL.1
  · rw [hσ0]; exact hL.2

/-! ### The evaluator: execution conditions -/

theorem gAL_mem (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) :
    ∀ l, 0 ≤ gAL cellR X d k N s2 T l ∧ gAL cellR X d k N s2 T l ≤ 1
  | 0 => by simp [gAL]
  | l + 1 => by
    have ih := gAL_mem cellR X d k N s2 T l
    simp only [gAL]
    split_ifs
    · exact ih
    · norm_num

theorem gLEV_le (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) :
    ∀ l, 0 ≤ gLEV cellR X d k N s2 T l ∧ gLEV cellR X d k N s2 T l ≤ l
  | 0 => by simp [gLEV]
  | l + 1 => by
    have ih := gLEV_le cellR X d k N s2 T l
    have h2 := gAL_mem cellR X d k N s2 T (l + 1)
    simp only [gLEV]
    push_cast
    constructor <;> linarith [ih.1, ih.2, h2.1, h2.2]

/-- The statements of `evA`. -/
def evAL : List HS := [
  .ceil pk (.cel (.add (.var pq) (.lit 1))),
  .ceil pD (.cel (.add (.var pq) (.lit 2))),
  .rset rs2 (.cel (.add (.var pq) (.lit 3))),
  .rset rT (.cel (.add (.var pq) (.lit 4))),
  .rset rsg (.sqrt (.var rs2)),
  .pset pN (.mul (.var pk) (.var pd)),
  .pset pm (.mul (.lit 3) (.var pD)),
  .negp PB pd]

theorem evA_eq' : evA = seqs evAL := rfl

theorem evHS_eq' : evHS = seqs (evAL ++ [gfill, xfill (.pt (.var pc2)), gate (.var pD),
    .ceil 0 (.var rLEV)]) := rfl

theorem evHS_safe (E : Env) (σ : State) (d k D F : ℕ) (s2 T : ℝ) (A : ℕ → ℝ) (B cO : ℕ)
    (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO) (hB : BndOK B (d + D) k D)
    (hσ : PBnd (bnd B (d + D) k D) σ)
    (hq : σ.ptrs pq = F) (hd : σ.ptrs pd = d) (hk : σ.mem ((F + 1 : ℕ) : ℤ) = k)
    (hD : σ.mem ((F + 2 : ℕ) : ℤ) = D)
    (hs2 : σ.mem ((F + 3 : ℕ) : ℤ) = s2) (hT : σ.mem ((F + 4 : ℕ) : ℤ) = T)
    (hA : ∀ i < d, σ.mem (-1 - (i : ℤ)) = A i)
    (h10 : σ.ptrs pc1 = 0) (h20 : σ.ptrs pc2 = 0) (hl0 : σ.ptrs pl = 0) (hD1 : 1 ≤ D)
    (hrows : ∀ l ≤ D, gRows (fun z : ℕ => σ.mem z) k (k * d) l ≤ k) :
    evHS.Safe E (bnd B (d + D) k D) cO σ := by
  have hsq := hB.sq
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    evA_den E σ d k D F s2 T hq hd hk hD hs2 hT
  have hq' : (σ.ptrs pq).toNat = F := by rw [hq]; simp
  -- `evA`
  have hEA : SP E (bnd B (d + D) k D) cO (seqs evAL) σ := by
    simp only [evAL, seqs]
    refine SP.seq_ceil hσ ?_ (fun h1 => SP.seq_ceil h1 ?_ (fun h2 => SP.syn hE ?_ h2))
    · simp only [RE.den, NE.den, hq', pk, bnd_1]
      rw [hk]; simp
    · simp only [RE.den, NE.den, HS.den]
      rw [Function.update_of_ne (by decide), hq']
      simp only [pD, bnd_2]
      rw [hD]; simp
    · simp [HS.SynOK, NE.vb, pN, pm, pk, pd, pD]
  rw [evHS_eq']
  refine (SP.seqs_append _ _ (by simp [evAL]) (by simp) σ hEA ?_).1
  rw [← evA_eq']
  have hA0 := hEA.2
  rw [← evA_eq'] at hA0
  have hBA : (evA.den E σ).ptrs PB < 0 := by rw [a5]; omega
  simp only [seqs]
  refine SP.seq_syn hE (syn_gfill hB) hA0 (fun h3 => ?_)
  refine SP.seq_syn hE (syn_xfill hB _) h3 (fun h4 => ?_)
  have hPBg : (gfill.den E (evA.den E σ)).ptrs PB < 0 := by
    rw [HS.pw_den E gfill PB (by simp [gfill, HS.PW, PB]) _]; exact hBA
  have hPBx : ((xfill (.pt (.var pc2))).den E (gfill.den E (evA.den E σ))).ptrs PB < 0 := by
    rw [HS.pw_den E _ PB (by simp [xfill, HS.PW, PB]) _]; exact hPBg
  have hpkx : ((xfill (.pt (.var pc2))).den E (gfill.den E (evA.den E σ))).ptrs pk = k := by
    rw [HS.pw_den E _ pk (by simp [xfill, HS.PW, pk]) _,
      HS.pw_den E gfill pk (by simp [gfill, HS.PW, pk]) _, a1]
  have hpNx : ((xfill (.pt (.var pc2))).den E (gfill.den E (evA.den E σ))).ptrs pN = k * d := by
    rw [HS.pw_den E _ pN (by simp [xfill, HS.PW, pN]) _,
      HS.pw_den E gfill pN (by simp [gfill, HS.PW, pN]) _, a3]
  have hpDx : ((xfill (.pt (.var pc2))).den E (gfill.den E (evA.den E σ))).ptrs pD = D := by
    rw [HS.pw_den E _ pD (by simp [xfill, HS.PW, pD]) _,
      HS.pw_den E gfill pD (by simp [gfill, HS.PW, pD]) _, a2]
  have hmemx : ∀ z : ℤ, 0 ≤ z →
      ((xfill (.pt (.var pc2))).den E (gfill.den E (evA.den E σ))).mem z = σ.mem z := by
    intro z hz
    rw [HS.den_cells E _ (by simp [xfill, HS.CW]) (by simp [xfill, HS.PW, PB]) _ hPBg z hz,
      HS.den_cells E gfill (by simp [gfill, HS.CW]) (by simp [gfill, HS.PW, PB]) _ hBA z hz, a11]
  have hg := gate_SP E B (d + D) k D cO hE hB (.var pD) _ h4 hPBx (by simp [NE.NoVar])
    (by simp only [NE.den, hpDx, Int.toNat_natCast]; have := hB.hD; omega)
    (fun l hl => by
      simp only [NE.den, hpDx, Int.toNat_natCast] at hl
      rw [hpkx, hpNx, ← Nat.cast_mul, Int.toNat_natCast, Int.toNat_natCast,
        hmemx _ (Int.natCast_nonneg _)]
      have := hrows (l + 1) (by omega)
      simp only [gRows] at this
      exact this)
  refine SP.seq hg (SP.ceil_post hg.2 ?_)
  have hfin := evHS_den E σ d k D F s2 T A hq hd hk hD hs2 hT hA h10 h20 hl0 hD1 hrows
  rw [evHS_eq] at hfin
  intro q
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [hfin, Int.toNat_natCast, bnd_0]
    have := gLEV_le (fun z : ℕ => σ.mem z)
      (vX A (fun c => E.gtape (σ.gused + c)) (Real.sqrt s2) (3 * D) d) d k (k * d) s2 T D
    have h5 : ⌈gLEV (fun z : ℕ => σ.mem z)
        (vX A (fun c => E.gtape (σ.gused + c)) (Real.sqrt s2) (3 * D) d) d k (k * d) s2 T D⌉₊ ≤ D :=
      Nat.ceil_le.mpr this.2
    omega
  · simp only [HS.den, Function.update_of_ne hq0]
    exact hg.2 q

end P41
end GaussMixGated.ExactReal

end

/-! ## Part `P41_Poly` -/

section

/-!
# Polynomial bounds in the size parameter

`P = d + k + τ⁻¹ + ξ⁻¹ + e^D + log(1/δ') + c₀`. The sample size `n` and the Jacobi count `t_J` are
at most a fixed power of `P`; hence so are the pointer bounds and the work of `Pc` and `Ev`.
-/

open MeasureTheory

namespace GaussMixGated.ExactReal
namespace P41

open Stmt

theorem haltsWithin_mono {P : Program} {e : Env} {s : State} {N N' : ℝ} (h : HaltsWithin P e s N)
    (hN : N ≤ N') : HaltsWithin P e s N' := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, h1, h2.trans hN⟩

/-! ### Powers -/

section pw
variable {P : ℝ}

theorem pw_mul (hP : 1 ≤ P) {x y : ℝ} {m n : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ P ^ m) (hy : y ≤ P ^ n) :
    x * y ≤ P ^ (m + n) := by
  rw [pow_add]
  calc x * y ≤ x * P ^ n := mul_le_mul_of_nonneg_left hy hx0
    _ ≤ P ^ m * P ^ n := mul_le_mul_of_nonneg_right hx (by positivity)

theorem pw_mono (hP : 1 ≤ P) {x : ℝ} {m n : ℕ} (hx : x ≤ P ^ m) (hmn : m ≤ n) : x ≤ P ^ n :=
  hx.trans (pow_le_pow_right₀ hP hmn)

theorem pw_add (hP : 2 ≤ P) {x y : ℝ} {m : ℕ} (hx : x ≤ P ^ m) (hy : y ≤ P ^ m) :
    x + y ≤ P ^ (m + 1) := by
  rw [pow_succ]
  have : 0 ≤ P ^ m := by positivity
  nlinarith

theorem nat_le_four_pow (c : ℕ) : c ≤ 4 ^ c := by
  induction c with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have : 0 < 4 ^ n := by positivity
    omega

theorem pw_const (hP : 4 ≤ P) (c : ℕ) {x : ℝ} (hx : x ≤ c) : x ≤ P ^ c := by
  have h1 : (c : ℝ) ≤ 4 ^ c := by exact_mod_cast nat_le_four_pow c
  have h2 : (4 : ℝ) ^ c ≤ P ^ c := pow_le_pow_left₀ (by norm_num) hP c
  linarith

theorem pw_one (_hP : 1 ≤ P) {x : ℝ} (hx : x ≤ P) : x ≤ P ^ 1 := by rw [pow_one]; exact hx

end pw

/-! ### The size parameter -/

/-- `P = d + k + τ⁻¹ + ξ⁻¹ + e^D + log(1/δ') + c₀`. -/
noncomputable def szP (d k D : ℕ) (τ ξ δ' : ℝ) (c₀ : ℕ) : ℝ :=
  (d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀

structure SzOK (P : ℝ) (d k D : ℕ) (τ ξ δ' : ℝ) : Prop where
  hd : (d : ℝ) ≤ P
  hk : (k : ℝ) ≤ P
  hD : (D : ℝ) ≤ P
  heD : Real.exp D ≤ P
  hτ : τ⁻¹ ≤ P
  hξ : ξ⁻¹ ≤ P
  hδ : Real.log (1 / δ') ≤ P
  h4 : 4 ≤ P

theorem szOK_of (d k D : ℕ) (τ ξ δ' : ℝ) (c₀ : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hδ0 : 0 < δ') (hδ1 : δ' < 1) :
    SzOK (szP d k D τ ξ δ' c₀) d k D τ ξ δ' := by
  have h1 : 0 < τ⁻¹ := inv_pos.mpr hτ
  have h2 : 0 < ξ⁻¹ := inv_pos.mpr hξ
  have h3 : 0 < Real.log (1 / δ') := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have h4 : (D : ℝ) + 1 ≤ Real.exp D := Real.add_one_le_exp _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hc : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [szP] <;> linarith

/-! ### The sample size and the Jacobi count -/

section counts

variable {P : ℝ} {d k D : ℕ} {τ ξ δ' : ℝ}

theorem expPow_le (hS : SzOK P d k D τ ξ δ') (q : ℚ) (a : ℕ) (ha : Real.log (q : ℝ) ≤ a) :
    Real.exp ((D : ℝ) * Real.log (q : ℝ)) ≤ P ^ a := by
  calc Real.exp ((D : ℝ) * Real.log (q : ℝ)) ≤ Real.exp ((a : ℝ) * D) := by
        apply Real.exp_le_exp.mpr
        rw [mul_comm (a : ℝ)]
        exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
    _ = Real.exp D ^ a := Real.exp_nat_mul _ _
    _ ≤ P ^ a := pow_le_pow_left₀ (Real.exp_pos _).le hS.heD a

theorem counts_le (Γ cE : ℚ) (a b : ℕ) (ha : Real.log (Γ : ℝ) ≤ a) (hb : Real.log (cE : ℝ) ≤ b)
    (hS : SzOK P d k D τ ξ δ') (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hδ0 : 0 < δ') :
    (iNs Γ cE d k D τ ξ δ' : ℝ) ≤ P ^ (4 * a + 2 * b + 54) ∧
      (itJ Γ cE d k D τ ξ : ℝ) ≤ P ^ (4 * a + 2 * b + 54) := by
  have hP4 := hS.h4
  have hP1 : 1 ≤ P := by linarith
  have hP2 : 2 ≤ P := by linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  -- `N`
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, ((k * d : ℕ) : ℝ) = N := ⟨_, rfl⟩
  have hNe : N = (k : ℝ) * d := by rw [← hNdef]; push_cast; ring
  have hN1 : 1 ≤ N := by rw [hNe]; nlinarith
  have hNP : N ≤ P ^ 2 := by
    rw [hNe, show 2 = 1 + 1 from rfl]
    exact pw_mul hP1 (by positivity) (pw_one hP1 hS.hk) (pw_one hP1 hS.hd)
  -- `Γ^D`, `cE^D`
  obtain ⟨G, hGdef⟩ : ∃ G, Real.exp ((D : ℝ) * Real.log (Γ : ℝ)) = G := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, Real.exp ((D : ℝ) * Real.log (cE : ℝ)) = H := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [← hGdef]; exact Real.exp_pos _
  have hH0 : 0 < H := by rw [← hHdef]; exact Real.exp_pos _
  have hGP : G ≤ P ^ a := by rw [← hGdef]; exact expPow_le hS Γ a ha
  have hHP : H ≤ P ^ b := by rw [← hHdef]; exact expPow_le hS cE b hb
  -- `T`
  obtain ⟨T, hTdef⟩ : ∃ T, iT Γ d k D τ = T := ⟨_, rfl⟩
  have hTe : T = (D : ℝ) * N * G * τ⁻¹ := by
    rw [← hTdef, iT, hNdef, hGdef, div_eq_mul_inv]
  have hT0 : 0 < T := by rw [hTe]; have := inv_pos.mpr hτ; positivity
  have hTP : T ≤ P ^ (a + 4) := by
    rw [hTe, show a + 4 = ((1 + 2) + a) + 1 by ring]
    refine pw_mul hP1 (by positivity) ?_ (pw_one hP1 hS.hτ)
    refine pw_mul hP1 (by positivity) ?_ hGP
    exact pw_mul hP1 (by positivity) (pw_one hP1 hS.hD) hNP
  -- `S₂`
  obtain ⟨S2, hS2def⟩ : ∃ S2, iS2 Γ cE d k D τ = S2 := ⟨_, rfl⟩
  have hS2e : S2 = 4 * (T * T) * H := by rw [← hS2def, iS2, hTdef, hHdef]
  have hS20 : 0 < S2 := by rw [hS2e]; positivity
  have hS2P : S2 ≤ P ^ (2 * a + b + 9) := by
    rw [hS2e, show 2 * a + b + 9 = (1 + ((a + 4) + (a + 4))) + b by ring]
    refine pw_mul hP1 (by positivity) ?_ hHP
    exact pw_mul hP1 (by norm_num) (pw_one hP1 (by linarith)) (pw_mul hP1 hT0.le hTP hTP)
  -- `ε⁻¹`
  obtain ⟨ε, hεdef⟩ : ∃ ε, ieps d k ξ = ε := ⟨_, rfl⟩
  have hεe : ε = (k : ℝ) * ξ / (2 * (N * N)) := by rw [← hεdef, ieps, hNdef]
  have hε0 : 0 < ε := by rw [hεe]; positivity
  have hεi : ε⁻¹ ≤ P ^ 6 := by
    have e1 : ε⁻¹ = 2 * (N * N) * ξ⁻¹ / k := by
      rw [hεe, inv_div]; field_simp
    have e2 : ε⁻¹ ≤ 2 * (N * N) * ξ⁻¹ := by
      rw [e1]; exact div_le_self (by have := inv_pos.mpr hξ; positivity) hk'
    refine e2.trans ?_
    rw [show 6 = (1 + (2 + 2)) + 1 by ring]
    refine pw_mul hP1 (by positivity) ?_ (pw_one hP1 hS.hξ)
    exact pw_mul hP1 (by norm_num) (pw_one hP1 hP2) (pw_mul hP1 (by positivity) hNP hNP)
  -- `L`
  obtain ⟨L, hLdef⟩ : ∃ L, iL Γ cE d k D τ ξ = L := ⟨_, rfl⟩
  have hLe : L = 2 * S2 * ε⁻¹ := by rw [← hLdef, iL, hS2def, hεdef, div_eq_mul_inv]
  have hL0 : 0 < L := by rw [hLe]; have := inv_pos.mpr hε0; positivity
  have hLP : L ≤ P ^ (2 * a + b + 16) := by
    rw [hLe, show 2 * a + b + 16 = (1 + (2 * a + b + 9)) + 6 by ring]
    refine pw_mul hP1 (by positivity) ?_ hεi
    exact pw_mul hP1 (by norm_num) (pw_one hP1 hP2) hS2P
  constructor
  · -- the sample size
    have hQ : 8 * (L * L) / (ε * ε) ≤ P ^ (4 * a + 2 * b + 46) := by
      rw [div_eq_mul_inv, mul_inv, show 4 * a + 2 * b + 46 =
        (2 + ((2 * a + b + 16) + (2 * a + b + 16))) + (6 + 6) by ring]
      refine pw_mul hP1 (by positivity) ?_ (pw_mul hP1 (inv_pos.mpr hε0).le hεi hεi)
      refine pw_mul hP1 (by norm_num) ?_ (pw_mul hP1 hL0.le hLP hLP)
      calc (8 : ℝ) ≤ 4 * 4 := by norm_num
        _ ≤ P * P := mul_le_mul hP4 hP4 (by norm_num) (by linarith)
        _ = P ^ 2 := by ring
    have hlog : Real.log (2 * (N * N) * (D : ℝ) / δ') ≤ P ^ 7 := by
      have hx0 : 0 < 2 * (N * N) * (D : ℝ) := by positivity
      rw [div_eq_mul_one_div, Real.log_mul hx0.ne' (by positivity)]
      have e1 : Real.log (2 * (N * N) * (D : ℝ)) ≤ 2 * (N * N) * (D : ℝ) := by
        have := Real.log_le_sub_one_of_pos hx0; linarith
      have e2 : 2 * (N * N) * (D : ℝ) ≤ P ^ 6 := by
        rw [show 6 = (1 + (2 + 2)) + 1 by ring]
        refine pw_mul hP1 (by positivity) ?_ (pw_one hP1 hS.hD)
        exact pw_mul hP1 (by norm_num) (pw_one hP1 hP2) (pw_mul hP1 (by positivity) hNP hNP)
      have e3 : Real.log (1 / δ') ≤ P ^ 6 := pw_mono hP1 (pw_one hP1 hS.hδ) (by norm_num)
      exact pw_add hP2 (e1.trans e2) e3
    have hprod : 8 * (L * L) / (ε * ε) * Real.log (2 * (N * N) * (D : ℝ) / δ') ≤
        P ^ (4 * a + 2 * b + 53) := by
      rw [show 4 * a + 2 * b + 53 = (4 * a + 2 * b + 46) + 7 by ring]
      exact pw_mul hP1 (by positivity) hQ hlog
    have hc : (iNs Γ cE d k D τ ξ δ' : ℝ) < P ^ (4 * a + 2 * b + 53) + 1 := by
      have e0 : (0 : ℝ) ≤ P ^ (4 * a + 2 * b + 53) := by positivity
      calc (iNs Γ cE d k D τ ξ δ' : ℝ) ≤ (⌈P ^ (4 * a + 2 * b + 53)⌉₊ : ℝ) := by
            unfold iNs
            rw [hLdef, hεdef, hNdef]
            exact_mod_cast Nat.ceil_mono hprod
        _ < P ^ (4 * a + 2 * b + 53) + 1 := Nat.ceil_lt_add_one e0
    have h1 : (1 : ℝ) ≤ P ^ (4 * a + 2 * b + 53) := one_le_pow₀ hP1
    have h2 := mul_le_mul_of_nonneg_left hP2 (le_trans zero_le_one h1)
    rw [pow_succ]
    linarith
  · -- the Jacobi count
    have hy0 : 0 < N * L / ε := by positivity
    have hy : N * L / ε ≤ P ^ (2 * a + b + 24) := by
      rw [div_eq_mul_inv, show 2 * a + b + 24 = (2 + (2 * a + b + 16)) + 6 by ring]
      exact pw_mul hP1 (by positivity) (pw_mul hP1 (by positivity) hNP hLP) hεi
    have hlog : Real.log (N * L / ε) ≤ P ^ (2 * a + b + 24) := by
      have := Real.log_le_sub_one_of_pos hy0; linarith
    have hprod : N * N * Real.log (N * L / ε) ≤ P ^ (2 * a + b + 28) := by
      rw [show 2 * a + b + 28 = (2 + 2) + (2 * a + b + 24) by ring]
      exact pw_mul hP1 (by positivity) (pw_mul hP1 (by positivity) hNP hNP) hlog
    have hc : (itJ Γ cE d k D τ ξ : ℝ) < P ^ (2 * a + b + 28) + 1 := by
      have e0 : (0 : ℝ) ≤ P ^ (2 * a + b + 28) := by positivity
      calc (itJ Γ cE d k D τ ξ : ℝ) ≤ (⌈P ^ (2 * a + b + 28)⌉₊ : ℝ) := by
            unfold itJ
            rw [hLdef, hεdef, hNdef]
            exact_mod_cast Nat.ceil_mono hprod
        _ < P ^ (2 * a + b + 28) + 1 := Nat.ceil_lt_add_one e0
    have h1 : (1 : ℝ) ≤ P ^ (2 * a + b + 28) := one_le_pow₀ hP1
    have h2 : P ^ (2 * a + b + 28) + 1 ≤ P ^ (2 * a + b + 29) := by
      have h3 := mul_le_mul_of_nonneg_left hP2 (le_trans zero_le_one h1)
      rw [show P ^ (2 * a + b + 29) = P ^ (2 * a + b + 28) * P from pow_succ P _]; linarith
    exact pw_mono hP1 (by linarith) (by omega)

end counts

end P41
end GaussMixGated.ExactReal

end

/-! ## Part `P41_Mach` -/

section

/-!
# The machine part of Proposition 4.1

Runs of `Pc` and `Ev`: halting within a power of `P`, the output description, its length.
-/

open MeasureTheory

namespace GaussMixGated.ExactReal
namespace P41

open Stmt

theorem ite_le_of {c : Prop} [Decidable c] {a b M : ℕ} (h1 : c → a ≤ M) (h2 : ¬c → b ≤ M) :
    (if c then a else b) ≤ M := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

theorem bnd_le_sq {B b0 k D : ℕ} (hB : BndOK B b0 k D) (p : ℕ) : bnd B b0 k D p ≤ B * B := by
  have e : ∀ x, x ≤ B → x ≤ B * B := fun x hx => hx.trans hB.sq
  have h1 := hB.hk; have h2 := hB.hb0; have h3 := hB.hD; have h4 := hB.hN; have h5 := hB.hF
  have h6 := hB.h3D
  unfold bnd
  repeat' (first | apply ite_le_of | intro _)
  all_goals first | exact le_rfl | exact e _ (by omega)

theorem flatMap_single {α β : Type*} (f : α → β) :
    ∀ l : List α, l.flatMap (fun a => [f a]) = l.map f
  | [] => rfl
  | a :: l => by simp [List.flatMap_cons, flatMap_single f l]

theorem desc_eq (s : State) :
    desc s = (List.range (descLen s)).map (fun i : ℕ => s.mem (i : ℤ)) := by
  unfold desc
  simp only [List.bind_eq_flatMap, List.pure_def]
  rw [flatMap_single, List.map_map]
  rfl

/-! ### Facts on the produced description -/

theorem iCells_init (p : SPrm) : ∀ z < p.D * (1 + p.k * (p.k * p.d)), iCells p z = 0 := by
  intro z hz; unfold iCells; rw [if_pos (by exact hz)]

theorem descOut_facts (p : SPrm) (E : Env) (sg : ℝ) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k) :
    (∀ j < iF p.d p.k p.D, (descOut p E sg).getD j 0 ≠ -5) ∧
    (descOut p E sg).getD (iF p.d p.k p.D) 0 = -5 ∧
    (descOut p E sg).getD (iF p.d p.k p.D + 1) 0 = p.k ∧
    (descOut p E sg).getD (iF p.d p.k p.D + 2) 0 = p.D ∧
    (descOut p E sg).getD (iF p.d p.k p.D + 3) 0 = p.s2 ∧
    (descOut p E sg).getD (iF p.d p.k p.D + 4) 0 = p.T ∧
    ∀ l ≤ p.D, gRows (fun z : ℕ => (descOut p E sg).getD z 0) p.k (p.k * p.d) l ≤ p.k := by
  have hN0 : 0 < p.k * p.d := Nat.mul_pos (by omega) (by omega)
  have hF : ∀ j, iF p.d p.k p.D ≤ j → j < iF p.d p.k p.D + 5 →
      (descOut p E sg).getD j 0 = iCells p j := by
    intro j h1 h2
    rw [descOut_getD, if_pos h2, descM_high p E sg (iCells p) hN0 p.D j h1]
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, fun l hl => ?_⟩
  · rw [descOut_getD, if_pos (by omega)]
    exact descM_ne_neg5 p E sg (iCells p) hN0 (iCells_init p) j hj
  · rw [hF _ le_rfl (by omega)]; unfold iCells; simp
  · rw [hF _ (by omega) (by omega)]; unfold iCells; simp
  · rw [hF _ (by omega) (by omega)]; unfold iCells; simp
  · rw [hF _ (by omega) (by omega)]; unfold iCells; simp
  · rw [hF _ (by omega) (by omega)]; unfold iCells; simp
  · rw [gRows_congr (cellR' := descM p E sg (iCells p) p.D) (H := p.D) (fun z hz => by
      rw [descOut_getD, if_pos (by simp only [iF] at *; omega)]) l hl]
    exact descM_rows p E sg (iCells p) hN0 hk1 (iCells_init p) p.D le_rfl l (by omega) hl

/-! ### The run of `Pc` -/

theorem pc_run (E : Env) (Γ cE : ℚ) (d k D : ℕ) (v τ ξ δ' : ℝ) (B cO : ℕ)
    (hE : (E.chan 0).cost + (E.chan 0).outDim ≤ cO)
    (hd1 : 1 ≤ d) (hk1 : 1 ≤ k) (hD1 : 1 ≤ D)
    (hout : d ≤ (E.chan 0).outDim) (hin : (E.chan 0).inDim = 0)
    (hB : BndOK B d k D) (hn : iNs Γ cE d k D τ ξ δ' ≤ B) (htJ : itJ Γ cE d k D τ ξ ≤ B) :
    HaltsWithin (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')
        (((B * B + 64 + cO + (pcHS Γ cE).maxLit) ^ (pcHS Γ cE).hdeg + 1 : ℕ) : ℝ) ∧
      (final (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')).ptrs 0 =
        ((iF d k D + 5 : ℕ) : ℤ) ∧
      desc (final (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')) =
        descOut (pcPrm Γ cE d k D v τ ξ δ') E (Real.sqrt (3 * (D : ℝ) * v)) := by
  obtain ⟨hag, hh⟩ := HS.program_run E (pcHS Γ cE) (pcHS_ok Γ cE) (pcHS_need Γ cE)
    (compressionStart d k D v τ ξ δ') rfl
  obtain ⟨hf0, hfm⟩ := pcHS_den E Γ cE d k D v τ ξ δ' hd1 hk1 hD1 hout hin
  have hsafe := pcHS_safe E Γ cE d k D v τ ξ δ' B cO hE hd1 hk1 hD1 hout hin hB hn htJ
  have hcost := HS.cost_le_cb E (bnd B d k D) cO (pcHS Γ cE) _ hsafe
  have hX : (pcHS Γ cE).cb (bnd B d k D) cO ≤
      (B * B + 64 + cO + (pcHS Γ cE).maxLit) ^ (pcHS Γ cE).hdeg :=
    HS.cb_le_pow (by omega) (fun p => (bnd_le_sq hB p).trans (by omega)) (by omega) _ (by omega)
  have hw0 : (compressionStart d k D v τ ξ δ').work = 0 := rfl
  refine ⟨haltsWithin_mono hh ?_, ?_, ?_⟩
  · rw [hw0, zero_add]
    exact_mod_cast Nat.add_le_add_right (hcost.trans hX) 1
  · rw [hag.ptrs 0 (by norm_num), hf0]
  · have hlen : descLen (final (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')) =
        iF d k D + 5 := by
      unfold descLen; rw [hag.ptrs 0 (by norm_num), hf0, Int.toNat_natCast]
    rw [desc_eq, hlen]
    unfold descOut
    refine List.map_congr_left (fun z hz => ?_)
    rw [List.mem_range] at hz
    rw [hag.mem, hfm z hz]
    rfl

/-! ### The run of `Ev` -/

theorem ev_run (desc : List ℝ) (d : ℕ) (A : Fin d → ℝ) (g : ℕ → ℝ) (F k D : ℕ) (s2 T : ℝ)
    (hF : ∀ j < F, desc.getD j 0 ≠ -5) (hFm : desc.getD F 0 = -5)
    (hk : desc.getD (F + 1) 0 = k) (hD : desc.getD (F + 2) 0 = D)
    (hs2 : desc.getD (F + 3) 0 = s2) (hT : desc.getD (F + 4) 0 = T) (hD1 : 1 ≤ D)
    (hrows : ∀ l ≤ D, gRows (fun z : ℕ => desc.getD z 0) k (k * d) l ≤ k)
    (B : ℕ) (hB : BndOK B (d + D) k D) (hFB : F ≤ B) :
    HaltsWithin evProg (samplerEnv g) (historyStart desc A)
      ((7 * F + 6 + (B * B + 64 + evHS.maxLit) ^ evHS.hdeg : ℕ) : ℝ) := by
  obtain ⟨_, w, hw, hweq⟩ := evProg_run desc d A g F k D s2 T hF hFm hk hD hs2 hT hD1 hrows
  refine haltsWithin_mono hw ?_
  rw [hweq]
  set E := samplerEnv g with hE
  set σ := historyStart desc A with hσ
  have hcells : ∀ z : ℕ, σ.mem z = desc.getD z 0 := by
    intro z
    simp only [hσ, historyStart, initState, withPoint, listMem]
    rw [dif_neg (by omega), if_pos (by positivity), Int.toNat_natCast]
  set σS := bump (scanSt σ F) 1 with hσS
  have hSm : σS.mem = σ.mem := rfl
  have hSp : σS.ptrs = Function.update σ.ptrs pq F := rfl
  have hSc : ∀ z : ℕ, σS.mem z = desc.getD z 0 := fun z => by rw [hSm]; exact hcells z
  have hp0 : ∀ q, q ≠ 0 → σ.ptrs q = 0 := by
    intro q hq
    simp only [hσ, historyStart, initState, listPtrs]
    rw [List.getD_eq_default _ _ (by simp; omega)]
  have hpd : σ.ptrs pd = d := by simp [hσ, historyStart, initState, listPtrs, pd]
  have hPB : PBnd (bnd B (d + D) k D) σS := by
    intro q
    rw [hSp]
    rcases eq_or_ne q pq with rfl | hq
    · simp only [Function.update_self, Int.toNat_natCast, pq, bnd]
      norm_num; omega
    · rw [Function.update_of_ne hq]
      rcases eq_or_ne q 0 with rfl | hq0
      · rw [show (0 : ℕ) = pd from rfl, hpd, Int.toNat_natCast, show pd = 0 from rfl, bnd_0]; omega
      · rw [hp0 q hq0]; simp
  have hsafe := evHS_safe E σS d k D F s2 T (fun i => if h : i < d then A ⟨i, h⟩ else 0) B 0
    (by simp [hE, samplerEnv, Env.chan, Channel.silent]) hB hPB
    (by rw [hSp]; simp) (by rw [hSp, Function.update_of_ne (by decide)]; exact hpd)
    (by rw [hSc]; exact hk) (by rw [hSc]; exact hD) (by rw [hSc]; exact hs2) (by rw [hSc]; exact hT)
    (by
      intro i hi
      rw [hSm]
      simp only [hσ, historyStart, initState, withPoint]
      rw [dif_pos (by constructor <;> omega)]
      simp only [hi, dif_pos]
      congr 2
      omega)
    (by rw [hSp, Function.update_of_ne (by decide)]; exact hp0 _ (by decide))
    (by rw [hSp, Function.update_of_ne (by decide)]; exact hp0 _ (by decide))
    (by rw [hSp, Function.update_of_ne (by decide)]; exact hp0 _ (by decide))
    hD1 (by
      have : (fun z : ℕ => σS.mem z) = fun z : ℕ => desc.getD z 0 := funext hSc
      rw [this]; exact hrows)
  have hcost := HS.cost_le_cb E (bnd B (d + D) k D) 0 evHS σS hsafe
  have hX : evHS.cb (bnd B (d + D) k D) 0 ≤ (B * B + 64 + evHS.maxLit) ^ evHS.hdeg :=
    HS.cb_le_pow (by omega) (fun p => (bnd_le_sq hB p).trans (by omega)) (by omega) _ (by omega)
  have := hcost.trans hX
  exact_mod_cast Nat.add_le_add_left this _

/-! ### Size bounds for the pointer bound `B` -/

theorem S_facts (d k D : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    d + k + D ≤ (d + k + D) ^ 4 ∧ 1 ≤ (d + k + D) ^ 4 ∧ k * d ≤ (d + k + D) ^ 4 ∧
    3 * D * d ≤ 3 * (d + k + D) ^ 4 ∧ D * (1 + k * (k * d)) ≤ 2 * (d + k + D) ^ 4 ∧
    k * (d + D) ≤ (d + k + D) ^ 4 ∧ 3 * D * (d + D) ≤ 3 * (d + k + D) ^ 4 ∧
    D * (1 + k * (k * (d + D))) ≤ 2 * (d + k + D) ^ 4 := by
  obtain ⟨S, hS⟩ : ∃ S, d + k + D = S := ⟨_, rfl⟩
  rw [hS]
  have hS1 : 1 ≤ S := by omega
  have hSS : S * S ≤ S ^ 4 := by
    calc S * S = S ^ 2 := by ring
      _ ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by norm_num)
  have hS4 : S ≤ S ^ 4 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by norm_num)
  have h1 : k * d ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h2 : D * d ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h4 : k * (d + D) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h5 : D * (d + D) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h3 : D * (k * (k * d)) ≤ S ^ 4 := by
    calc D * (k * (k * d)) ≤ S * (S * (S * S)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = S ^ 4 := by ring
  have h3' : D * (k * (k * (d + D))) ≤ S ^ 4 := by
    calc D * (k * (k * (d + D))) ≤ S * (S * (S * S)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = S ^ 4 := by ring
  have e1 : 3 * D * d = 3 * (D * d) := by ring
  have e2 : D * (1 + k * (k * d)) = D + D * (k * (k * d)) := by ring
  have e3 : 3 * D * (d + D) = 3 * (D * (d + D)) := by ring
  have e4 : D * (1 + k * (k * (d + D))) = D + D * (k * (k * (d + D))) := by ring
  refine ⟨hS4, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem bndOK_pc (d k D n t : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    BndOK (n + t + 16 * (d + k + D) ^ 4) d k D := by
  obtain ⟨f1, f2, f3, f4, f5, -, -, -⟩ := S_facts d k D hd hk hD
  exact ⟨hk, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem bndOK_ev (d k D : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D) :
    BndOK (16 * (d + k + D) ^ 4) (d + D) k D ∧ iF d k D ≤ 16 * (d + k + D) ^ 4 := by
  obtain ⟨f1, f2, -, -, f5, f6, f7, f8⟩ := S_facts d k D hd hk hD
  exact ⟨⟨hk, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    by simp only [iF]; omega⟩

/-! ### Real bounds -/

theorem two_pow_le {P : ℝ} (hP : 1 ≤ P) {m C : ℕ} (hm : m ≤ C) (hC : 2 ≤ C) :
    2 * P ^ m ≤ C * P ^ C := by
  have h1 : P ^ m ≤ P ^ C := pow_le_pow_right₀ hP hm
  have h2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
  have h3 : (0 : ℝ) ≤ P ^ C := by positivity
  nlinarith

theorem natpow_le {P : ℝ} (hP : 1 ≤ P) {X K : ℕ} (hX : (X : ℝ) ≤ P ^ K) (h : ℕ) :
    ((X ^ h + 1 : ℕ) : ℝ) ≤ 2 * P ^ (K * h) := by
  push_cast
  have h1 : (X : ℝ) ^ h ≤ (P ^ K) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) hX h
  rw [← pow_mul] at h1
  have h2 : (1 : ℝ) ≤ P ^ (K * h) := one_le_pow₀ hP
  linarith

theorem S_real {P : ℝ} {d k D : ℕ} {τ ξ δ' : ℝ} (hS : SzOK P d k D τ ξ δ') :
    ((16 * (d + k + D) ^ 4 : ℕ) : ℝ) ≤ P ^ 10 := by
  have hP4 := hS.h4
  have hP1 : 1 ≤ P := by linarith
  have hs : ((d + k + D : ℕ) : ℝ) ≤ P ^ 2 := by
    push_cast
    have := hS.hd; have := hS.hk; have := hS.hD
    nlinarith
  have h4 : ((d + k + D : ℕ) : ℝ) ^ 4 ≤ (P ^ 2) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs 4
  have h16 : (16 : ℝ) ≤ P ^ 2 := by
    have : (4 : ℝ) * 4 ≤ P * P := mul_le_mul hP4 hP4 (by norm_num) (by linarith)
    rw [sq]; linarith
  have h5 : 16 * ((d + k + D : ℕ) : ℝ) ^ 4 ≤ P ^ 2 * (P ^ 2) ^ 4 :=
    mul_le_mul h16 h4 (by positivity) (by positivity)
  calc ((16 * (d + k + D) ^ 4 : ℕ) : ℝ) = 16 * ((d + k + D : ℕ) : ℝ) ^ 4 := by push_cast; ring
    _ ≤ P ^ 2 * (P ^ 2) ^ 4 := h5
    _ = P ^ 10 := by ring

/-! ### The machine part, with a single constant -/

theorem machine_part (Γ cE : ℚ) (a b : ℕ) (ha : Real.log (Γ : ℝ) ≤ a)
    (hb : Real.log (cE : ℝ) ≤ b) :
    ∃ C : ℕ, ∀ (d k D : ℕ), 1 ≤ d → 1 ≤ k → 1 ≤ D → ∀ (v τ ξ δ' : ℝ), 0 < τ → 0 < ξ → 0 < δ' →
      δ' < 1 → ∀ (c₀ : ℕ) (E : Env), (E.chan 0).cost = 0 → (E.chan 0).outDim = 2 * d →
      (E.chan 0).inDim = 0 →
      HaltsWithin (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')
          (C * szP d k D τ ξ δ' c₀ ^ C) ∧
        0 ≤ (final (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')).ptrs 0 ∧
        (descLen (final (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')) : ℝ) ≤
          C * szP d k D τ ξ δ' c₀ ^ C ∧
        desc (final (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')) =
          descOut (pcPrm Γ cE d k D v τ ξ δ') E (Real.sqrt (3 * (D : ℝ) * v)) ∧
        ∀ (A : Fin d → ℝ) (g' : ℕ → ℝ),
          HaltsWithin evProg (samplerEnv g')
            (historyStart (desc (final (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ'))) A)
            (C * szP d k D τ ξ δ' c₀ ^ C) := by
  set M := 4 * a + 2 * b + 54 with hM
  set MLc := (pcHS Γ cE).maxLit
  set hc := (pcHS Γ cE).hdeg
  set MLe := evHS.maxLit
  set he := evHS.hdeg
  set Kc := 2 * M + 4 + MLc + 3 with hKc
  set Ke := 22 + MLe with hKe
  refine ⟨2 + Kc * hc + Ke * he + M + 14, ?_⟩
  intro d k D hd hk hD v τ ξ δ' hτ hξ hδ0 hδ1 c₀ E hcost hout hin
  set P := szP d k D τ ξ δ' c₀ with hPdef
  have hS := szOK_of d k D τ ξ δ' c₀ hd hk hD hτ hξ hδ0 hδ1
  have hP4 := hS.h4
  have hP1 : 1 ≤ P := by linarith
  have hP2 : 2 ≤ P := by linarith
  obtain ⟨hn, ht⟩ := counts_le Γ cE a b ha hb hS hd hk hD hτ hξ hδ0
  -- the run of `Pc`
  set B := iNs Γ cE d k D τ ξ δ' + itJ Γ cE d k D τ ξ + 16 * (d + k + D) ^ 4 with hBdef
  have hBok := bndOK_pc d k D (iNs Γ cE d k D τ ξ δ') (itJ Γ cE d k D τ ξ) hd hk hD
  have hS16 := S_real hS
  have hBr : (B : ℝ) ≤ P ^ (M + 2) := by
    rw [hBdef]; push_cast
    have e1 := pw_add hP2 hn ht
    have e2 : ((16 * (d + k + D) ^ 4 : ℕ) : ℝ) ≤ P ^ (M + 1) := pw_mono hP1 hS16 (by omega)
    push_cast at e2
    exact pw_add hP2 e1 e2
  have hXr : ((B * B + 64 + (0 + 2 * d) + MLc : ℕ) : ℝ) ≤ P ^ Kc := by
    push_cast
    have e1 : (B : ℝ) * B ≤ P ^ (2 * M + 4 + MLc) :=
      pw_mono hP1 (pw_mul hP1 (Nat.cast_nonneg _) hBr hBr) (by omega)
    have e2 : (64 : ℝ) ≤ P ^ (2 * M + 4 + MLc) := by
      have : (64 : ℝ) ≤ P ^ 3 := by
        calc (64 : ℝ) = 4 ^ 3 := by norm_num
          _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP4 3
      exact pw_mono hP1 this (by omega)
    have e3 : (0 : ℝ) + 2 * d ≤ P ^ (2 * M + 4 + MLc + 1) := by
      have : (0 : ℝ) + 2 * d ≤ P ^ 2 := by
        have h1 : (2 : ℝ) * d ≤ P * P := mul_le_mul hP2 hS.hd (Nat.cast_nonneg _) (by linarith)
        rw [sq]; linarith
      exact pw_mono hP1 this (by omega)
    have e4 : (MLc : ℝ) ≤ P ^ (2 * M + 4 + MLc + 2) :=
      pw_mono hP1 (pw_const hP4 MLc le_rfl) (by omega)
    exact pw_add hP2 (pw_add hP2 (pw_add hP2 e1 e2) e3) e4
  have hcO : (E.chan 0).cost + (E.chan 0).outDim ≤ 0 + 2 * d := by omega
  obtain ⟨hrun, hp0, hdesc⟩ := pc_run E Γ cE d k D v τ ξ δ' B (0 + 2 * d) hcO hd hk hD (by omega) hin
    hBok (by omega) (by omega)
  have hW := natpow_le hP1 hXr hc
  refine ⟨haltsWithin_mono hrun (hW.trans (two_pow_le hP1 (by omega) (by omega))), ?_, ?_, hdesc, ?_⟩
  · rw [hp0]; positivity
  · have : descLen (final (pcHS Γ cE).program E (compressionStart d k D v τ ξ δ')) = iF d k D + 5 := by
      unfold descLen; rw [hp0, Int.toNat_natCast]
    rw [this]
    have e1 : ((iF d k D + 5 : ℕ) : ℝ) ≤ B := by
      have := hBok.hF; exact_mod_cast (by simp only [iF]; omega)
    have e2 : (B : ℝ) ≤ 2 * P ^ (M + 2) := by
      have : (0 : ℝ) ≤ P ^ (M + 2) := by positivity
      linarith
    exact e1.trans (e2.trans (two_pow_le hP1 (by omega) (by omega)))
  · intro A g'
    rw [hdesc]
    set p := pcPrm Γ cE d k D v τ ξ δ'
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := descOut_facts p E (Real.sqrt (3 * (D : ℝ) * v)) hd hk
    obtain ⟨hBe, hFe⟩ := bndOK_ev d k D hd hk hD
    have hev := ev_run (descOut p E (Real.sqrt (3 * (D : ℝ) * v))) d A g' (iF d k D) k D p.s2 p.T
      f1 f2 f3 f4 f5 f6 hD f7 (16 * (d + k + D) ^ 4) hBe hFe
    refine haltsWithin_mono hev ?_
    have hXe : (((16 * (d + k + D) ^ 4) * (16 * (d + k + D) ^ 4) + 64 + MLe : ℕ) : ℝ) ≤ P ^ Ke := by
      push_cast
      push_cast at hS16
      have e1 : ((16 : ℝ) * ((d : ℝ) + k + D) ^ 4) * (16 * ((d : ℝ) + k + D) ^ 4) ≤ P ^ (20 + MLe) :=
        pw_mono hP1 (pw_mul hP1 (by positivity) hS16 hS16) (by omega)
      have e2 : (64 : ℝ) ≤ P ^ (20 + MLe) := by
        have : (64 : ℝ) ≤ P ^ 3 := by
          calc (64 : ℝ) = 4 ^ 3 := by norm_num
            _ ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP4 3
        exact pw_mono hP1 this (by omega)
      have e3 : (MLe : ℝ) ≤ P ^ (20 + MLe + 1) := pw_mono hP1 (pw_const hP4 MLe le_rfl) (by omega)
      exact pw_add hP2 (pw_add hP2 e1 e2) e3
    have hpow : (((16 * (d + k + D) ^ 4) * (16 * (d + k + D) ^ 4) + 64 + MLe) ^ he : ℕ) ≤
        P ^ (Ke * he) := by
      push_cast
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hXe he
      push_cast at h1
      rw [← pow_mul] at h1
      exact h1
    have hF7 : ((7 * iF d k D + 6 : ℕ) : ℝ) ≤ P ^ 12 := by
      have h1 : 7 * iF d k D + 6 ≤ 13 * (16 * (d + k + D) ^ 4) := by
        have := (S_facts d k D hd hk hD).2.1; omega
      have h2 : ((7 * iF d k D + 6 : ℕ) : ℝ) ≤ 13 * ((16 * (d + k + D) ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h13 : (13 : ℝ) ≤ P ^ 2 := by
        have : (4 : ℝ) * 4 ≤ P * P := mul_le_mul hP4 hP4 (by norm_num) (by linarith)
        rw [sq]; linarith
      have h3 : 13 * ((16 * (d + k + D) ^ 4 : ℕ) : ℝ) ≤ P ^ 2 * P ^ 10 :=
        mul_le_mul h13 hS16 (Nat.cast_nonneg _) (by positivity)
      have h4 : (P ^ 2 * P ^ 10 : ℝ) = P ^ 12 := by ring
      linarith
    have hsum : ((7 * iF d k D + 6 + ((16 * (d + k + D) ^ 4) * (16 * (d + k + D) ^ 4) + 64 + MLe) ^ he
        : ℕ) : ℝ) ≤ 2 * P ^ (12 + Ke * he) := by
      have e1 : ((7 * iF d k D + 6 : ℕ) : ℝ) ≤ P ^ (12 + Ke * he) := pw_mono hP1 hF7 (by omega)
      have e2 : ((((16 * (d + k + D) ^ 4) * (16 * (d + k + D) ^ 4) + 64 + MLe) ^ he : ℕ) : ℝ) ≤
          P ^ (12 + Ke * he) := pw_mono hP1 hpow (by omega)
      have : ((7 * iF d k D + 6 + ((16 * (d + k + D) ^ 4) * (16 * (d + k + D) ^ 4) + 64 + MLe) ^ he
          : ℕ) : ℝ) = ((7 * iF d k D + 6 : ℕ) : ℝ) +
            ((((16 * (d + k + D) ^ 4) * (16 * (d + k + D) ^ 4) + 64 + MLe) ^ he : ℕ) : ℝ) := by
        push_cast; ring
      rw [this]; linarith
    exact hsum.trans (two_pow_le hP1 (by omega) (by omega))

end P41
end GaussMixGated.ExactReal

end

/-! ## Part `P41_Det` -/

section

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS

/-! # The deterministic half of Proposition 4.1 for the concrete programs -/

/-- The gate growth constant `Γ = 1 + 6c` (with `c ≥ C₀`). -/
def gamC (c : ℕ) : ℚ := 1 + 6 * c

/-- The inverse-moment constant `c_E`. -/
def cEC : ℚ := 162755

/-- The construction program. -/
def PcProg (c : ℕ) : Program := (pcHS (gamC c) cEC).program

theorem compressionEnv_chan0 {s d : ℕ} (v : ℝ) (u : Fin s → Fin d → ℝ) {Ω₀ : Type*}
    (H₀ : (Fin d → ℝ) → Ω₀ → Prop) (c₀ : ℕ) (ω₀ : ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ))
    (ω₁ : ℕ → Ω₀) (g : ℕ → ℝ) :
    (compressionEnv v u H₀ c₀ ω₀ ω₁ g).chan 0 = viewChannel v u ω₀ := rfl

theorem PcProg_admissible (c : ℕ) : Admissible (PcProg c) := program_admissible _

theorem log_gamC_le (c : ℕ) : Real.log ((gamC c : ℚ) : ℝ) ≤ ((1 + 6 * c : ℕ) : ℝ) := by
  have h1 : ((gamC c : ℚ) : ℝ) = 1 + 6 * (c : ℝ) := by simp [gamC]
  have h2 : (0 : ℝ) < 1 + 6 * (c : ℝ) := by positivity
  rw [h1]
  have := Real.log_le_sub_one_of_pos h2
  push_cast; linarith

theorem log_cEC_le : Real.log ((cEC : ℚ) : ℝ) ≤ ((162755 : ℕ) : ℝ) := by
  have h1 : ((cEC : ℚ) : ℝ) = 162755 := by simp [cEC]
  rw [h1]
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 162755 by norm_num)
  push_cast; linarith

/-- The construction's output equals the description model. -/
theorem PcProg_desc (c d k D : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D) (v τ ξ δ' : ℝ)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hδ0 : 0 < δ') (hδ1 : δ' < 1) (E : Env)
    (hcost : (E.chan 0).cost = 0) (hout : (E.chan 0).outDim = 2 * d) (hin : (E.chan 0).inDim = 0) :
    desc (final (PcProg c) E (compressionStart d k D v τ ξ δ')) =
      descOut (pcPrm (gamC c) cEC d k D v τ ξ δ') E (Real.sqrt (3 * (D : ℝ) * v)) := by
  obtain ⟨C, hC⟩ := machine_part (gamC c) cEC (1 + 6 * c) 162755 (log_gamC_le c) log_cEC_le
  exact (hC d k D hd hk hD v τ ξ δ' hτ hξ hδ0 hδ1 0 E hcost hout hin).2.2.2.1

theorem det_part (c : ℕ) :
    ∃ C : ℕ, ∀ (d k D : ℕ), 1 ≤ d → 1 ≤ k → 1 ≤ D →
    ∀ (v τ ξ δ' : ℝ), 0 < τ → 0 < ξ → 0 < δ' → δ' < 1 →
    ∀ (s : ℕ) (u : Fin s → Fin d → ℝ) (Ω₀ : Type) (H₀ : (Fin d → ℝ) → Ω₀ → Prop) (c₀ : ℕ)
      (ω₀ : ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) (ω₁ : ℕ → Ω₀) (g : ℕ → ℝ),
      HaltsWithin (PcProg c) (compressionEnv v u H₀ c₀ ω₀ ω₁ g) (compressionStart d k D v τ ξ δ')
          (C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C) ∧
        0 ≤ (final (PcProg c) (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
          (compressionStart d k D v τ ξ δ')).ptrs 0 ∧
        (descLen (final (PcProg c) (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ')) : ℝ) ≤
          C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C ∧
        (∀ h, 1 ≤ h → h ≤ D →
          IsCoisometryStage (desc (final (PcProg c) (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ'))) d k h) ∧
        (∀ h, 1 ≤ h → h ≤ D → ∀ x : Fin d → ℝ,
          0 ≤ compressionResidual (desc (final (PcProg c) (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ'))) d k x h) ∧
        (∀ (A : Fin d → ℝ) (g' : ℕ → ℝ),
          HaltsWithin evProg (samplerEnv g')
            (historyStart (desc (final (PcProg c) (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
              (compressionStart d k D v τ ξ δ'))) A)
            (C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C)) := by
  obtain ⟨C, hC⟩ := machine_part (gamC c) cEC (1 + 6 * c) 162755 (log_gamC_le c) log_cEC_le
  refine ⟨C, ?_⟩
  intro d k D hd hk hD v τ ξ δ' hτ hξ hδ0 hδ1 s u Ω₀ H₀ c₀ ω₀ ω₁ g
  set E := compressionEnv v u H₀ c₀ ω₀ ω₁ g with hE
  have hcost : (E.chan 0).cost = 0 := by rw [hE, compressionEnv_chan0]; rfl
  have hout : (E.chan 0).outDim = 2 * d := by rw [hE, compressionEnv_chan0]; rfl
  have hin : (E.chan 0).inDim = 0 := by rw [hE, compressionEnv_chan0]; rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hC d k D hd hk hD v τ ξ δ' hτ hξ hδ0 hδ1 c₀ E hcost hout hin
  have hco : ∀ h, 1 ≤ h → h ≤ D →
      IsCoisometryStage (desc (final (PcProg c) E (compressionStart d k D v τ ξ δ'))) d k h := by
    intro h hh1 hh2
    have := descOut_coisometry (pcPrm (gamC c) cEC d k D v τ ξ δ') E
      (Real.sqrt (3 * (D : ℝ) * v)) hd hk h hh1 hh2
    unfold PcProg; rw [h4]; exact this
  refine ⟨h1, h2, h3, hco, ?_, h5⟩
  intro h hh1 hh2 x
  exact residual_nonneg _ d k h hh1 (hco h hh1 hh2) x

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Gq` -/

section

open MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Finset

/-! # Quadratic forms of the gate matrices -/

/-- Moving an outer sum inside four further sums. -/
theorem sum_comm_in4 {α β₁ β₂ β₃ β₄ : Type*} (s : Finset α) (t₁ : Finset β₁) (t₂ : Finset β₂)
    (t₃ : Finset β₃) (t₄ : Finset β₄) (f : α → β₁ → β₂ → β₃ → β₄ → ℝ) :
    ∑ x ∈ s, ∑ y₁ ∈ t₁, ∑ y₂ ∈ t₂, ∑ y₃ ∈ t₃, ∑ y₄ ∈ t₄, f x y₁ y₂ y₃ y₄ =
      ∑ y₁ ∈ t₁, ∑ y₂ ∈ t₂, ∑ y₃ ∈ t₃, ∑ y₄ ∈ t₄, ∑ x ∈ s, f x y₁ y₂ y₃ y₄ := by
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y₁ _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y₂ _ => ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y₃ _ => ?_)
  exact Finset.sum_comm

/-- The bilinear form of a matrix on the first `r` coordinates. -/
def bil (r : ℕ) (C : ℕ → ℕ → ℝ) (u u' : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range r, ∑ a' ∈ range r, u a * u' a' * C a a'

theorem bil_sum_left (r : ℕ) (C : ℕ → ℕ → ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (Y : ι → ℕ → ℝ) (u' : ℕ → ℝ) :
    bil r C (fun a => ∑ i ∈ s, f i * Y i a) u' = ∑ i ∈ s, f i * bil r C (Y i) u' := by
  unfold bil
  calc ∑ a ∈ range r, ∑ a' ∈ range r, (∑ i ∈ s, f i * Y i a) * u' a' * C a a'
      = ∑ a ∈ range r, ∑ a' ∈ range r, ∑ i ∈ s, f i * (Y i a * u' a' * C a a') := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ s, ∑ a ∈ range r, ∑ a' ∈ range r, f i * (Y i a * u' a' * C a a') := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ i ∈ s, f i * ∑ a ∈ range r, ∑ a' ∈ range r, Y i a * u' a' * C a a' := by
        simp_rw [Finset.mul_sum]

theorem bil_sum_right (r : ℕ) (C : ℕ → ℕ → ℝ) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (u : ℕ → ℝ) (Y : ι → ℕ → ℝ) :
    bil r C u (fun a => ∑ i ∈ s, f i * Y i a) = ∑ i ∈ s, f i * bil r C u (Y i) := by
  unfold bil
  calc ∑ a ∈ range r, ∑ a' ∈ range r, u a * (∑ i ∈ s, f i * Y i a') * C a a'
      = ∑ a ∈ range r, ∑ a' ∈ range r, ∑ i ∈ s, f i * (u a * Y i a' * C a a') := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ s, ∑ a ∈ range r, ∑ a' ∈ range r, f i * (u a * Y i a' * C a a') := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ i ∈ s, f i * ∑ a ∈ range r, ∑ a' ∈ range r, u a * Y i a' * C a a' := by
        simp_rw [Finset.mul_sum]

/-- The entry `U_{l+1}[a][b]` of the description (block `l`). -/
def gU (cellR : ℕ → ℝ) (k N l a b : ℕ) : ℝ := cellR (l * (1 + k * N) + 1 + a * N + b)

/-- `Y_i(w)_c = Σ_a w_a U_{l+1}[a][c d + i]` (the `i`-th slice of `U_{l+1}ᵀ w`). -/
def gY (cellR : ℕ → ℝ) (d k N l : ℕ) (w : ℕ → ℝ) (i : ℕ) : ℕ → ℝ :=
  fun c => ∑ a ∈ range (gRows cellR k N (l + 1)), w a * gU cellR k N l a (c * d + i)

/-- The Kronecker factor `x_l x_lᵀ + σ² I` of level `l`. -/
def gK (X : ℕ → ℝ) (d : ℕ) (s2 : ℝ) (l i i' : ℕ) : ℝ :=
  X (l * d + i) * X (l * d + i') + (if i ≤ i' then (if i' ≤ i then s2 else 0) else 0)

theorem bil_gC_succ (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l : ℕ) (w w' : ℕ → ℝ) :
    bil (gRows cellR k N (l + 1)) (gC cellR X d k N s2 (l + 1)) w w' =
      ∑ i ∈ range d, ∑ i' ∈ range d, gK X d s2 l i i' *
        bil (gRows cellR k N l) (gC cellR X d k N s2 l) (gY cellR d k N l w i)
          (gY cellR d k N l w' i') := by
  unfold bil
  simp only [gC]
  set R1 := range (gRows cellR k N (l + 1))
  set R0 := range (gRows cellR k N l)
  set C := gC cellR X d k N s2 l
  -- distribute the outer weights
  have step1 : ∀ a a', w a * w' a' * (∑ c ∈ R0, ∑ i ∈ range d, ∑ c' ∈ R0, ∑ i' ∈ range d,
      cellR (l * (1 + k * N) + 1 + a * N + (c * d + i)) *
        cellR (l * (1 + k * N) + 1 + a' * N + (c' * d + i')) * C c c' *
        (X (l * d + i) * X (l * d + i') + (if i ≤ i' then (if i' ≤ i then s2 else 0) else 0))) =
      ∑ c ∈ R0, ∑ i ∈ range d, ∑ c' ∈ R0, ∑ i' ∈ range d,
        (w a * gU cellR k N l a (c * d + i)) * (w' a' * gU cellR k N l a' (c' * d + i')) *
          C c c' * gK X d s2 l i i' := by
    intro a a'
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun i' _ => ?_
    simp only [gU, gK]
    ring
  simp_rw [step1]
  rw [Finset.sum_congr rfl fun a _ => sum_comm_in4 R1 R0 (range d) R0 (range d) _]
  rw [sum_comm_in4 R1 R0 (range d) R0 (range d) _]
  -- collect the weights into the slices
  have step2 : ∀ c i c' i', ∑ a ∈ R1, ∑ a' ∈ R1,
      (w a * gU cellR k N l a (c * d + i)) * (w' a' * gU cellR k N l a' (c' * d + i')) *
        C c c' * gK X d s2 l i i' =
      gY cellR d k N l w i c * gY cellR d k N l w' i' c' * C c c' * gK X d s2 l i i' := by
    intro c i c' i'
    simp only [gY]
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [step2]
  -- reorder the right side
  have rhs : ∑ i ∈ range d, ∑ i' ∈ range d, gK X d s2 l i i' *
      ∑ c ∈ R0, ∑ c' ∈ R0, gY cellR d k N l w i c * gY cellR d k N l w' i' c' * C c c' =
      ∑ c ∈ R0, ∑ i ∈ range d, ∑ c' ∈ R0, ∑ i' ∈ range d,
        gY cellR d k N l w i c * gY cellR d k N l w' i' c' * C c c' * gK X d s2 l i i' := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun i' _ => by ring
  rw [rhs]

/-- The quadratic form `q_l(w) = wᵀ C_l w`. -/
def gQ (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l : ℕ) (w : ℕ → ℝ) : ℝ :=
  bil (gRows cellR k N l) (gC cellR X d k N s2 l) w w

/-- `z(w)_c = Σ_i x_{l,i} Y_i(w)_c`. -/
def gZ (cellR X : ℕ → ℝ) (d k N l : ℕ) (w : ℕ → ℝ) : ℕ → ℝ :=
  fun c => ∑ i ∈ range d, X (l * d + i) * gY cellR d k N l w i c

/-- The recursion of the quadratic forms: `q_{l+1}(w) = q_l(z(w)) + σ² Σ_i q_l(Y_i(w))`. -/
theorem gQ_succ (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l : ℕ) (w : ℕ → ℝ) :
    gQ cellR X d k N s2 (l + 1) w =
      gQ cellR X d k N s2 l (gZ cellR X d k N l w) +
        s2 * ∑ i ∈ range d, gQ cellR X d k N s2 l (gY cellR d k N l w i) := by
  unfold gQ gZ
  rw [bil_gC_succ, bil_sum_left]
  simp_rw [bil_sum_right]
  simp only [gK]
  have e : ∀ i ∈ range d, ∑ i' ∈ range d,
      (X (l * d + i) * X (l * d + i') + (if i ≤ i' then (if i' ≤ i then s2 else 0) else 0)) *
        bil (gRows cellR k N l) (gC cellR X d k N s2 l) (gY cellR d k N l w i)
          (gY cellR d k N l w i') =
      X (l * d + i) * ∑ i' ∈ range d, X (l * d + i') *
        bil (gRows cellR k N l) (gC cellR X d k N s2 l) (gY cellR d k N l w i)
          (gY cellR d k N l w i') +
      s2 * bil (gRows cellR k N l) (gC cellR X d k N s2 l) (gY cellR d k N l w i)
          (gY cellR d k N l w i) := by
    intro i hi
    rw [Finset.mul_sum]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i' _ => by ring
    · rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne
        rcases lt_or_gt_of_ne hne with h | h
        · simp [show ¬ i ≤ i' from by omega]
        · simp [show ¬ i' ≤ i from by omega]
      · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.mul_sum]

theorem gQ_zero (cellR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (w : ℕ → ℝ) :
    gQ cellR X d k N s2 0 w = w 0 * w 0 := by
  simp [gQ, bil, gRows, gC]

theorem gQ_nonneg (cellR X : ℕ → ℝ) (d k N : ℕ) {s2 : ℝ} (hs2 : 0 ≤ s2) :
    ∀ l (w : ℕ → ℝ), 0 ≤ gQ cellR X d k N s2 l w := by
  intro l
  induction l with
  | zero => intro w; rw [gQ_zero]; exact mul_self_nonneg _
  | succ l ih =>
    intro w
    rw [gQ_succ]
    have h1 := ih (gZ cellR X d k N l w)
    have h2 : 0 ≤ ∑ i ∈ range d, gQ cellR X d k N s2 l (gY cellR d k N l w i) :=
      Finset.sum_nonneg fun i _ => ih _
    have := mul_nonneg hs2 h2
    linarith

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Gs` -/

section

open MeasureTheory ProbabilityTheory Complex

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # Splitting one Gaussian view into `m` independent views

`A = x + √v G` (with `G` standard) and fresh standard Gaussians `γ_{ℓ,i}` give the views
`x_{ℓ,i} = A_i + √(m v) (γ_{ℓ,i} − (1/m) Σ_{ℓ'} γ_{ℓ',i})`, which are independent `N(x_i, m v)`. -/

/-- The split views as a function of the pair index `(ℓ, i)`. -/
def splitV {d m : ℕ} (x : Fin d → ℝ) (v : ℝ) (G : Fin d → ℝ) (γ : Fin m × Fin d → ℝ) :
    Fin m × Fin d → ℝ :=
  fun q => x q.2 + Real.sqrt v * G q.2 +
    Real.sqrt (m * v) * (γ q - (∑ l : Fin m, γ (l, q.2)) / m)

theorem measurable_splitV {d m : ℕ} (x : Fin d → ℝ) (v : ℝ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin m × Fin d → ℝ) => splitV x v p.1 p.2) := by
  unfold splitV
  fun_prop

theorem sum_dev_sq {m : ℕ} (hm0 : (m : ℝ) ≠ 0) (t : Fin m → ℝ) :
    ∑ l : Fin m, (t l - (∑ l', t l') / m) ^ 2 = ∑ l : Fin m, t l ^ 2 - (∑ l', t l') ^ 2 / m := by
  set T := ∑ l' : Fin m, t l' with hT
  have e : ∀ l : Fin m, (t l - T / m) ^ 2 = t l ^ 2 - (2 * (T / m)) * t l + (T / m) ^ 2 :=
    fun l => by ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The real identity behind the split: the noise coefficients have total square `m v ‖t‖²`. -/
theorem split_sq_identity {d m : ℕ} (hm : 1 ≤ m) (v : ℝ) (hv : 0 ≤ v) (t : Fin m × Fin d → ℝ) :
    (∑ i : Fin d, (Real.sqrt v * ∑ l : Fin m, t (l, i)) ^ 2) +
      ∑ q : Fin m × Fin d, (Real.sqrt (m * v) * (t q - (∑ l : Fin m, t (l, q.2)) / m)) ^ 2 =
    (m * v) * ∑ q : Fin m × Fin d, t q ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  have hsmv : Real.sqrt (m * v) ^ 2 = m * v := Real.sq_sqrt (by positivity)
  have hL : ∀ i : Fin d, (Real.sqrt v * ∑ l : Fin m, t (l, i)) ^ 2 +
      ∑ l : Fin m, (Real.sqrt (m * v) * (t (l, i) - (∑ l' : Fin m, t (l', i)) / m)) ^ 2 =
      (m * v) * ∑ l : Fin m, t (l, i) ^ 2 := by
    intro i
    simp only [mul_pow, hsv, hsmv]
    rw [← Finset.mul_sum, sum_dev_sq hm0 (fun l => t (l, i))]
    field_simp
    ring
  calc _ = ∑ i : Fin d, ((Real.sqrt v * ∑ l : Fin m, t (l, i)) ^ 2 +
        ∑ l : Fin m, (Real.sqrt (m * v) * (t (l, i) - (∑ l' : Fin m, t (l', i)) / m)) ^ 2) := by
          rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right]
      _ = ∑ i : Fin d, (m * v) * ∑ l : Fin m, t (l, i) ^ 2 :=
          Finset.sum_congr rfl (fun i _ => hL i)
      _ = _ := by rw [← Finset.mul_sum, Fintype.sum_prod_type_right]

/-- The pairing of the views with a test vector is affine in the noise. -/
theorem split_inner {d m : ℕ} (x : Fin d → ℝ) (v : ℝ) (G : Fin d → ℝ)
    (γ : Fin m × Fin d → ℝ) (t : Fin m × Fin d → ℝ) :
    ∑ q, splitV x v G γ q * t q =
      ∑ q, t q * x q.2 + ∑ i, (Real.sqrt v * ∑ l : Fin m, t (l, i)) * G i +
        ∑ q, (Real.sqrt (m * v) * (t q - (∑ l : Fin m, t (l, q.2)) / m)) * γ q := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [splitV]
  set sg := Real.sqrt (m * v)
  set Γ := ∑ l : Fin m, γ (l, i) with hΓ
  set T := ∑ l : Fin m, t (l, i) with hT
  have h1 : ∑ l : Fin m, (x i + Real.sqrt v * G i + sg * (γ (l, i) - Γ / m)) * t (l, i) =
      x i * T + Real.sqrt v * G i * T + sg * ∑ l : Fin m, γ (l, i) * t (l, i) -
        sg * (Γ / m) * T := by
    rw [hT, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have h2 : ∑ l : Fin m, t (l, i) * x i + Real.sqrt v * T * G i +
      ∑ l : Fin m, sg * (t (l, i) - T / m) * γ (l, i) =
      x i * T + Real.sqrt v * G i * T + sg * ∑ l : Fin m, γ (l, i) * t (l, i) -
        sg * (Γ / m) * T := by
    have e1 : ∑ l : Fin m, t (l, i) * x i = x i * T := by
      rw [hT, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    have e2 : ∑ l : Fin m, sg * (t (l, i) - T / m) * γ (l, i) =
        sg * ∑ l : Fin m, γ (l, i) * t (l, i) - sg * (T / m) * Γ := by
      rw [hΓ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [e1, e2]
    ring
  rw [h1, h2]

/-- The characteristic-function computation of the split. -/
theorem splitV_law (d m : ℕ) (hm : 1 ≤ m) (v : ℝ) (hv : 0 < v) (x : Fin d → ℝ) :
    ((gaussVec d).prod (Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1))).map
      (fun p => splitV x v p.1 p.2) =
    Measure.pi (fun q : Fin m × Fin d => gaussianReal (x q.2) (Real.toNNReal (m * v))) := by
  have hmeas := measurable_splitV (m := m) x v
  have : IsProbabilityMeasure (gaussVec d) := by unfold gaussVec; infer_instance
  have : IsProbabilityMeasure
      (((gaussVec d).prod (Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1))).map
        (fun p => splitV x v p.1 p.2)) := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hmv : (0 : ℝ) ≤ m * v := by positivity
  refine (charFun_eq_pi_iff (μ := fun q : Fin m × Fin d =>
    gaussianReal (x q.2) (Real.toNNReal (m * v)))).mp ?_
  intro t
  set tf : Fin m × Fin d → ℝ := fun q => t q with htf
  set a : Fin d → ℝ := fun i => Real.sqrt v * ∑ l : Fin m, tf (l, i) with ha
  set b : Fin m × Fin d → ℝ := fun q =>
    Real.sqrt (m * v) * (tf q - (∑ l : Fin m, tf (l, q.2)) / m) with hb
  set c : ℝ := ∑ q : Fin m × Fin d, tf q * x q.2 with hc
  -- the inner product is affine in the noise
  have hinner : ∀ p : (Fin d → ℝ) × (Fin m × Fin d → ℝ),
      inner ℝ (WithLp.toLp 2 (splitV x v p.1 p.2) : PiLp 2 (fun _ : Fin m × Fin d => ℝ)) t =
        c + ∑ i : Fin d, a i * p.1 i + ∑ q : Fin m × Fin d, b q * p.2 q := by
    intro p
    rw [PiLp.inner_apply]
    have := split_inner x v p.1 p.2 tf
    convert this using 2 with q _
    simp [htf] <;> ring
  rw [Measure.map_map (by fun_prop) hmeas, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_apply]
  simp_rw [hinner]
  have hexp : ∀ p : (Fin d → ℝ) × (Fin m × Fin d → ℝ),
      cexp (((c + ∑ i : Fin d, a i * p.1 i + ∑ q : Fin m × Fin d, b q * p.2 q : ℝ) : ℂ) * I) =
        cexp ((c : ℂ) * I) * ((∏ i : Fin d, cexp ((a i : ℂ) * (p.1 i : ℂ) * I)) *
          (∏ q : Fin m × Fin d, cexp ((b q : ℂ) * (p.2 q : ℂ) * I))) := by
    intro p
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    ring
  simp_rw [hexp]
  rw [integral_const_mul]
  rw [integral_prod_mul (f := fun G : Fin d → ℝ => ∏ i : Fin d, cexp ((a i : ℂ) * (G i : ℂ) * I))
    (g := fun γ : Fin m × Fin d → ℝ => ∏ q : Fin m × Fin d, cexp ((b q : ℂ) * (γ q : ℂ) * I))]
  unfold gaussVec
  rw [integral_fintype_prod_eq_prod (f := fun i (z : ℝ) => cexp ((a i : ℂ) * (z : ℂ) * I)),
    integral_fintype_prod_eq_prod (f := fun q (z : ℝ) => cexp ((b q : ℂ) * (z : ℂ) * I))]
  have hcf : ∀ s : ℝ, ∫ z, cexp ((s : ℂ) * (z : ℂ) * I) ∂(gaussianReal 0 1) =
      cexp (-((s : ℂ) ^ 2) / 2) := by
    intro s
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp_rw [hcf]
  have hrhs : ∀ q : Fin m × Fin d,
      charFun (gaussianReal (x q.2) (Real.toNNReal (m * v))) (t q) =
        cexp ((tf q : ℂ) * (x q.2 : ℂ) * I - ((m * v : ℝ) : ℂ) * (tf q : ℂ) ^ 2 / 2) := by
    intro q
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hmv]
  simp_rw [hrhs]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_sum]
  congr 1
  have hid := split_sq_identity hm v hv.le tf
  have hidC : (∑ i : Fin d, ((a i : ℝ) : ℂ) ^ 2) + ∑ q : Fin m × Fin d, ((b q : ℝ) : ℂ) ^ 2 =
      ((m * v : ℝ) : ℂ) * ∑ q : Fin m × Fin d, ((tf q : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hid
  have hcC : ((c : ℝ) : ℂ) = ∑ q : Fin m × Fin d, ((tf q : ℝ) : ℂ) * ((x q.2 : ℝ) : ℂ) := by
    rw [hc]; push_cast; rfl
  have hR : ∑ q : Fin m × Fin d, ((tf q : ℂ) * (x q.2 : ℂ) * I -
      ((m * v : ℝ) : ℂ) * (tf q : ℂ) ^ 2 / 2) =
      (∑ q : Fin m × Fin d, (tf q : ℂ) * (x q.2 : ℂ)) * I -
        ((m * v : ℝ) : ℂ) * (∑ q : Fin m × Fin d, (tf q : ℂ) ^ 2) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  have hA : ∑ i : Fin d, -((a i : ℂ) ^ 2) / 2 = -(∑ i : Fin d, (a i : ℂ) ^ 2) / 2 := by
    rw [neg_div, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  have hB : ∑ q : Fin m × Fin d, -((b q : ℂ) ^ 2) / 2 =
      -(∑ q : Fin m × Fin d, (b q : ℂ) ^ 2) / 2 := by
    rw [neg_div, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
  rw [hR, hA, hB]
  linear_combination I * hcC + (-1 / 2 : ℂ) * hidC

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Gm` -/

section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # Gaussian moments of a view, and the law of the views -/

theorem integrable_id_gaussianReal' (m : ℝ) (v : NNReal) :
    Integrable (fun t : ℝ => t) (gaussianReal m v) :=
  (memLp_id_gaussianReal' (μ := m) (v := v) 1 ENNReal.one_ne_top).integrable le_rfl

theorem integrable_mul_self_gaussianReal (m : ℝ) (v : NNReal) :
    Integrable (fun t : ℝ => t * t) (gaussianReal m v) := by
  have := (memLp_id_gaussianReal' (μ := m) (v := v) 2 (by norm_num)).integrable_sq
  simpa [sq] using this

theorem integral_mul_self_gaussianReal (m : ℝ) (v : NNReal) :
    ∫ t, t * t ∂(gaussianReal m v) = m * m + v := by
  have hm : MemLp id 2 (gaussianReal m v) := memLp_id_gaussianReal' 2 (by norm_num)
  have h := variance_eq_sub hm
  rw [variance_id_gaussianReal] at h
  have h1 : ∫ t, (id ^ 2 : ℝ → ℝ) t ∂(gaussianReal m v) = ∫ t, t * t ∂(gaussianReal m v) := by
    congr 1; ext t; simp [sq]
  have h2 : ∫ t, id t ∂(gaussianReal m v) = m := integral_id_gaussianReal
  rw [h1, h2] at h
  have : m ^ 2 = m * m := sq m
  linarith

/-- The law `N(x̄, s2 I_d)` of a view. -/
def viewLaw (d : ℕ) (xb : Fin d → ℝ) (s2 : ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun i => gaussianReal (xb i) (Real.toNNReal s2))

instance viewLaw_isProb (d : ℕ) (xb : Fin d → ℝ) (s2 : ℝ) :
    IsProbabilityMeasure (viewLaw d xb s2) := by
  unfold viewLaw; infer_instance

theorem viewLaw_pair {d : ℕ} (xb : Fin d → ℝ) {s2 : ℝ} (hs2 : 0 ≤ s2) (i i' : Fin d) :
    Integrable (fun y : Fin d → ℝ => y i * y i') (viewLaw d xb s2) ∧
      ∫ y, y i * y i' ∂(viewLaw d xb s2) = xb i * xb i' + (if i = i' then s2 else 0) := by
  by_cases hii : i = i'
  · subst hii
    simp only [if_true]
    have hev := measurePreserving_eval (fun j : Fin d => gaussianReal (xb j) (Real.toNNReal s2)) i
    refine ⟨?_, ?_⟩
    · have := ((memLp_id_gaussianReal' (μ := xb i) (v := Real.toNNReal s2) 2
        (by norm_num)).comp_measurePreserving hev).integrable_sq
      have h' : Integrable (fun y : Fin d → ℝ => y i * y i)
          (Measure.pi fun j => gaussianReal (xb j) (Real.toNNReal s2)) := by
        simpa [sq] using this
      exact h'
    · have h := integral_comp_eval (X := fun _ : Fin d => ℝ)
        (μ := fun j => gaussianReal (xb j) (Real.toNNReal s2)) (i := i)
        (f := fun t : ℝ => t * t) (by fun_prop)
      have h2 : ∫ y, y i * y i ∂(viewLaw d xb s2) =
          ∫ t, t * t ∂(gaussianReal (xb i) (Real.toNNReal s2)) := h
      rw [h2, integral_mul_self_gaussianReal, Real.coe_toNNReal _ hs2]
  · simp only [hii, if_false, add_zero]
    classical
    set f : Fin d → ℝ → ℝ := fun j t => if j = i then t else if j = i' then t else 1 with hf
    have hprod : ∀ y : Fin d → ℝ, ∏ j, f j (y j) = y i * y i' := by
      intro y
      rw [Finset.prod_eq_mul i i' hii]
      · simp [hf, Ne.symm hii]
      · intro c _ hc; simp [hf, hc.1, hc.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hint : ∀ j, Integrable (f j) (gaussianReal (xb j) (Real.toNNReal s2)) := by
      intro j
      by_cases h1 : j = i
      · simp only [hf, h1, if_true]; exact integrable_id_gaussianReal' _ _
      · by_cases h2 : j = i'
        · subst h2; simp only [hf, if_neg h1, if_pos rfl]; exact integrable_id_gaussianReal' _ _
        · simp only [hf, if_neg h1, if_neg h2]; exact integrable_const _
    refine ⟨?_, ?_⟩
    · have := Integrable.fintype_prod (μ := fun j : Fin d => gaussianReal (xb j) (Real.toNNReal s2))
        (f := f) hint
      have h' : Integrable (fun y : Fin d → ℝ => y i * y i')
          (Measure.pi fun j => gaussianReal (xb j) (Real.toNNReal s2)) := by
        simpa only [hprod] using this
      exact h'
    · have := integral_fintype_prod_eq_prod (𝕜 := ℝ)
        (μ := fun j : Fin d => gaussianReal (xb j) (Real.toNNReal s2)) f
      simp only [hprod] at this
      unfold viewLaw
      rw [this, Finset.prod_eq_mul i i' hii]
      · simp only [hf, if_true, Ne.symm hii, if_false]
        rw [integral_id_gaussianReal, integral_id_gaussianReal]
      · intro c _ hc; simp [hf, hc.1, hc.2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h

/-- The second moment of a quadratic form of a view. -/
theorem viewLaw_quad {d : ℕ} (xb : Fin d → ℝ) {s2 : ℝ} (hs2 : 0 ≤ s2) (B : Fin d → Fin d → ℝ) :
    Integrable (fun y : Fin d → ℝ => ∑ i, ∑ i', y i * y i' * B i i') (viewLaw d xb s2) ∧
      ∫ y, ∑ i, ∑ i', y i * y i' * B i i' ∂(viewLaw d xb s2) =
        ∑ i, ∑ i', (xb i * xb i' + (if i = i' then s2 else 0)) * B i i' := by
  have hI : ∀ i i', Integrable (fun y : Fin d → ℝ => y i * y i' * B i i') (viewLaw d xb s2) :=
    fun i i' => (viewLaw_pair xb hs2 i i').1.mul_const _
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hI i i', ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hI i i']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun i' _ => hI i i']
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [integral_mul_const, (viewLaw_pair xb hs2 i i').2]

/-- The squared norm of a view. -/
theorem viewLaw_sqnorm {d : ℕ} (xb : Fin d → ℝ) {s2 : ℝ} (hs2 : 0 ≤ s2) :
    Integrable (fun y : Fin d → ℝ => ∑ i, y i * y i) (viewLaw d xb s2) ∧
      ∫ y, ∑ i, y i * y i ∂(viewLaw d xb s2) = ∑ i, (xb i * xb i + s2) := by
  have hI : ∀ i, Integrable (fun y : Fin d → ℝ => y i * y i) (viewLaw d xb s2) :=
    fun i => (viewLaw_pair xb hs2 i i).1
  refine ⟨integrable_finsetSum _ fun i _ => hI i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hI i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(viewLaw_pair xb hs2 i i).2, if_pos rfl]

/-! ### The law of the views -/

/-- The block of the tape read as `m` rows of `d` standard Gaussians. -/
def tapeBlock (d m : ℕ) (g : ℕ → ℝ) : Fin m × Fin d → ℝ := fun q => g (q.1 * d + q.2)

theorem tapeBlock_injective (d m : ℕ) :
    Function.Injective (fun q : Fin m × Fin d => (q.1 : ℕ) * d + q.2) := by
  intro q q' h
  simp only at h
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) q.2.2
  have h1 : ((q.1 : ℕ) * d + q.2) / d = q.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt q.2.2, zero_add]
  have h2 : ((q'.1 : ℕ) * d + q'.2) / d = q'.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt q'.2.2, zero_add]
  have h3 : ((q.1 : ℕ) * d + q.2) % d = q.2 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2.2]
  have h4 : ((q'.1 : ℕ) * d + q'.2) % d = q'.2 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q'.2.2]
  have e1 : (q.1 : ℕ) = q'.1 := by rw [← h1, ← h2, h]
  have e2 : (q.2 : ℕ) = q'.2 := by rw [← h3, ← h4, h]
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

theorem tapeBlock_law (d m : ℕ) :
    gaussTape.map (tapeBlock d m) = Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1) := by
  unfold gaussTape iidTape tapeBlock
  rw [Measure.map_infinitePi_infinitePi_of_inj (tapeBlock_injective d m), Measure.infinitePi_eq_pi]

theorem measurable_tapeBlock (d m : ℕ) : Measurable (tapeBlock d m) := by
  unfold tapeBlock; fun_prop

/-- The `m` views split from `A = x + √v G` and the tape block. -/
def viewsOf (d m : ℕ) (x : Fin d → ℝ) (v : ℝ) (p : (Fin d → ℝ) × (ℕ → ℝ)) :
    Fin m → Fin d → ℝ :=
  fun l i => splitV x v p.1 (tapeBlock d m p.2) (l, i)

theorem measurable_viewsOf (d m : ℕ) (x : Fin d → ℝ) (v : ℝ) :
    Measurable (viewsOf d m x v) := by
  have h1 : Measurable (fun p : (Fin d → ℝ) × (ℕ → ℝ) => (p.1, tapeBlock d m p.2)) :=
    measurable_fst.prodMk ((measurable_tapeBlock d m).comp measurable_snd)
  have h2 := (measurable_splitV (d := d) (m := m) x v).comp h1
  have h3 : Measurable (fun f : Fin m × Fin d → ℝ => fun (l : Fin m) (i : Fin d) => f (l, i)) := by
    fun_prop
  exact h3.comp h2

instance gaussVec_isProb (d : ℕ) : IsProbabilityMeasure (gaussVec d) := by
  unfold gaussVec; infer_instance

instance gaussTape_isProb : IsProbabilityMeasure gaussTape := by
  unfold gaussTape iidTape; infer_instance

theorem viewsOf_law (d m : ℕ) (hm : 1 ≤ m) (x : Fin d → ℝ) (v : ℝ) (hv : 0 < v) :
    ((gaussVec d).prod gaussTape).map (viewsOf d m x v) =
      Measure.pi (fun _ : Fin m => viewLaw d x (m * v)) := by
  have hT : ((gaussVec d).prod gaussTape).map (fun p => (p.1, tapeBlock d m p.2)) =
      (gaussVec d).prod (Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1)) := by
    have := Measure.map_prod_map (gaussVec d) gaussTape measurable_id (measurable_tapeBlock d m)
    rw [Measure.map_id, tapeBlock_law] at this
    rw [this]
    rfl
  have hS := splitV_law d m hm v hv x
  have hC : (Measure.pi (fun q : Fin m × Fin d => gaussianReal (x q.2) (Real.toNNReal (m * v)))).map
      (fun f : Fin m × Fin d → ℝ => fun (l : Fin m) (i : Fin d) => f (l, i)) =
      Measure.pi (fun _ : Fin m => viewLaw d x (m * v)) := by
    have := Measure.infinitePi_map_curry
      (fun (_ : Fin m) (i : Fin d) => gaussianReal (x i) (Real.toNNReal (m * v)))
    simp only [Measure.infinitePi_eq_pi] at this
    unfold viewLaw
    exact this
  have h1 : Measurable (fun p : (Fin d → ℝ) × (ℕ → ℝ) => (p.1, tapeBlock d m p.2)) :=
    measurable_fst.prodMk ((measurable_tapeBlock d m).comp measurable_snd)
  have h2 : Measurable (fun p : (Fin d → ℝ) × (Fin m × Fin d → ℝ) => splitV x v p.1 p.2) :=
    measurable_splitV x v
  have h3 : Measurable (fun f : Fin m × Fin d → ℝ => fun (l : Fin m) (i : Fin d) => f (l, i)) := by
    fun_prop
  have e : viewsOf d m x v = (fun f : Fin m × Fin d → ℝ => fun (l : Fin m) (i : Fin d) => f (l, i)) ∘
      (fun p : (Fin d → ℝ) × (Fin m × Fin d → ℝ) => splitV x v p.1 p.2) ∘
      (fun p : (Fin d → ℝ) × (ℕ → ℝ) => (p.1, tapeBlock d m p.2)) := rfl
  rw [e, ← Measure.map_map h3 (h2.comp h1), ← Measure.map_map h2 h1, hT, hS, hC]

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Ret` -/

section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Finset

/-! # Gate retention: the gate statistics in expectation -/

/-- The flat sequence of the views `V_0, …, V_{n-1}`. -/
def Xc (d n : ℕ) (V : Fin n → Fin d → ℝ) (j : ℕ) : ℝ :=
  if h : j / d < n ∧ j % d < d then V ⟨j / d, h.1⟩ ⟨j % d, h.2⟩ else 0

theorem measurable_Xc (d n : ℕ) : Measurable (Xc d n) := by
  rw [measurable_pi_iff]
  intro j
  by_cases h : j / d < n ∧ j % d < d
  · simp only [Xc, dif_pos h]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · simp only [Xc, dif_neg h]
    exact measurable_const

theorem div_mod_view {d l i : ℕ} (hi : i < d) : (l * d + i) / d = l ∧ (l * d + i) % d = i := by
  have hd : 0 < d := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

theorem Xc_view (d n : ℕ) (V : Fin n → Fin d → ℝ) (l i : ℕ) (hl : l < n) (hi : i < d) :
    Xc d n V (l * d + i) = V ⟨l, hl⟩ ⟨i, hi⟩ := by
  obtain ⟨h1, h2⟩ := div_mod_view (l := l) hi
  have e1 : ∀ (h : (l * d + i) / d < n), (⟨(l * d + i) / d, h⟩ : Fin n) = ⟨l, hl⟩ :=
    fun _ => Fin.ext h1
  have e2 : ∀ (h : (l * d + i) % d < d), (⟨(l * d + i) % d, h⟩ : Fin d) = ⟨i, hi⟩ :=
    fun _ => Fin.ext h2
  unfold Xc
  rw [dif_pos (show (l * d + i) / d < n ∧ (l * d + i) % d < d by rw [h1, h2]; exact ⟨hl, hi⟩),
    e1, e2]

theorem Xc_insertNth_below (d n' : ℕ) (hd : 0 < d) (l : ℕ) (hl : l < n' + 1) (y : Fin d → ℝ)
    (V' : Fin n' → Fin d → ℝ) (j : ℕ) (hj : j < l * d) :
    Xc d (n' + 1) (Fin.insertNth (⟨l, hl⟩ : Fin (n' + 1)) y V') j = Xc d n' V' j := by
  have hjl : j / d < l := (Nat.div_lt_iff_lt_mul hd).2 hj
  have hjm : j % d < d := Nat.mod_lt _ hd
  unfold Xc
  rw [dif_pos (show j / d < n' + 1 ∧ j % d < d from ⟨by omega, hjm⟩),
    dif_pos (show j / d < n' ∧ j % d < d from ⟨by omega, hjm⟩)]
  have hlt : (⟨j / d, by omega⟩ : Fin (n' + 1)) < ⟨l, hl⟩ := by
    rw [Fin.lt_def]; exact hjl
  rw [Fin.insertNth_apply_below hlt]
  simp only [eq_rec_constant]
  rfl

theorem Xc_insertNth_same (d n' : ℕ) (l : ℕ) (hl : l < n' + 1) (y : Fin d → ℝ)
    (V' : Fin n' → Fin d → ℝ) (i : ℕ) (hi : i < d) :
    Xc d (n' + 1) (Fin.insertNth (⟨l, hl⟩ : Fin (n' + 1)) y V') (l * d + i) = y ⟨i, hi⟩ := by
  rw [Xc_view d (n' + 1) _ l i hl hi, Fin.insertNth_apply_same]

/-! ### Measurability -/

theorem measurable_gC (cR : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) :
    ∀ l a a', Measurable (fun X : ℕ → ℝ => gC cR X d k N s2 l a a') := by
  intro l
  induction l with
  | zero => intro a a'; simp only [gC]; exact measurable_const
  | succ l ih =>
    intro a a'
    simp only [gC]
    refine Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun c' _ => Finset.measurable_sum _ fun i' _ => ?_
    have h := ih c c'
    fun_prop

theorem measurable_gQ (cR : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l : ℕ) (w : ℕ → ℝ) :
    Measurable (fun X : ℕ → ℝ => gQ cR X d k N s2 l w) := by
  unfold gQ bil
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun a' _ =>
    measurable_const.mul (measurable_gC cR d k N s2 l a a')

theorem measurable_gP (cR : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l : ℕ) :
    Measurable (fun X : ℕ → ℝ => gP cR X d k N s2 l) := by
  unfold gP
  have h1 : Measurable (fun X : ℕ → ℝ =>
      ∑ a ∈ Finset.range (gRows cR k N l), gC cR X d k N s2 l a a) :=
    Finset.measurable_sum _ fun a _ => measurable_gC cR d k N s2 l a a
  have h2 : Measurable (fun X : ℕ → ℝ =>
      ∑ i ∈ Finset.range d, X (l * d + i) * X (l * d + i) + (d : ℝ) * s2) := by
    fun_prop
  exact h1.mul h2

/-! ### Algebra of the quadratic forms -/

theorem gQ_congr {cR X X' : ℕ → ℝ} {d k : ℕ} {s2 : ℝ} {l : ℕ}
    (hrows : ∀ l' ≤ l, gRows cR k (k * d) l' ≤ k) (hX : ∀ j < l * d, X j = X' j) (w : ℕ → ℝ) :
    gQ cR X d k (k * d) s2 l w = gQ cR X' d k (k * d) s2 l w := by
  unfold gQ bil
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
  rw [Finset.mem_range] at ha ha'
  have hr := hrows l le_rfl
  rw [gC_congr (cellR' := cR) rfl hrows (fun z _ => rfl) hX l le_rfl a (by omega) a' (by omega)]

theorem gQ_comb (cR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l : ℕ) (m : ℕ) (a : ℕ → ℝ)
    (Y : ℕ → ℕ → ℝ) :
    gQ cR X d k N s2 l (fun c => ∑ i ∈ range m, a i * Y i c) =
      ∑ i ∈ range m, ∑ i' ∈ range m, a i * a i' *
        bil (gRows cR k N l) (gC cR X d k N s2 l) (Y i) (Y i') := by
  unfold gQ
  rw [bil_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bil_sum_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i' _ => by ring

/-- `∑_{a<r} w_a²`. -/
def nrm (r : ℕ) (w : ℕ → ℝ) : ℝ := ∑ a ∈ range r, w a * w a

theorem nrm_nonneg (r : ℕ) (w : ℕ → ℝ) : 0 ≤ nrm r w :=
  Finset.sum_nonneg fun a _ => mul_self_nonneg _

theorem sum_range_mul_split' (r d : ℕ) (f : ℕ → ℝ) :
    ∑ b ∈ range (r * d), f b = ∑ c ∈ range r, ∑ i ∈ range d, f (c * d + i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- The stages `1, …, D` of the cells are co-isometries. -/
def CoIso (cR : ℕ → ℝ) (d k D : ℕ) : Prop :=
  ∀ l < D, ∀ a < gRows cR k (k * d) (l + 1), ∀ a' < gRows cR k (k * d) (l + 1),
    ∑ b ∈ range (gRows cR k (k * d) l * d), gU cR k (k * d) l a b * gU cR k (k * d) l a' b =
      if a = a' then 1 else 0

theorem sum_nrm_gY (cR : ℕ → ℝ) (d k D : ℕ) (hco : CoIso cR d k D) (l : ℕ) (hl : l < D)
    (w : ℕ → ℝ) :
    ∑ i ∈ range d, nrm (gRows cR k (k * d) l) (gY cR d k (k * d) l w i) =
      nrm (gRows cR k (k * d) (l + 1)) w := by
  set r0 := gRows cR k (k * d) l
  set r1 := gRows cR k (k * d) (l + 1)
  set U := gU cR k (k * d) l
  unfold nrm gY
  calc ∑ i ∈ range d, ∑ c ∈ range r0, (∑ a ∈ range r1, w a * U a (c * d + i)) *
        (∑ a ∈ range r1, w a * U a (c * d + i))
      = ∑ c ∈ range r0, ∑ i ∈ range d, (∑ a ∈ range r1, w a * U a (c * d + i)) *
        (∑ a ∈ range r1, w a * U a (c * d + i)) := Finset.sum_comm
    _ = ∑ b ∈ range (r0 * d), (∑ a ∈ range r1, w a * U a b) * (∑ a ∈ range r1, w a * U a b) :=
        (sum_range_mul_split' r0 d
          (fun b => (∑ a ∈ range r1, w a * U a b) * (∑ a ∈ range r1, w a * U a b))).symm
    _ = ∑ b ∈ range (r0 * d), ∑ a ∈ range r1, ∑ a' ∈ range r1, w a * w a' * (U a b * U a' b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
    _ = ∑ a ∈ range r1, ∑ a' ∈ range r1, ∑ b ∈ range (r0 * d), w a * w a' * (U a b * U a' b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ range r1, ∑ a' ∈ range r1, w a * w a' * (if a = a' then 1 else 0) := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
        rw [← Finset.mul_sum, hco l hl a (Finset.mem_range.1 ha) a' (Finset.mem_range.1 ha')]
    _ = ∑ a ∈ range r1, w a * w a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp [mul_ite, Finset.sum_ite_eq, ha]

theorem nrm_comb_le (r d : ℕ) (a : ℕ → ℝ) (Y : ℕ → ℕ → ℝ) :
    nrm r (fun c => ∑ i ∈ range d, a i * Y i c) ≤
      (∑ i ∈ range d, a i * a i) * ∑ i ∈ range d, nrm r (Y i) := by
  unfold nrm
  calc ∑ c ∈ range r, (∑ i ∈ range d, a i * Y i c) * (∑ i ∈ range d, a i * Y i c)
      ≤ ∑ c ∈ range r, (∑ i ∈ range d, a i * a i) * ∑ i ∈ range d, Y i c * Y i c := by
        refine Finset.sum_le_sum fun c _ => ?_
        have h := Finset.sum_mul_sq_le_sq_mul_sq (range d) a (fun i => Y i c)
        simpa only [sq] using h
    _ = (∑ i ∈ range d, a i * a i) * ∑ i ∈ range d, ∑ c ∈ range r, Y i c * Y i c := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-! ### One level in expectation -/

/-- A vector of `ℝ^d` as a sequence. -/
def xN {d : ℕ} (y : Fin d → ℝ) (i : ℕ) : ℝ := if h : i < d then y ⟨i, h⟩ else 0

theorem xN_fin {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : xN y i = y i := by
  simp [xN, i.2]

/-- `‖x‖²`. -/
def sqN {d : ℕ} (y : Fin d → ℝ) : ℝ := ∑ i, y i * y i

theorem sqN_nonneg {d : ℕ} (y : Fin d → ℝ) : 0 ≤ sqN y :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem sum_xN_sq {d : ℕ} (y : Fin d → ℝ) : ∑ i ∈ range d, xN y i * xN y i = sqN y := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [xN_fin]

/-- The law of `n` independent views. -/
abbrev piV (d n : ℕ) (xb : Fin d → ℝ) (s2 : ℝ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi (fun _ : Fin n => viewLaw d xb s2)

theorem gQ_step (cR : ℕ → ℝ) (d k : ℕ) (hd : 0 < d) {s2 : ℝ} (hs2 : 0 ≤ s2) (xb : Fin d → ℝ)
    (l : ℕ) (hrows : ∀ l' ≤ l, gRows cR k (k * d) l' ≤ k) (n' : ℕ) (hl : l < n' + 1)
    (V' : Fin n' → Fin d → ℝ) (w : ℕ → ℝ) :
    ∫⁻ y, ENNReal.ofReal (gQ cR (Xc d (n' + 1) (Fin.insertNth (⟨l, hl⟩ : Fin (n' + 1)) y V'))
        d k (k * d) s2 (l + 1) w) ∂(viewLaw d xb s2) =
      ENNReal.ofReal (gQ cR (Xc d n' V') d k (k * d) s2 l
          (fun c => ∑ i ∈ range d, xN xb i * gY cR d k (k * d) l w i c) +
        2 * s2 * ∑ i ∈ range d, gQ cR (Xc d n' V') d k (k * d) s2 l (gY cR d k (k * d) l w i)) := by
  set X0 := Xc d n' V' with hX0
  set N := k * d with hN
  set B : ℕ → ℕ → ℝ := fun i i' => bil (gRows cR k N l) (gC cR X0 d k N s2 l)
    (gY cR d k N l w i) (gY cR d k N l w i') with hB
  have hpt : ∀ y : Fin d → ℝ, gQ cR (Xc d (n' + 1) (Fin.insertNth (⟨l, hl⟩ : Fin (n' + 1)) y V'))
      d k N s2 (l + 1) w = (∑ i : Fin d, ∑ i' : Fin d, y i * y i' * B i i') +
        s2 * ∑ i ∈ range d, B i i := by
    intro y
    set X1 := Xc d (n' + 1) (Fin.insertNth (⟨l, hl⟩ : Fin (n' + 1)) y V') with hX1
    have hc : ∀ u, gQ cR X1 d k N s2 l u = gQ cR X0 d k N s2 l u := fun u =>
      gQ_congr hrows (fun j hj => Xc_insertNth_below d n' hd l hl y V' j hj) u
    have hz : gZ cR X1 d k N l w = fun c => ∑ i ∈ range d, xN y i * gY cR d k N l w i c := by
      funext c
      unfold gZ
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hX1, Xc_insertNth_same d n' l hl y V' i hi]
      simp [xN, hi]
    rw [gQ_succ, hc, hz, gQ_comb]
    simp_rw [hc]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [xN_fin, xN_fin]
  have hq := viewLaw_quad xb hs2 (fun (i i' : Fin d) => B i i')
  have hnn : ∀ y : Fin d → ℝ,
      0 ≤ (∑ i : Fin d, ∑ i' : Fin d, y i * y i' * B i i') + s2 * ∑ i ∈ range d, B i i := by
    intro y; rw [← hpt y]; exact gQ_nonneg cR _ d k N hs2 (l + 1) w
  have hI : Integrable (fun y : Fin d → ℝ =>
      (∑ i : Fin d, ∑ i' : Fin d, y i * y i' * B i i') + s2 * ∑ i ∈ range d, B i i)
      (viewLaw d xb s2) := hq.1.add (integrable_const _)
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn)]
  congr 1
  rw [integral_add hq.1 (integrable_const _), integral_const, hq.2, gQ_comb]
  simp only [probReal_univ, one_smul]
  have e1 : ∑ i : Fin d, ∑ i' : Fin d, (xb i * xb i' + if i = i' then s2 else 0) * B i i' =
      ∑ i : Fin d, ∑ i' : Fin d, xb i * xb i' * B i i' + s2 * ∑ i : Fin d, B i i := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.mul_sum]
  have e2 : ∑ i ∈ range d, ∑ i' ∈ range d, xN xb i * xN xb i' *
      bil (gRows cR k N l) (gC cR X0 d k N s2 l) (gY cR d k N l w i) (gY cR d k N l w i') =
      ∑ i : Fin d, ∑ i' : Fin d, xb i * xb i' * B i i' := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [xN_fin, xN_fin]
  have e3 : ∑ i : Fin d, B i i = ∑ i ∈ range d, B i i := (Finset.sum_range (fun i => B i i)).symm
  have e4 : ∑ i ∈ range d, gQ cR X0 d k N s2 l (gY cR d k N l w i) = ∑ i ∈ range d, B i i := rfl
  rw [e1, e2, e3, e4]
  ring

/-- `E q_l(w) ≤ (‖x̄‖² + 2σ²)^l ‖w‖²`. -/
theorem gQ_expect (cR : ℕ → ℝ) (d k D : ℕ) (hd : 0 < d) {s2 : ℝ} (hs2 : 0 ≤ s2)
    (xb : Fin d → ℝ) (hrows : ∀ l ≤ D, gRows cR k (k * d) l ≤ k) (hco : CoIso cR d k D) :
    ∀ l ≤ D, ∀ n, l ≤ n → ∀ w : ℕ → ℝ,
      ∫⁻ V, ENNReal.ofReal (gQ cR (Xc d n V) d k (k * d) s2 l w) ∂(piV d n xb s2) ≤
        ENNReal.ofReal ((sqN xb + 2 * s2) ^ l * nrm (gRows cR k (k * d) l) w) := by
  intro l
  induction l with
  | zero =>
    intro _ n _ w
    simp only [gQ_zero, pow_zero, one_mul, lintegral_const, measure_univ, mul_one]
    simp [nrm, gRows]
  | succ l ih =>
    intro hlD n hn w
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hl : l < n' + 1 := by omega
    have hrl : ∀ l' ≤ l, gRows cR k (k * d) l' ≤ k := fun l' h => hrows l' (by omega)
    set lam := sqN xb + 2 * s2 with hlam
    have hlam0 : 0 ≤ lam := by have := sqN_nonneg xb; positivity
    set N := k * d with hN
    set r0 := gRows cR k N l with hr0
    set r1 := gRows cR k N (l + 1) with hr1
    set z : ℕ → ℝ := fun c => ∑ i ∈ range d, xN xb i * gY cR d k N l w i c with hz
    have hmp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n' + 1) => viewLaw d xb s2) ⟨l, hl⟩).symm
    have hF : Measurable (fun V : Fin (n' + 1) → Fin d → ℝ =>
        ENNReal.ofReal (gQ cR (Xc d (n' + 1) V) d k N s2 (l + 1) w)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_gQ cR d k N s2 (l + 1) w).comp (measurable_Xc d (n' + 1)))
    have hmeasQ : ∀ u, Measurable (fun V : Fin n' → Fin d → ℝ =>
        ENNReal.ofReal (gQ cR (Xc d n' V) d k N s2 l u)) := fun u =>
      ENNReal.measurable_ofReal.comp ((measurable_gQ cR d k N s2 l u).comp (measurable_Xc d n'))
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
      lintegral_prod_symm (fun p => ENNReal.ofReal (gQ cR (Xc d (n' + 1)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => Fin d → ℝ) ⟨l, hl⟩).symm p))
          d k N s2 (l + 1) w)) (hF.comp (MeasurableEquiv.measurable _)).aemeasurable]
    have hY := sum_nrm_gY cR d k D hco l (by omega) w
    have hzle := nrm_comb_le r0 d (xN xb) (gY cR d k N l w)
    rw [sum_xN_sq] at hzle
    calc ∫⁻ V', ∫⁻ y, ENNReal.ofReal (gQ cR (Xc d (n' + 1)
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => Fin d → ℝ) ⟨l, hl⟩).symm
              (y, V'))) d k N s2 (l + 1) w) ∂(viewLaw d xb s2) ∂(piV d n' xb s2)
        = ∫⁻ V', ENNReal.ofReal (gQ cR (Xc d n' V') d k N s2 l z +
            2 * s2 * ∑ i ∈ range d, gQ cR (Xc d n' V') d k N s2 l (gY cR d k N l w i))
            ∂(piV d n' xb s2) :=
          lintegral_congr fun V' => gQ_step cR d k hd hs2 xb l hrl n' hl V' w
      _ = ∫⁻ V', (ENNReal.ofReal (gQ cR (Xc d n' V') d k N s2 l z) +
            ∑ i ∈ range d, ENNReal.ofReal (2 * s2) *
              ENNReal.ofReal (gQ cR (Xc d n' V') d k N s2 l (gY cR d k N l w i)))
            ∂(piV d n' xb s2) := by
          refine lintegral_congr fun V' => ?_
          rw [ENNReal.ofReal_add (gQ_nonneg cR _ d k N hs2 l _)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => gQ_nonneg cR _ d k N hs2 l _)),
            Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
              (fun i _ => mul_nonneg (by positivity) (gQ_nonneg cR _ d k N hs2 l _))]
          congr 1
          exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (by positivity)
      _ = ∫⁻ V', ENNReal.ofReal (gQ cR (Xc d n' V') d k N s2 l z) ∂(piV d n' xb s2) +
            ∑ i ∈ range d, ENNReal.ofReal (2 * s2) * ∫⁻ V', ENNReal.ofReal
              (gQ cR (Xc d n' V') d k N s2 l (gY cR d k N l w i)) ∂(piV d n' xb s2) := by
          rw [lintegral_add_left (hmeasQ _),
            lintegral_finsetSum _ (fun i _ => (hmeasQ _).const_mul _)]
          congr 1
          exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (hmeasQ _)
      _ ≤ ENNReal.ofReal (lam ^ l * nrm r0 z) +
            ∑ i ∈ range d, ENNReal.ofReal (2 * s2) *
              ENNReal.ofReal (lam ^ l * nrm r0 (gY cR d k N l w i)) := by
          gcongr with i hi
          · exact ih (by omega) n' (by omega) z
          · exact ih (by omega) n' (by omega) _
      _ = ENNReal.ofReal (lam ^ l * nrm r0 z +
            ∑ i ∈ range d, 2 * s2 * (lam ^ l * nrm r0 (gY cR d k N l w i))) := by
          rw [ENNReal.ofReal_add (mul_nonneg (pow_nonneg hlam0 _) (nrm_nonneg _ _))
              (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
                (mul_nonneg (pow_nonneg hlam0 _) (nrm_nonneg _ _))),
            ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (by positivity)
                (mul_nonneg (pow_nonneg hlam0 _) (nrm_nonneg _ _)))]
          congr 1
          exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (lam ^ (l + 1) * nrm r1 w) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← Finset.mul_sum, ← Finset.mul_sum, hY] at *
          have h1 : lam ^ l * nrm r0 z ≤ lam ^ l * (sqN xb * nrm r1 w) :=
            mul_le_mul_of_nonneg_left (by rw [← hY]; exact hzle) (pow_nonneg hlam0 _)
          calc lam ^ l * nrm r0 z + 2 * s2 * (lam ^ l * nrm r1 w)
              ≤ lam ^ l * (sqN xb * nrm r1 w) + 2 * s2 * (lam ^ l * nrm r1 w) := by linarith
            _ = lam ^ (l + 1) * nrm r1 w := by rw [hlam]; ring

/-- `E P_l ≤ k (‖x̄‖² + 2σ²)^l (‖x̄‖² + 2dσ²)`. -/
theorem gP_expect (cR : ℕ → ℝ) (d k D : ℕ) (hd : 0 < d) {s2 : ℝ} (hs2 : 0 ≤ s2)
    (xb : Fin d → ℝ) (hrows : ∀ l ≤ D, gRows cR k (k * d) l ≤ k) (hco : CoIso cR d k D)
    (l : ℕ) (hl : l < D) (n : ℕ) (hn : l < n) :
    ∫⁻ V, ENNReal.ofReal (gP cR (Xc d n V) d k (k * d) s2 l) ∂(piV d n xb s2) ≤
      ENNReal.ofReal (k * (sqN xb + 2 * s2) ^ l * (sqN xb + 2 * d * s2)) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hl' : l < n' + 1 := hn
  set N := k * d with hN
  set r0 := gRows cR k N l with hr0
  have hrl : ∀ l' ≤ l, gRows cR k N l' ≤ k := fun l' h => hrows l' (by omega)
  have hr0k : r0 ≤ k := hrows l hl.le
  set lam := sqN xb + 2 * s2 with hlam
  have hlam0 : 0 ≤ lam := by have := sqN_nonneg xb; positivity
  set K := sqN xb + 2 * d * s2 with hK
  have hK0 : 0 ≤ K := by have := sqN_nonneg xb; positivity
  set e : ℕ → ℕ → ℝ := fun a b => if b = a then 1 else 0 with he
  have hgQe : ∀ (X : ℕ → ℝ) (a : ℕ), a < r0 →
      gQ cR X d k N s2 l (e a) = gC cR X d k N s2 l a a := by
    intro X a ha
    unfold gQ bil
    have ha' : a < gRows cR k N l := ha
    simp [he, ite_mul, Finset.sum_ite_eq', ha']
  have hnrm : ∀ a, a < r0 → nrm r0 (e a) = 1 := by
    intro a ha; unfold nrm; simp [he, Finset.sum_ite_eq', Finset.mem_range.2 ha]
  set tr : (Fin n' → Fin d → ℝ) → ℝ :=
    fun V' => ∑ a ∈ range r0, gQ cR (Xc d n' V') d k N s2 l (e a) with htr
  have htr0 : ∀ V', 0 ≤ tr V' := fun V' =>
    Finset.sum_nonneg fun a _ => gQ_nonneg cR _ d k N hs2 l _
  have hpt : ∀ (y : Fin d → ℝ) (V' : Fin n' → Fin d → ℝ),
      gP cR (Xc d (n' + 1) (Fin.insertNth (⟨l, hl'⟩ : Fin (n' + 1)) y V')) d k N s2 l =
        tr V' * ((∑ i : Fin d, y i * y i) + d * s2) := by
    intro y V'
    unfold gP
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [hgQe _ a ha]
      exact gC_congr (cellR' := cR) rfl hrl (fun z _ => rfl)
        (fun j hj => Xc_insertNth_below d n' hd l hl' y V' j hj) l le_rfl a (by omega) a
        (by omega)
    · congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Xc_insertNth_same d n' l hl' y V' i i.2]
  have hsq := viewLaw_sqnorm xb hs2
  have hinner : ∀ V' : Fin n' → Fin d → ℝ,
      ∫⁻ y, ENNReal.ofReal (gP cR (Xc d (n' + 1) (Fin.insertNth (⟨l, hl'⟩ : Fin (n' + 1)) y V'))
        d k N s2 l) ∂(viewLaw d xb s2) = ENNReal.ofReal (tr V') * ENNReal.ofReal K := by
    intro V'
    simp_rw [hpt, ENNReal.ofReal_mul (htr0 V')]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hI : Integrable (fun y : Fin d → ℝ => (∑ i : Fin d, y i * y i) + d * s2)
        (viewLaw d xb s2) := hsq.1.add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall fun y => by
      have : 0 ≤ ∑ i : Fin d, y i * y i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      positivity)]
    congr 1
    rw [integral_add hsq.1 (integrable_const _), hsq.2, integral_const]
    simp only [probReal_univ, one_smul, hK, sqN, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n' + 1) => viewLaw d xb s2) ⟨l, hl'⟩).symm
  have hF : Measurable (fun V : Fin (n' + 1) → Fin d → ℝ =>
      ENNReal.ofReal (gP cR (Xc d (n' + 1) V) d k N s2 l)) :=
    ENNReal.measurable_ofReal.comp ((measurable_gP cR d k N s2 l).comp (measurable_Xc d (n' + 1)))
  have hmeasQ : ∀ u, Measurable (fun V : Fin n' → Fin d → ℝ =>
      ENNReal.ofReal (gQ cR (Xc d n' V) d k N s2 l u)) := fun u =>
    ENNReal.measurable_ofReal.comp ((measurable_gQ cR d k N s2 l u).comp (measurable_Xc d n'))
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod_symm (fun p => ENNReal.ofReal (gP cR (Xc d (n' + 1)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => Fin d → ℝ) ⟨l, hl'⟩).symm p))
        d k N s2 l)) (hF.comp (MeasurableEquiv.measurable _)).aemeasurable]
  calc ∫⁻ V', ∫⁻ y, ENNReal.ofReal (gP cR (Xc d (n' + 1)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => Fin d → ℝ) ⟨l, hl'⟩).symm
            (y, V'))) d k N s2 l) ∂(viewLaw d xb s2) ∂(piV d n' xb s2)
      = ∫⁻ V', ENNReal.ofReal (tr V') * ENNReal.ofReal K ∂(piV d n' xb s2) :=
        lintegral_congr fun V' => hinner V'
    _ = (∑ a ∈ range r0, ∫⁻ V', ENNReal.ofReal (gQ cR (Xc d n' V') d k N s2 l (e a))
          ∂(piV d n' xb s2)) * ENNReal.ofReal K := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [← lintegral_finsetSum _ (fun a _ => hmeasQ _)]
        refine lintegral_congr fun V' => ?_
        exact ENNReal.ofReal_sum_of_nonneg fun a _ => gQ_nonneg cR _ d k N hs2 l _
    _ ≤ (∑ a ∈ range r0, ENNReal.ofReal (lam ^ l * 1)) * ENNReal.ofReal K := by
        gcongr with a ha
        rw [← hnrm a (Finset.mem_range.1 ha)]
        exact gQ_expect cR d k D hd hs2 xb hrows hco l hl.le n' (by omega) (e a)
    _ ≤ ENNReal.ofReal (k * lam ^ l * K) := by
        rw [Finset.sum_const, Finset.card_range, mul_one, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        gcongr

/-- Markov's inequality for one level of the gate. -/
theorem gate_fail_views (cR : ℕ → ℝ) (d k D : ℕ) (hd : 0 < d) {s2 : ℝ} (hs2 : 0 ≤ s2)
    (xb : Fin d → ℝ) (hrows : ∀ l ≤ D, gRows cR k (k * d) l ≤ k) (hco : CoIso cR d k D)
    (n : ℕ) (hn : D ≤ n) (T : ℝ) (hT : 0 < T) (l : ℕ) (hl : l < D) :
    piV d n xb s2 {V | T < gP cR (Xc d n V) d k (k * d) s2 l} ≤
      ENNReal.ofReal (k * (sqN xb + 2 * s2) ^ l * (sqN xb + 2 * d * s2) / T) := by
  have hmeas : Measurable (fun V => ENNReal.ofReal (gP cR (Xc d n V) d k (k * d) s2 l)) :=
    ENNReal.measurable_ofReal.comp ((measurable_gP cR d k (k * d) s2 l).comp (measurable_Xc d n))
  calc piV d n xb s2 {V | T < gP cR (Xc d n V) d k (k * d) s2 l}
      ≤ piV d n xb s2 {V | ENNReal.ofReal T ≤
          ENNReal.ofReal (gP cR (Xc d n V) d k (k * d) s2 l)} :=
        measure_mono fun V hV => ENNReal.ofReal_le_ofReal (le_of_lt hV)
    _ ≤ (∫⁻ V, ENNReal.ofReal (gP cR (Xc d n V) d k (k * d) s2 l) ∂(piV d n xb s2)) /
          ENNReal.ofReal T :=
        meas_ge_le_lintegral_div hmeas.aemeasurable (ENNReal.ofReal_pos.2 hT).ne'
          ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (k * (sqN xb + 2 * s2) ^ l * (sqN xb + 2 * d * s2)) /
          ENNReal.ofReal T := by
        gcongr; exact gP_expect cR d k D hd hs2 xb hrows hco l hl n (by omega)
    _ = ENNReal.ofReal (k * (sqN xb + 2 * s2) ^ l * (sqN xb + 2 * d * s2) / T) :=
        (ENNReal.ofReal_div_of_pos hT).symm

/-! ### From the description to the gate -/

theorem gAL_eq_one {cR X : ℕ → ℝ} {d k N : ℕ} {s2 T : ℝ} (D : ℕ)
    (h : ∀ l < D, gP cR X d k N s2 l ≤ T) : ∀ l ≤ D, gAL cR X d k N s2 T l = 1 := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hl
    simp only [gAL]
    rw [if_pos (by linarith [h l (by omega)]), ih (by omega)]

theorem gLEV_eq_D {cR X : ℕ → ℝ} {d k N : ℕ} {s2 T : ℝ} (D : ℕ)
    (h : ∀ l < D, gP cR X d k N s2 l ≤ T) : gLEV cR X d k N s2 T D = D := by
  have h1 := gAL_eq_one D h
  have : ∀ l ≤ D, gLEV cR X d k N s2 T l = l := by
    intro l
    induction l with
    | zero => intro _; simp [gLEV]
    | succ l ih =>
      intro hl
      simp only [gLEV]
      rw [ih (by omega), h1 (l + 1) hl]
      push_cast; ring
  exact this D le_rfl

theorem vX_eq_Xc (d D : ℕ) (hd : 0 < d) (x : Fin d → ℝ) (v : ℝ) (G : Fin d → ℝ) (g : ℕ → ℝ)
    (j : ℕ) (hj : j < (3 * D) * d) :
    vX (fun i => if h : i < d then (x + Real.sqrt v • G) ⟨i, h⟩ else 0) g
        (Real.sqrt (3 * (D : ℝ) * v)) (3 * D) d j =
      Xc d (3 * D) (viewsOf d (3 * D) x v (G, g)) j := by
  have hjd : j / d < 3 * D := (Nat.div_lt_iff_lt_mul hd).2 hj
  have hjm : j % d < d := Nat.mod_lt _ hd
  have e1 : j / d * d + j % d = j := Nat.div_add_mod' j d
  have e2 : (∑ v' ∈ Finset.range (3 * D), g (v' * d + j % d)) =
      ∑ l : Fin (3 * D), g (↑l * d + j % d) :=
    (Fin.sum_univ_eq_sum_range (fun v' => g (v' * d + j % d)) (3 * D)).symm
  have e3 : ((3 * D : ℕ) : ℝ) * v = 3 * (D : ℝ) * v := by push_cast; ring
  simp only [vX, xview, Xc, viewsOf, splitV, tapeBlock, dif_pos hjm,
    dif_pos (show j / d < 3 * D ∧ j % d < d from ⟨hjd, hjm⟩), Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, e1, e2, e3]

theorem rows_eq_stageRows (dsc : List ℝ) (d k D : ℕ)
    (hcs : ∀ h, 1 ≤ h → h ≤ D → IsCoisometryStage dsc d k h) :
    ∀ l ≤ D, gRows (fun z => dsc.getD z 0) k (k * d) l = stageRows dsc d k l := by
  intro l hl
  cases l with
  | zero => simp [gRows, stageRows]
  | succ l =>
    obtain ⟨⟨r, _, hr⟩, _⟩ := hcs (l + 1) (by omega) hl
    simp only [blockOffset, Nat.add_sub_cancel] at hr
    simp only [gRows, stageRows, blockOffset, Nat.add_sub_cancel]
    rw [if_neg (by omega), hr, Nat.ceil_natCast, Nat.floor_natCast]

theorem coIso_of_stages (dsc : List ℝ) (d k D : ℕ)
    (hcs : ∀ h, 1 ≤ h → h ≤ D → IsCoisometryStage dsc d k h) :
    CoIso (fun z => dsc.getD z 0) d k D := by
  intro l hl a ha a' ha'
  have hR := rows_eq_stageRows dsc d k D hcs
  rw [hR (l + 1) hl] at ha ha'
  rw [hR l hl.le]
  have h2 := (hcs (l + 1) (by omega) hl).2 a ha a' ha'
  simp only [Nat.add_sub_cancel] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [gU, stageEntry, blockOffset, Nat.add_sub_cancel]

theorem map_proj_law (d : ℕ) (Ω₀ : Type) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀)
    [IsProbabilityMeasure lam₀] :
    ((gaussVec d).prod (lam₀.prod gaussTape)).map (fun p => (p.1, p.2.2)) =
      (gaussVec d).prod gaussTape := by
  have h := Measure.map_prod_map (gaussVec d) (lam₀.prod gaussTape) measurable_id measurable_snd
  rw [Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul] at h
  rw [h]; rfl

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Ret2` -/

section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Finset

/-! # Gate retention (20) -/

theorem sqN_eq_sqNorm {d : ℕ} (y : Fin d → ℝ) : sqN y = sqNorm y := by
  simp [sqN, sqNorm, sq]

/-- The threshold arithmetic: `D · k d Γ^D / T = τ`. -/
theorem gate_budget (c d k D : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D) (τ : ℝ) (hτ : 0 < τ) :
    (D : ℝ) * ((k : ℝ) * d * (1 + 6 * (c : ℝ)) ^ D / iT (gamC c) d k D τ) = τ := by
  have hΓ : ((gamC c : ℚ) : ℝ) = 1 + 6 * (c : ℝ) := by simp [gamC]
  have hΓ0 : (0 : ℝ) < 1 + 6 * (c : ℝ) := by positivity
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hP : (0 : ℝ) < (1 + 6 * (c : ℝ)) ^ D := pow_pos hΓ0 D
  unfold iT
  rw [hΓ, Real.exp_nat_mul, Real.exp_log hΓ0]
  push_cast
  field_simp

/-- Gate retention on an abstract description whose evaluator level is the gate level. -/
theorem retention_core (d k D : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D) (v : ℝ) (hv : 0 < v)
    (τ T Γ : ℝ) (hτ : 0 < τ) (hT : 0 < T) (hΓ : 1 + 6 * v * D ≤ Γ)
    (hbud : (D : ℝ) * ((k : ℝ) * d * Γ ^ D / T) ≤ τ)
    (dsc : List ℝ) (hco : CoIso (fun z => dsc.getD z 0) d k D)
    (hrows : ∀ l ≤ D, gRows (fun z => dsc.getD z 0) k (k * d) l ≤ k)
    (hlev : ∀ (A : Fin d → ℝ) (g : ℕ → ℝ), historyLevel evProg dsc A g =
      ((⌈gLEV (fun z : ℕ => dsc.getD z 0)
        (vX (fun i => if h : i < d then A ⟨i, h⟩ else 0) g (Real.sqrt (3 * (D : ℝ) * v)) (3 * D) d)
          d k (k * d) (3 * (D : ℝ) * v) T D⌉₊ : ℕ) : ℤ))
    (Ω₀ : Type) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀) [IsProbabilityMeasure lam₀]
    (H₀ : (Fin d → ℝ) → Ω₀ → Prop) (x : Fin d → ℝ) (hx : sqNorm x ≤ 1) :
    historyAcceptance evProg dsc v lam₀ H₀ 0 x - τ ≤ historyAcceptance evProg dsc v lam₀ H₀ D x := by
  have hd0 : 0 < d := hd
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hs20 : 0 ≤ 3 * (D : ℝ) * v := by positivity
  set cR : ℕ → ℝ := fun z => dsc.getD z 0 with hcR
  set Φ : (Fin d → ℝ) × Ω₀ × (ℕ → ℝ) → Fin (3 * D) → Fin d → ℝ :=
    fun q => viewsOf d (3 * D) x v (q.1, q.2.2) with hΦ
  have hπ : Measurable (fun q : (Fin d → ℝ) × Ω₀ × (ℕ → ℝ) => (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hΦm : Measurable Φ := (measurable_viewsOf d (3 * D) x v).comp hπ
  set S : ℕ → Set (Fin (3 * D) → Fin d → ℝ) := fun l =>
    {V | T < gP cR (Xc d (3 * D) V) d k (k * d) (3 * (D : ℝ) * v) l} with hS
  have hSm : ∀ l, MeasurableSet (S l) := fun l =>
    measurableSet_lt measurable_const
      ((measurable_gP cR d k (k * d) _ l).comp (measurable_Xc d (3 * D)))
  set Bad : Set ((Fin d → ℝ) × Ω₀ × (ℕ → ℝ)) := ⋃ l ∈ Finset.range D, Φ ⁻¹' S l with hBad
  -- the law of the views
  have hmap : ((gaussVec d).prod (lam₀.prod gaussTape)).map Φ = piV d (3 * D) x (3 * (D : ℝ) * v) := by
    have h1 : Φ = viewsOf d (3 * D) x v ∘ (fun q : (Fin d → ℝ) × Ω₀ × (ℕ → ℝ) => (q.1, q.2.2)) :=
      rfl
    rw [h1, ← Measure.map_map (measurable_viewsOf d (3 * D) x v) hπ, map_proj_law,
      viewsOf_law d (3 * D) (by omega) x v hv]
    have e : ((3 * D : ℕ) : ℝ) * v = 3 * (D : ℝ) * v := by push_cast; ring
    rw [e]
  -- one level
  have hsq : sqN x ≤ 1 := by rw [sqN_eq_sqNorm]; exact hx
  have hsq0 := sqN_nonneg x
  have hvD0 : 0 ≤ v * D := by positivity
  have hΓ1 : 1 ≤ Γ := by nlinarith
  have hlev_bd : ∀ l < D, ((gaussVec d).prod (lam₀.prod gaussTape)) (Φ ⁻¹' S l) ≤
      ENNReal.ofReal (k * d * Γ ^ D / T) := by
    intro l hl
    rw [← Measure.map_apply hΦm (hSm l), hmap]
    refine (gate_fail_views cR d k D hd0 hs20 x hrows hco (3 * D) (by omega) T hT l hl).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ hT.le
    have hlam : sqN x + 2 * (3 * (D : ℝ) * v) ≤ Γ := by nlinarith
    have hlam0 : 0 ≤ sqN x + 2 * (3 * (D : ℝ) * v) := by positivity
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hK : sqN x + 2 * d * (3 * (D : ℝ) * v) ≤ d * Γ := by nlinarith
    have hpow : (sqN x + 2 * (3 * (D : ℝ) * v)) ^ l ≤ Γ ^ l := pow_le_pow_left₀ hlam0 hlam l
    have hpow2 : Γ ^ (l + 1) ≤ Γ ^ D := pow_le_pow_right₀ hΓ1 (by omega)
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hK0 : 0 ≤ sqN x + 2 * d * (3 * (D : ℝ) * v) := by positivity
    calc (k : ℝ) * (sqN x + 2 * (3 * (D : ℝ) * v)) ^ l * (sqN x + 2 * d * (3 * (D : ℝ) * v))
        ≤ k * Γ ^ l * (d * Γ) := by gcongr
      _ = k * d * Γ ^ (l + 1) := by ring
      _ ≤ k * d * Γ ^ D := by gcongr
  have hBadμ : ((gaussVec d).prod (lam₀.prod gaussTape)) Bad ≤ ENNReal.ofReal τ := by
    calc ((gaussVec d).prod (lam₀.prod gaussTape)) Bad
        ≤ ∑ l ∈ Finset.range D, ((gaussVec d).prod (lam₀.prod gaussTape)) (Φ ⁻¹' S l) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ l ∈ Finset.range D, ENNReal.ofReal (k * d * Γ ^ D / T) :=
          Finset.sum_le_sum fun l hl => hlev_bd l (Finset.mem_range.1 hl)
      _ = ENNReal.ofReal (D * (k * d * Γ ^ D / T)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal τ := ENNReal.ofReal_le_ofReal hbud
  -- the event inclusion
  set S0 : Set ((Fin d → ℝ) × Ω₀ × (ℕ → ℝ)) := {q | H₀ (x + Real.sqrt v • q.1) q.2.1 ∧
      ((0 : ℕ) = 0 ∨ ((0 : ℕ) : ℤ) ≤ historyLevel evProg dsc (x + Real.sqrt v • q.1) q.2.2)}
    with hS0
  set SD : Set ((Fin d → ℝ) × Ω₀ × (ℕ → ℝ)) := {q | H₀ (x + Real.sqrt v • q.1) q.2.1 ∧
      (D = 0 ∨ (D : ℤ) ≤ historyLevel evProg dsc (x + Real.sqrt v • q.1) q.2.2)} with hSD
  have hsub : S0 ⊆ SD ∪ Bad := by
    intro q hq
    rw [Set.mem_union]
    by_cases hb : q ∈ Bad
    · exact Or.inr hb
    · refine Or.inl ?_
      rw [hSD, Set.mem_setOf_eq]
      rw [hS0, Set.mem_setOf_eq] at hq
      refine ⟨hq.1, Or.inr ?_⟩
      have hpass : ∀ l < D, gP cR
          (vX (fun i => if h : i < d then (x + Real.sqrt v • q.1) ⟨i, h⟩ else 0) q.2.2
            (Real.sqrt (3 * (D : ℝ) * v)) (3 * D) d) d k (k * d) (3 * (D : ℝ) * v) l ≤ T := by
        intro l hl
        have hnot : ¬ (T < gP cR (Xc d (3 * D) (viewsOf d (3 * D) x v (q.1, q.2.2)))
            d k (k * d) (3 * (D : ℝ) * v) l) := by
          intro h'
          apply hb
          rw [hBad, Set.mem_iUnion₂]
          exact ⟨l, Finset.mem_range.2 hl, h'⟩
        have hX : ∀ j < (l + 1) * d,
            vX (fun i => if h : i < d then (x + Real.sqrt v • q.1) ⟨i, h⟩ else 0) q.2.2
              (Real.sqrt (3 * (D : ℝ) * v)) (3 * D) d j =
            Xc d (3 * D) (viewsOf d (3 * D) x v (q.1, q.2.2)) j := by
          intro j hj
          apply vX_eq_Xc d D hd0 x v q.1 q.2.2 j
          have : (l + 1) * d ≤ (3 * D) * d := Nat.mul_le_mul_right _ (by omega)
          omega
        rw [gP_congr rfl (fun l' hl' => hrows l' (by omega)) (fun z _ => rfl) hX l le_rfl]
        exact not_lt.1 hnot
      rw [hlev]
      have hL := gLEV_eq_D D hpass
      rw [hL, Nat.ceil_natCast]
  have h1 := measureReal_mono (μ := (gaussVec d).prod (lam₀.prod gaussTape)) hsub
  have h2 := measureReal_union_le (μ := (gaussVec d).prod (lam₀.prod gaussTape)) SD Bad
  have h3 : ((gaussVec d).prod (lam₀.prod gaussTape)).real Bad ≤ τ :=
    ENNReal.toReal_le_of_le_ofReal hτ.le hBadμ
  have e0 : historyAcceptance evProg dsc v lam₀ H₀ 0 x =
      ((gaussVec d).prod (lam₀.prod gaussTape)).real S0 := rfl
  have eD : historyAcceptance evProg dsc v lam₀ H₀ D x =
      ((gaussVec d).prod (lam₀.prod gaussTape)).real SD := rfl
  rw [e0, eD]
  linarith

/-- (20) on every outcome: the gates keep atoms with `‖u‖ ≤ 1` up to probability `τ`. -/
theorem retention_all (c : ℕ) (d k D : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (v τ ξ δ' : ℝ) (hv : 0 < v) (hvD : v * D ≤ c) (hτ : 0 < τ) (hτ1 : τ < 1) (hξ : 0 < ξ)
    (hδ0 : 0 < δ') (hδ1 : δ' < 1) (Ω₀ : Type) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀)
    [IsProbabilityMeasure lam₀] (H₀ : (Fin d → ℝ) → Ω₀ → Prop) (E : Env)
    (hcost : (E.chan 0).cost = 0) (hout : (E.chan 0).outDim = 2 * d)
    (hin : (E.chan 0).inDim = 0) (x : Fin d → ℝ) (hx : sqNorm x ≤ 1) :
    historyAcceptance evProg (desc (final (PcProg c) E (compressionStart d k D v τ ξ δ')))
        v lam₀ H₀ 0 x - τ ≤
      historyAcceptance evProg (desc (final (PcProg c) E (compressionStart d k D v τ ξ δ')))
        v lam₀ H₀ D x := by
  rw [PcProg_desc c d k D hd hk hD v τ ξ δ' hτ hξ hδ0 hδ1 E hcost hout hin]
  obtain ⟨hF, hFm, hkk, hDD, hss, hTT, hrows⟩ := descOut_facts (pcPrm (gamC c) cEC d k D v τ ξ δ')
    E (Real.sqrt (3 * (D : ℝ) * v)) hd hk
  have hT : 0 < iT (gamC c) d k D τ := by
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have hN0 : (0 : ℝ) < ((k * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk hd
    unfold iT
    exact div_pos (mul_pos (mul_pos hD0 hN0) (Real.exp_pos _)) hτ
  exact retention_core d k D hd hk hD v hv τ (iT (gamC c) d k D τ) (1 + 6 * (c : ℝ)) hτ hT
    (by linarith) (gate_budget c d k D hd hk hD τ hτ).le
    (descOut (pcPrm (gamC c) cEC d k D v τ ξ δ') E (Real.sqrt (3 * (D : ℝ) * v)))
    (coIso_of_stages _ d k D (fun h h1 h2 => descOut_coisometry _ E _ hd hk h h1 h2)) hrows
    (fun A g => (evProg_run _ d A g (iF d k D) k D (3 * (D : ℝ) * v) (iT (gamC c) d k D τ)
      hF hFm hkk hDD hss hTT hD hrows).1) Ω₀ lam₀ H₀ x hx

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Inv` -/

section

/-!
# Lemma 3.1 (jet moments)

Let `X = u + √v G`, `G ∼ N(0, I_n)`, `M = E ‖F(X)‖²` and `J = J_F`.

* `M ≤ E J(X)`: the zeroth term of the jet is `‖F‖²`.
* `E J(X) ≤ 2^q M`: for a polynomial `f` of degree at most `d`, `v E |∇f(X)|² ≤ d E f(X)²`
  (`reverse_poincare`, proved with the Ornstein–Uhlenbeck operator and integration by parts).
  Iterating gives `v^h E ‖D^h f(X)‖² ≤ q (q-1) ⋯ (q-h+1) E f(X)²`, and the weights `1 / h!` turn
  these factors into binomial coefficients.
* `E J(X)⁻² ≤ e^{12 q} M⁻²`: `J` is a polynomial with `J ≥ c₀ > 0` and `|∇J|² ≤ (4 q / v) J²`
  (`grad_Jp`). Both properties survive the heat flow `J_t`. Interpolating `E (J_t)⁻²` between
  `(E J)⁻²` and `E J⁻²` and using `(u⁻²)'' = 6 u⁻⁴` gives `E J⁻² ≤ e^{3 · 4q} (E J)⁻²`
  (`inv_sq_bound`).

Everything is done with polynomials, so the heat flow is the finite sum
`∑ k, (s² (1 - t²) / 2)^k / k! · Δ^k p`.
-/

open MeasureTheory ProbabilityTheory

namespace GaussMixGated.ExactReal.JetMomentsProof

open GaussMixGated.ExactReal

noncomputable section

section

/-! ### Functions of polynomial growth and Gaussian integrals -/

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

/-- `f t x` is bounded by a polynomial in `‖x‖`, uniformly in `t ∈ [0, 1]`. -/
def PG {n : ℕ} (f : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |f t x| ≤ C * (1 + ‖x‖) ^ k

namespace PG

variable {n : ℕ} {f g : ℝ → (Fin n → ℝ) → ℝ}

lemma one_le (x : Fin n → ℝ) : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)

lemma of_bdd {C : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, |f t x| ≤ C) : PG f := by
  refine ⟨max C 0, le_max_right _ _, 0, fun t ht x => ?_⟩
  rw [pow_zero, mul_one]
  exact (h t ht x).trans (le_max_left _ _)

lemma const (c : ℝ) : PG (fun _ (_ : Fin n → ℝ) => c) := of_bdd (C := |c|) fun _ _ _ => le_rfl

lemma coord (m : Fin n) : PG (fun _ (x : Fin n → ℝ) => x m) := by
  refine ⟨1, zero_le_one, 1, fun t _ x => ?_⟩
  rw [one_mul, pow_one, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm x m).trans (le_add_of_nonneg_left zero_le_one)

lemma mul (hf : PG f) (hg : PG g) : PG (fun t x => f t x * g t x) := by
  obtain ⟨C, hC, k, hb⟩ := hf
  obtain ⟨D, hD, l, hb'⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, k + l, fun t ht x => ?_⟩
  rw [abs_mul, pow_add]
  calc |f t x| * |g t x| ≤ (C * (1 + ‖x‖) ^ k) * (D * (1 + ‖x‖) ^ l) :=
        mul_le_mul (hb t ht x) (hb' t ht x) (abs_nonneg _) (by positivity)
    _ = C * D * ((1 + ‖x‖) ^ k * (1 + ‖x‖) ^ l) := by ring

lemma add (hf : PG f) (hg : PG g) : PG (fun t x => f t x + g t x) := by
  obtain ⟨C, hC, k, hb⟩ := hf
  obtain ⟨D, hD, l, hb'⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, k + l, fun t ht x => ?_⟩
  have h1 : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ (k + l) :=
    pow_le_pow_right₀ (one_le x) (Nat.le_add_right k l)
  have h2 : (1 + ‖x‖) ^ l ≤ (1 + ‖x‖) ^ (k + l) :=
    pow_le_pow_right₀ (one_le x) (Nat.le_add_left l k)
  calc |f t x + g t x| ≤ |f t x| + |g t x| := abs_add_le _ _
    _ ≤ C * (1 + ‖x‖) ^ k + D * (1 + ‖x‖) ^ l := add_le_add (hb t ht x) (hb' t ht x)
    _ ≤ C * (1 + ‖x‖) ^ (k + l) + D * (1 + ‖x‖) ^ (k + l) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC) (mul_le_mul_of_nonneg_left h2 hD)
    _ = (C + D) * (1 + ‖x‖) ^ (k + l) := by ring

lemma sub (hf : PG f) (hg : PG g) : PG (fun t x => f t x - g t x) := by
  have h := hf.add ((const (n := n) (-1)).mul hg)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

lemma sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → (Fin n → ℝ) → ℝ} (h : ∀ i, PG (f i)) :
    PG (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (n := n) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

end PG

/-- Powers of `1 + ‖x‖` are Gaussian integrable. -/
lemma integrable_growth (n k : ℕ) :
    Integrable (fun x : Fin n → ℝ => (1 + ‖x‖) ^ k) (gaussVec n) := by
  have h1 : MemLp (fun x : Fin n → ℝ => x) (k : ENNReal) (gaussVec n) := by
    rw [memLp_pi_iff]
    intro i
    have h := memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (ENNReal.natCast_ne_top k)
    exact h.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  have h2 : MemLp (fun x : Fin n → ℝ => 1 + ‖x‖) (k : ENNReal) (gaussVec n) :=
    (memLp_const (1 : ℝ)).add h1.norm
  refine h2.integrable_norm_pow'.congr (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]

lemma PG.integrable {n : ℕ} {f : ℝ → (Fin n → ℝ) → ℝ} (h : PG f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hc : Continuous (f t)) : Integrable (f t) (gaussVec n) := by
  obtain ⟨C, hC, k, hb⟩ := h
  exact ((integrable_growth n k).const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb t ht x)

/-! ### Gaussian integration by parts -/

/-- Integration by parts for `N(0, 1)`: `E[G f(G)] = E[f'(G)]`. -/
lemma ibp_one {f f' : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (h1 : Integrable f (gaussianReal 0 1)) (h2 : Integrable (fun r => r * f r) (gaussianReal 0 1))
    (h3 : Integrable f' (gaussianReal 0 1)) :
    ∫ r, r * f r ∂gaussianReal 0 1 = ∫ r, f' r ∂gaussianReal 0 1 := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have key : ∀ g : ℝ → ℝ, Integrable g (gaussianReal 0 1) →
      Integrable fun r => g r * gaussianPDFReal 0 1 r := by
    intro g hg
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
    simpa only [toReal_gaussianPDF] using hg
  have hρ : ∀ r, HasDerivAt (gaussianPDFReal 0 1) (-(r * gaussianPDFReal 0 1 r)) r := by
    intro r
    have h0 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-r) r := by
      have h := (((hasDerivAt_id r).sub_const 0).pow 2).neg.div_const (2 * ((1 : NNReal) : ℝ))
      refine h.congr_deriv ?_
      simp
      ring
    rw [gaussianPDFReal_def]
    refine (h0.exp.const_mul _).congr_deriv ?_
    ring
  have hF : ∀ r, HasDerivAt (fun r => f r * gaussianPDFReal 0 1 r)
      (f' r * gaussianPDFReal 0 1 r - r * f r * gaussianPDFReal 0 1 r) r := by
    intro r
    refine ((hf r).mul (hρ r)).congr_deriv ?_
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hF ((key _ h3).sub (key _ h2)) (key _ h1)
  rw [integral_sub (key _ h3) (key _ h2)] at h0
  have e : ∀ g : ℝ → ℝ, ∫ r, g r ∂gaussianReal 0 1 = ∫ r, g r * gaussianPDFReal 0 1 r := by
    intro g
    rw [integral_gaussianReal_eq_integral_smul hv]
    exact integral_congr_ae (ae_of_all _ fun r => by simp only [smul_eq_mul]; ring)
  rw [e, e]
  linarith

/-- Integration by parts for `N(0, I_n)`: `E[G_m φ(G)] = E[∂_m φ(G)]`. -/
lemma ibp {n : ℕ} (m : Fin n) {φ φ' : (Fin n → ℝ) → ℝ}
    (hd : ∀ x r, HasDerivAt (fun r => φ (Function.update x m r)) (φ' (Function.update x m r)) r)
    (h1 : Integrable φ (gaussVec n)) (h2 : Integrable (fun x => x m * φ x) (gaussVec n))
    (h3 : Integrable φ' (gaussVec n)) :
    ∫ x, x m * φ x ∂gaussVec n = ∫ x, φ' x ∂gaussVec n := by
  cases n with
  | zero => exact m.elim0
  | succ k =>
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) m).symm
        ((gaussianReal 0 1).prod (gaussVec k)) (gaussVec (k + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) m).symm _
    have hes : ∀ p : ℝ × (Fin k → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) m).symm p =
          Function.update (m.insertNth (0 : ℝ) p.2 : Fin (k + 1) → ℝ) m p.1 := by
      intro p
      rw [Fin.update_insertNth]
      rfl
    have hint : ∀ G : (Fin (k + 1) → ℝ) → ℝ, Integrable G (gaussVec (k + 1)) →
        Integrable (fun p : ℝ × (Fin k → ℝ) =>
          G (Function.update (m.insertNth (0 : ℝ) p.2 : Fin (k + 1) → ℝ) m p.1))
          ((gaussianReal 0 1).prod (gaussVec k)) := by
      intro G hG
      have h := hmp.integrable_comp_of_integrable hG
      refine h.congr (ae_of_all _ fun p => ?_)
      simp only [Function.comp_apply, hes]
    have hI : ∀ G : (Fin (k + 1) → ℝ) → ℝ, Integrable G (gaussVec (k + 1)) →
        ∫ x, G x ∂gaussVec (k + 1) = ∫ z, ∫ r,
          G (Function.update (m.insertNth (0 : ℝ) z : Fin (k + 1) → ℝ) m r)
            ∂gaussianReal 0 1 ∂gaussVec k := by
      intro G hG
      rw [← integral_prod_symm _ (hint G hG), ← hmp.integral_comp']
      exact integral_congr_ae (ae_of_all _ fun p => by simp only [hes])
    rw [hI _ h2, hI _ h3]
    refine integral_congr_ae ?_
    filter_upwards [(hint _ h1).prod_left_ae, (hint _ h2).prod_left_ae, (hint _ h3).prod_left_ae]
      with z hz1 hz2 hz3
    simp only [Function.update_self] at hz2 ⊢
    exact ibp_one (hd (m.insertNth (0 : ℝ) z : Fin (k + 1) → ℝ)) hz1 hz2 hz3

end

section

/-! ### Polynomials: chain rule, commuting partial derivatives, degrees -/

/-- Real polynomials in `n` variables. -/
abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- Chain rule along a curve. -/
lemma hasDerivAt_eval {n : ℕ} (p : Pol n) {c : ℝ → Fin n → ℝ} {c' : Fin n → ℝ} {t : ℝ}
    (hc : ∀ i, HasDerivAt (fun r => c r i) (c' i) t) :
    HasDerivAt (fun r => MvPolynomial.eval (c r) p)
      (∑ i, c' i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine (hp.mul (hc i)).congr_deriv ?_
    have hX : ∀ j, MvPolynomial.eval (c t) (MvPolynomial.pderiv j (MvPolynomial.X i : Pol n)) =
        if j = i then 1 else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h)]; simp [h]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, hX]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_comm (c' i)]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by ring) rfl

lemma pderiv_comm {n : ℕ} (i j : Fin n) (p : Pol n) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    have hX : ∀ a b : Fin n, MvPolynomial.pderiv a (MvPolynomial.pderiv b
        (MvPolynomial.X k : Pol n)) = 0 := by
      intro a b
      by_cases h : k = b
      · subst h; simp
      · rw [MvPolynomial.pderiv_X_of_ne h, map_zero]
    simp only [MvPolynomial.pderiv_mul, map_add, hp, hX, mul_zero]
    ring

lemma totalDegree_pderiv_le {n : ℕ} (i : Fin n) {p : Pol n} {d : ℕ} (h : p.totalDegree ≤ d + 1) :
    (MvPolynomial.pderiv i p).totalDegree ≤ d := by
  classical
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm' : m + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
  have h1 := (MvPolynomial.le_totalDegree hm').trans h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  omega

lemma pderiv_eq_zero {n : ℕ} (i : Fin n) {p : Pol n} (h : p.totalDegree = 0) :
    MvPolynomial.pderiv i p = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h, MvPolynomial.pderiv_C]

/-! ### The Laplacian and its powers -/

/-- The Laplacian on polynomials. -/
def lap {n : ℕ} : Pol n →ₗ[ℝ] Pol n :=
  ∑ i, (MvPolynomial.pderiv i).toLinearMap ∘ₗ (MvPolynomial.pderiv i).toLinearMap

lemma lap_apply {n : ℕ} (p : Pol n) :
    lap p = ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) := by
  simp [lap, LinearMap.sum_apply]

lemma lap_pderiv {n : ℕ} (m : Fin n) (p : Pol n) :
    lap (MvPolynomial.pderiv m p) = MvPolynomial.pderiv m (lap p) := by
  rw [lap_apply, lap_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_comm i m p, pderiv_comm i m]

lemma lap_pow_pderiv {n : ℕ} (m : Fin n) (k : ℕ) (p : Pol n) :
    (lap ^ k) (MvPolynomial.pderiv m p) = MvPolynomial.pderiv m ((lap ^ k) p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, lap_pderiv, ih]

lemma lap_nilpotent {n : ℕ} (d : ℕ) :
    ∀ p : Pol n, p.totalDegree ≤ d → (lap ^ (d + 1)) p = 0 := by
  induction d with
  | zero =>
    intro p hp
    rw [zero_add, pow_one, lap_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pderiv_eq_zero i (Nat.le_zero.1 hp), map_zero]
  | succ d ih =>
    intro p hp
    rw [pow_succ, Module.End.mul_apply]
    refine ih _ ?_
    rw [lap_apply]
    refine (MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_)
    exact (totalDegree_pderiv_le i ((totalDegree_pderiv_le i hp).trans (Nat.le_succ d)))

lemma lap_pow_eq_zero {n : ℕ} {p : Pol n} {K : ℕ} (h : p.totalDegree < K) : (lap ^ K) p = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  exact lap_nilpotent m p (by omega)

/-! ### The heat flow along the interpolation -/

/-- `A y s K p t x = ∑_{k<K} (s² (1 - t²)/2)^k / k! · (Δ^k p)(y + s t x)`: the heat flow of `p` at
time `s² (1 - t²)`, evaluated at `y + s t x`. -/
def A {n : ℕ} (y : Fin n → ℝ) (s : ℝ) (K : ℕ) (p : Pol n) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (s ^ 2 * (1 - t ^ 2) / 2) ^ k / (k.factorial : ℝ) *
    MvPolynomial.eval (y + (s * t) • x) ((lap ^ k) p)

variable {n : ℕ} {y : Fin n → ℝ} {s : ℝ} {K : ℕ}

lemma A_sum (p : Fin n → Pol n) (t : ℝ) (x : Fin n → ℝ) :
    A y s K (∑ m, p m) t x = ∑ m, A y s K (p m) t x := by
  unfold A
  simp only [map_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma A_one (p : Pol n) (hK : 0 < K) (x : Fin n → ℝ) :
    A y s K p 1 x = MvPolynomial.eval (y + s • x) p := by
  unfold A
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_range.2 hK) h

lemma A_zero (p : Pol n) (x : Fin n → ℝ) : A y s K p 0 x = A y s K p 0 0 := by
  unfold A
  simp

/-- The time derivative of the heat flow along the interpolation. -/
lemma hasDerivAt_A {p : Pol n} (hK : (lap ^ K) p = 0) (t : ℝ) (x : Fin n → ℝ) :
    HasDerivAt (fun t => A y s K p t x)
      (s * ∑ m, x m * A y s K (MvPolynomial.pderiv m p) t x - s ^ 2 * t * A y s K (lap p) t x)
      t := by
  have hc : ∀ k : ℕ, HasDerivAt (fun t : ℝ => (s ^ 2 * (1 - t ^ 2) / 2) ^ k / (k.factorial : ℝ))
      ((k : ℝ) * (s ^ 2 * (1 - t ^ 2) / 2) ^ (k - 1) * (-(s ^ 2 * t)) / (k.factorial : ℝ)) t := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ => s ^ 2 * (1 - t ^ 2) / 2) (-(s ^ 2 * t)) t := by
      have h := (((hasDerivAt_id t).pow 2).const_sub 1 |>.const_mul (s ^ 2)).div_const 2
      refine (h.congr_deriv ?_)
      simp
      ring
    exact (h1.pow k).div_const _
  have he : ∀ k : ℕ, HasDerivAt
      (fun t : ℝ => MvPolynomial.eval (y + (s * t) • x) ((lap ^ k) p))
      (∑ m, s * x m * MvPolynomial.eval (y + (s * t) • x)
        ((lap ^ k) (MvPolynomial.pderiv m p))) t := by
    intro k
    simp only [lap_pow_pderiv]
    refine hasDerivAt_eval _ fun i => ?_
    have h := (((hasDerivAt_id t).const_mul s).mul_const (x i)).const_add (y i)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    · simp
    · simp
  have hsum := HasDerivAt.fun_sum (u := Finset.range K) fun k _ => (hc k).mul (he k)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∑ k ∈ Finset.range K, (s ^ 2 * (1 - t ^ 2) / 2) ^ k / (k.factorial : ℝ) *
      ∑ m, s * x m * MvPolynomial.eval (y + (s * t) • x) ((lap ^ k) (MvPolynomial.pderiv m p)) =
      s * ∑ m, x m * A y s K (MvPolynomial.pderiv m p) t x := by
    unfold A
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∑ k ∈ Finset.range K, ((k : ℝ) * (s ^ 2 * (1 - t ^ 2) / 2) ^ (k - 1) *
      (-(s ^ 2 * t)) / (k.factorial : ℝ)) *
        MvPolynomial.eval (y + (s * t) • x) ((lap ^ k) p) =
      -(s ^ 2 * t * A y s K (lap p) t x) := by
    unfold A
    rcases K with _ | K
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have hlast : (lap ^ K) (lap p) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ, hK]
      rw [hlast, map_zero, mul_zero, add_zero]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hf : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2 : (k.factorial : ℝ) ≠ 0 := by positivity
      rw [pow_succ (lap : Pol n →ₗ[ℝ] Pol n) k, Module.End.mul_apply, hf, Nat.add_sub_cancel]
      push_cast
      field_simp
  rw [h1, h2]
  ring

/-- The spatial derivative of the heat flow along the interpolation. -/
lemma hasDerivAt_A_update (p : Pol n) (t : ℝ) (x : Fin n → ℝ) (m : Fin n) (r : ℝ) :
    HasDerivAt (fun r => A y s K p t (Function.update x m r))
      (s * t * A y s K (MvPolynomial.pderiv m p) t (Function.update x m r)) r := by
  have he : ∀ k : ℕ, HasDerivAt
      (fun r : ℝ => MvPolynomial.eval (y + (s * t) • Function.update x m r) ((lap ^ k) p))
      (s * t * MvPolynomial.eval (y + (s * t) • Function.update x m r)
        ((lap ^ k) (MvPolynomial.pderiv m p))) r := by
    intro k
    have h : HasDerivAt
        (fun r : ℝ => MvPolynomial.eval (y + (s * t) • Function.update x m r) ((lap ^ k) p))
        (∑ i, (if i = m then s * t else 0) *
          MvPolynomial.eval (y + (s * t) • Function.update x m r)
            (MvPolynomial.pderiv i ((lap ^ k) p))) r := by
      refine hasDerivAt_eval _ fun i => ?_
      by_cases hi : i = m
      · subst hi
        have h := ((hasDerivAt_id r).const_mul (s * t)).const_add (y i)
        refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
        · simp
        · simp
      · refine (hasDerivAt_const r (y i + s * t * x i)).congr_deriv ?_ |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r => ?_)
        · simp [hi]
        · simp [hi]
    refine h.congr_deriv ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, lap_pow_pderiv]
  have hsum := HasDerivAt.fun_sum (u := Finset.range K) fun k _ =>
    (he k).const_mul ((s ^ 2 * (1 - t ^ 2) / 2) ^ k / (k.factorial : ℝ))
  refine hsum.congr_deriv ?_
  unfold A
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma continuous_A (p : Pol n) (t : ℝ) : Continuous fun x => A y s K p t x := by
  unfold A
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact (MvPolynomial.continuous_eval _).comp (continuous_const.add (continuous_id.const_smul (s * t)))

lemma continuous_A_time (p : Pol n) (x : Fin n → ℝ) : Continuous fun t => A y s K p t x := by
  unfold A
  refine continuous_finsetSum _ fun k _ => Continuous.mul (by fun_prop) ?_
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const))

end

section

variable {n : ℕ} {y : Fin n → ℝ} {s : ℝ} {K : ℕ}

/-! ### The interpolation formula -/

lemma pg_eval (y : Fin n → ℝ) (s : ℝ) (p : Pol n) :
    PG (fun t x => MvPolynomial.eval (y + (s * t) • x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using PG.const (n := n) a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    have h : PG (fun t (x : Fin n → ℝ) => y i + (s * t) * x i) := by
      refine (PG.const (y i)).add (PG.mul ?_ (PG.coord i))
      refine PG.of_bdd (C := |s|) fun t ht _ => ?_
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg s) ht.2
    simpa using h

lemma integrable_eval (y : Fin n → ℝ) (s : ℝ) (p : Pol n) :
    Integrable (fun x => MvPolynomial.eval (y + s • x) p) (gaussVec n) := by
  have h := (pg_eval y s p).integrable (t := 1) ⟨zero_le_one, le_rfl⟩
    ((MvPolynomial.continuous_eval _).comp
      (continuous_const.add (continuous_id.const_smul (s * 1))))
  simpa only [mul_one] using h

lemma pg_A (p : Pol n) : PG (fun t x => A y s K p t x) := by
  unfold A
  refine PG.sum _ fun k => PG.mul ?_ (pg_eval y s _)
  refine PG.of_bdd (C := (s ^ 2 / 2) ^ k / (k.factorial : ℝ)) fun t ht _ => ?_
  have h0 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
  have h1 : 0 ≤ s ^ 2 * (1 - t ^ 2) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg s) (by linarith)) zero_le_two
  rw [abs_of_nonneg (div_nonneg (pow_nonneg h1 k) (Nat.cast_nonneg _))]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ h1 ?_ k) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg t)]

/-- **Interpolation.** For `h(t) = E Φ(A_t p (G))`, with `A_t p` the heat flow of `p` at time
`s² (1 - t²)`, the second-order terms cancel by the heat equation and integration by parts, and
`h'(t) = s² t · E[Φ''(A_t p) ∑_m (A_t ∂_m p)²]`. -/
theorem interp (y : Fin n → ℝ) (s : ℝ) (K : ℕ) (p : Pol n) (hK : (lap ^ K) p = 0)
    (Φ Φ' Φ'' : ℝ → ℝ) (S : Set ℝ) (C : ℝ)
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, A y s K p t x ∈ S)
    (hΦ : ∀ u ∈ S, HasDerivAt Φ (Φ' u) u) (hΦ' : ∀ u ∈ S, HasDerivAt Φ' (Φ'' u) u)
    (hc'' : ContinuousOn Φ'' S) (hb : PG (fun t x => Φ (A y s K p t x)))
    (hb' : ∀ u ∈ S, |Φ' u| ≤ C) (hb'' : ∀ u ∈ S, |Φ'' u| ≤ C) :
    ContinuousOn (fun t => ∫ x, Φ (A y s K p t x) ∂gaussVec n) (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => ∫ x, Φ (A y s K p t x) ∂gaussVec n)
      (∫ x, s ^ 2 * t * (Φ'' (A y s K p t x) *
        ∑ m, A y s K (MvPolynomial.pderiv m p) t x ^ 2) ∂gaussVec n) t := by
  have hΦc : ContinuousOn Φ S := fun u hu => (hΦ u hu).continuousAt.continuousWithinAt
  have hΦ'c : ContinuousOn Φ' S := fun u hu => (hΦ' u hu).continuousAt.continuousWithinAt
  have hcomp : ∀ {f : ℝ → ℝ}, ContinuousOn f S → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous fun x => f (A y s K p t x) := fun hf t ht =>
    hf.comp_continuous (continuous_A p t) (hS t ht)
  have pg' : PG (fun t x => Φ' (A y s K p t x)) := PG.of_bdd fun t ht x => hb' _ (hS t ht x)
  have pg'' : PG (fun t x => Φ'' (A y s K p t x)) := PG.of_bdd fun t ht x => hb'' _ (hS t ht x)
  constructor
  · obtain ⟨D, hD, k, hbd⟩ := hb
    refine continuousOn_of_dominated (bound := fun x => D * (1 + ‖x‖) ^ k) ?_ ?_ ?_ ?_
    · exact fun t ht => (hcomp hΦc t ht).aestronglyMeasurable
    · exact fun t ht => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbd t ht x
    · exact (integrable_growth n k).const_mul D
    · exact ae_of_all _ fun x =>
        hΦc.comp (continuous_A_time p x).continuousOn fun t ht => hS t ht x
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
  -- the pointwise time derivative
  obtain ⟨dF, hdF⟩ : ∃ dF : ℝ → (Fin n → ℝ) → ℝ, dF = fun t x => Φ' (A y s K p t x) *
      (s * ∑ m, x m * A y s K (MvPolynomial.pderiv m p) t x -
        s ^ 2 * t * A y s K (lap p) t x) := ⟨_, rfl⟩
  have pgt : PG (fun t (_ : Fin n → ℝ) => s ^ 2 * t) := by
    refine PG.of_bdd (C := s ^ 2) fun t ht _ => ?_
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg s) ht.1)]
    exact mul_le_of_le_one_right (sq_nonneg s) ht.2
  have pgdF : PG dF := by
    rw [hdF]
    exact pg'.mul (((PG.const s).mul
      (PG.sum Finset.univ fun m => (PG.coord m).mul (pg_A _))).sub (pgt.mul (pg_A _)))
  have hcsum : ∀ t, Continuous fun x : Fin n → ℝ =>
      ∑ m, x m * A y s K (MvPolynomial.pderiv m p) t x := fun t =>
    continuous_finsetSum _ fun m _ => (continuous_apply m).mul (continuous_A _ t)
  have hdFc : Continuous (dF t) := by
    rw [hdF]
    exact (hcomp hΦ'c t ht').mul ((continuous_const.mul (hcsum t)).sub
      (continuous_const.mul (continuous_A _ t)))
  have hder : HasDerivAt (fun t => ∫ x, Φ (A y s K p t x) ∂gaussVec n)
      (∫ x, dF t x ∂gaussVec n) t := by
    obtain ⟨D, hD, k, hbd⟩ := pgdF
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t x => Φ (A y s K p t x)) (F' := dF) (s := Set.Ioo (0 : ℝ) 1)
      (bound := fun x => D * (1 + ‖x‖) ^ k) (Ioo_mem_nhds ht.1 ht.2) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      exact (hcomp hΦc r (Set.Ioo_subset_Icc_self hr)).aestronglyMeasurable
    · exact hb.integrable ht' (hcomp hΦc t ht')
    · exact hdFc.aestronglyMeasurable
    · exact ae_of_all _ fun x r hr => by
        rw [Real.norm_eq_abs]; exact hbd r (Set.Ioo_subset_Icc_self hr) x
    · exact (integrable_growth n k).const_mul D
    · refine ae_of_all _ fun x r hr => ?_
      rw [hdF]
      exact (hΦ _ (hS r (Set.Ioo_subset_Icc_self hr) x)).comp r (hasDerivAt_A hK r x)
  refine hder.congr_deriv ?_
  -- integration by parts in every coordinate
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin n → (Fin n → ℝ) → ℝ, φ = fun m x =>
      Φ' (A y s K p t x) * A y s K (MvPolynomial.pderiv m p) t x := ⟨_, rfl⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : Fin n → (Fin n → ℝ) → ℝ, φ' = fun m x =>
      Φ'' (A y s K p t x) * (s * t * A y s K (MvPolynomial.pderiv m p) t x) *
        A y s K (MvPolynomial.pderiv m p) t x + Φ' (A y s K p t x) *
        (s * t * A y s K (MvPolynomial.pderiv m (MvPolynomial.pderiv m p)) t x) := ⟨_, rfl⟩
  have i0 : ∀ m, Integrable (φ m) (gaussVec n) := fun m => by
    rw [hφ]
    exact (pg'.mul (pg_A (MvPolynomial.pderiv m p))).integrable ht'
      ((hcomp hΦ'c t ht').mul (continuous_A _ t))
  have i1 : ∀ m, Integrable (fun x => x m * φ m x) (gaussVec n) := fun m => by
    rw [hφ]
    exact ((PG.coord m).mul (pg'.mul (pg_A (MvPolynomial.pderiv m p)))).integrable ht'
      ((continuous_apply m).mul ((hcomp hΦ'c t ht').mul (continuous_A _ t)))
  have pgst : PG (fun t (_ : Fin n → ℝ) => s * t) := by
    refine PG.of_bdd (C := |s|) fun t ht _ => ?_
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg s) ht.2
  have i2 : ∀ m, Integrable (φ' m) (gaussVec n) := fun m => by
    rw [hφ']
    exact (((pg''.mul (pgst.mul (pg_A (MvPolynomial.pderiv m p)))).mul
      (pg_A (MvPolynomial.pderiv m p))).add (pg'.mul (pgst.mul
        (pg_A (MvPolynomial.pderiv m (MvPolynomial.pderiv m p)))))).integrable ht'
      ((((hcomp hc'' t ht').mul (continuous_const.mul (continuous_A _ t))).mul
        (continuous_A _ t)).add ((hcomp hΦ'c t ht').mul
          (continuous_const.mul (continuous_A _ t))))
  have i3 : Integrable (fun x => s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x))
      (gaussVec n) :=
    (pgt.mul (pg'.mul (pg_A (lap p)))).integrable ht'
      (continuous_const.mul ((hcomp hΦ'c t ht').mul (continuous_A _ t)))
  have hibp : ∀ m, ∫ x, x m * φ m x ∂gaussVec n = ∫ x, φ' m x ∂gaussVec n := by
    intro m
    refine ibp m (fun x r => ?_) (i0 m) (i1 m) (i2 m)
    rw [hφ, hφ']
    exact ((hΦ' _ (hS t ht' _)).comp r (hasDerivAt_A_update p t x m r)).mul
      (hasDerivAt_A_update (MvPolynomial.pderiv m p) t x m r)
  calc ∫ x, dF t x ∂gaussVec n
      = ∫ x, (s * ∑ m, x m * φ m x -
          s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x)) ∂gaussVec n := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [hdF, hφ, Finset.mul_sum, mul_sub]
        refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun m _ => by ring) (by ring)
    _ = s * ∑ m, ∫ x, x m * φ m x ∂gaussVec n -
          ∫ x, s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x) ∂gaussVec n := by
        rw [integral_sub ((integrable_finsetSum _ fun m _ => i1 m).const_mul s) i3,
          integral_const_mul s, integral_finsetSum _ fun m _ => i1 m]
    _ = s * ∑ m, ∫ x, φ' m x ∂gaussVec n -
          ∫ x, s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x) ∂gaussVec n := by
        rw [Finset.sum_congr rfl fun m _ => hibp m]
    _ = ∫ x, (s * ∑ m, φ' m x -
          s ^ 2 * t * (Φ' (A y s K p t x) * A y s K (lap p) t x)) ∂gaussVec n := by
        rw [integral_sub ((integrable_finsetSum _ fun m _ => i2 m).const_mul s) i3,
          integral_const_mul s, integral_finsetSum _ fun m _ => i2 m]
    _ = ∫ x, s ^ 2 * t * (Φ'' (A y s K p t x) *
          ∑ m, A y s K (MvPolynomial.pderiv m p) t x ^ 2) ∂gaussVec n := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have e1 : ∑ m, φ' m x = s * t * (Φ'' (A y s K p t x) *
            ∑ m, A y s K (MvPolynomial.pderiv m p) t x ^ 2) + s * t * (Φ' (A y s K p t x) *
            ∑ m, A y s K (MvPolynomial.pderiv m (MvPolynomial.pderiv m p)) t x) := by
          rw [hφ', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => by ring
        simp only [e1, lap_apply, A_sum]
        ring

/-! ### The heat flow as a Gaussian average -/

/-- `E p(y + s G) = ∑_k (s²/2)^k/k! (Δ^k p)(y)`. -/
theorem integral_eval (y : Fin n → ℝ) (s : ℝ) {K : ℕ} {p : Pol n} (hK0 : 0 < K)
    (hK : (lap ^ K) p = 0) :
    ∫ x, MvPolynomial.eval (y + s • x) p ∂gaussVec n = A y s K p 0 0 := by
  obtain ⟨hc, hd⟩ := interp y s K p hK (fun u => u) (fun _ => 1) (fun _ => 0) Set.univ 1
    (fun _ _ _ => Set.mem_univ _) (fun u _ => hasDerivAt_id' u) (fun u _ => hasDerivAt_const u 1)
    continuousOn_const (pg_A p) (fun _ _ => by simp) (fun _ _ => by simp)
  obtain ⟨c, _, hc2⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one hc hd
  simp only [zero_mul, mul_zero, integral_zero, sub_zero, div_one] at hc2
  have h1 : ∫ x, A y s K p 1 x ∂gaussVec n = ∫ x, A y s K p 0 x ∂gaussVec n := by linarith
  simp only [A_one p hK0] at h1
  rw [h1, integral_congr_ae (ae_of_all _ fun x => A_zero p x)]
  simp

lemma A_eq_integral {p : Pol n} (hK0 : 0 < K) (hK : (lap ^ K) p = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → ℝ) :
    A y s K p t x = ∫ z, MvPolynomial.eval ((y + (s * t) • x) + (s * Real.sqrt (1 - t ^ 2)) • z) p
      ∂gaussVec n := by
  have h1 : 0 ≤ 1 - t ^ 2 := by linarith [pow_le_one₀ (n := 2) ht.1 ht.2]
  rw [integral_eval _ _ hK0 hK]
  unfold A
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, Real.sq_sqrt h1]
  simp

/-! ### The inverse second moment of a positive polynomial with bounded logarithmic gradient -/

/-- If `P ≥ c₀ > 0` and `|∇P|² ≤ L P²`, then `E P(y + sG)^{-2} ≤ e^{3 L s²} (E P(y + sG))^{-2}`. -/
theorem inv_sq_bound (P : Pol n) {c₀ L : ℝ} (hc₀ : 0 < c₀)
    (hP : ∀ x, c₀ ≤ MvPolynomial.eval x P)
    (hL : ∀ x, ∑ m, MvPolynomial.eval x (MvPolynomial.pderiv m P) ^ 2 ≤
      L * MvPolynomial.eval x P ^ 2) (y : Fin n → ℝ) (s : ℝ) :
    ∫ x, ((MvPolynomial.eval (y + s • x) P)⁻¹) ^ 2 ∂gaussVec n ≤
      Real.exp (3 * L * s ^ 2) *
        ((∫ x, MvPolynomial.eval (y + s • x) P ∂gaussVec n)⁻¹) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 < K ∧ (lap ^ K) P = 0 :=
    ⟨P.totalDegree + 1, Nat.succ_pos _, lap_pow_eq_zero (Nat.lt_succ_self _)⟩
  have hKm : ∀ m, (lap ^ K) (MvPolynomial.pderiv m P) = 0 := fun m => by
    rw [lap_pow_pderiv, hK, map_zero]
  -- the heat flow stays above `c₀`
  have hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, c₀ ≤ A y s K P t x := by
    intro t ht x
    rw [A_eq_integral hK0 hK ht x]
    calc c₀ = ∫ _, c₀ ∂gaussVec n := by simp
      _ ≤ _ := integral_mono (integrable_const _) (integrable_eval _ _ P) fun z => hP _
  -- and keeps the logarithmic gradient bound
  have hgrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2 ≤ L * A y s K P t x ^ 2 := by
    intro t ht x
    obtain ⟨a, ha⟩ : ∃ a, a = A y s K P t x := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin n → ℝ, b = fun m => A y s K (MvPolynomial.pderiv m P) t x :=
      ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : (Fin n → ℝ) → Fin n → ℝ, w = fun z =>
      (y + (s * t) • x) + (s * Real.sqrt (1 - t ^ 2)) • z := ⟨_, rfl⟩
    have ha0 : 0 < a := ha ▸ lt_of_lt_of_le hc₀ (hA t ht x)
    have ha1 : a = ∫ z, MvPolynomial.eval (w z) P ∂gaussVec n := by
      rw [ha, hw, A_eq_integral hK0 hK ht x]
    have hb1 : ∀ m, b m = ∫ z, MvPolynomial.eval (w z) (MvPolynomial.pderiv m P)
        ∂gaussVec n := fun m => by
      rw [hb, hw]; exact A_eq_integral hK0 (hKm m) ht x
    have hiP : Integrable (fun z => MvPolynomial.eval (w z) P) (gaussVec n) := by
      rw [hw]; exact integrable_eval _ _ _
    have him : ∀ m, Integrable (fun z => MvPolynomial.eval (w z) (MvPolynomial.pderiv m P))
        (gaussVec n) := fun m => by rw [hw]; exact integrable_eval _ _ _
    obtain ⟨G, hG⟩ : ∃ G, G = ∑ m, b m ^ 2 := ⟨_, rfl⟩
    have hpt : ∀ z, 2 * ∑ m, b m * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) ≤
        (G / a + a * L) * MvPolynomial.eval (w z) P := by
      intro z
      have he : 0 < MvPolynomial.eval (w z) P := lt_of_lt_of_le hc₀ (hP _)
      obtain ⟨e, he'⟩ : ∃ e, e = MvPolynomial.eval (w z) P := ⟨_, rfl⟩
      rw [← he'] at he ⊢
      have h1 : ∀ m, 2 * (b m * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P)) ≤
          e / a * b m ^ 2 + a / e * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) ^ 2 := by
        intro m
        obtain ⟨d, hd⟩ : ∃ d, d = MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) := ⟨_, rfl⟩
        rw [← hd]
        have h2 : e / a * b m ^ 2 + a / e * d ^ 2 - 2 * (b m * d) =
            (e * b m - a * d) ^ 2 / (a * e) := by
          field_simp
          ring
        have h3 : 0 ≤ (e * b m - a * d) ^ 2 / (a * e) := by positivity
        linarith
      calc 2 * ∑ m, b m * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P)
          = ∑ m, 2 * (b m * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P)) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ m, (e / a * b m ^ 2 +
              a / e * MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) ^ 2) :=
            Finset.sum_le_sum fun m _ => h1 m
        _ = e / a * G + a / e *
              ∑ m, MvPolynomial.eval (w z) (MvPolynomial.pderiv m P) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hG]
        _ ≤ e / a * G + a / e * (L * e ^ 2) := by
            have h4 := hL (w z)
            rw [← he'] at h4
            have h5 : 0 ≤ a / e := by positivity
            linarith [mul_le_mul_of_nonneg_left h4 h5]
        _ = (G / a + a * L) * e := by field_simp
    have hint := integral_mono ((integrable_finsetSum Finset.univ fun m _ =>
      (him m).const_mul (b m)).const_mul 2) (hiP.const_mul (G / a + a * L)) hpt
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun m _ =>
      (him m).const_mul (b m)] at hint
    simp only [integral_const_mul, ← hb1, ← ha1] at hint
    have e1 : ∑ m, b m * b m = G := by rw [hG]; exact Finset.sum_congr rfl fun m _ => by ring
    have e2 : (G / a + a * L) * a = G + L * a ^ 2 := by field_simp
    rw [e1, e2] at hint
    have hfin : ∑ m, b m ^ 2 ≤ L * a ^ 2 := by rw [← hG]; linarith
    rw [hb, ha] at hfin
    exact hfin
  -- the interpolation with `Φ(u) = u^{-2}`
  have hpos : ∀ u ∈ Set.Ici c₀, (0 : ℝ) < u := fun u hu => lt_of_lt_of_le hc₀ hu
  have hinv : ∀ u ∈ Set.Ici c₀, 0 ≤ u⁻¹ ∧ u⁻¹ ≤ c₀⁻¹ := fun u hu =>
    ⟨inv_nonneg.2 (hpos u hu).le, inv_anti₀ hc₀ hu⟩
  have hc₀' : 0 < c₀⁻¹ := inv_pos.2 hc₀
  have hΦ : ∀ u ∈ Set.Ici c₀, HasDerivAt (fun u : ℝ => u⁻¹ ^ 2) (-2 * u⁻¹ ^ 3) u := by
    intro u hu
    refine ((hasDerivAt_inv (hpos u hu).ne').pow 2).congr_deriv ?_
    have := (hpos u hu).ne'
    norm_num
    field_simp
  have hΦ' : ∀ u ∈ Set.Ici c₀, HasDerivAt (fun u : ℝ => -2 * u⁻¹ ^ 3) (6 * u⁻¹ ^ 4) u := by
    intro u hu
    refine (((hasDerivAt_inv (hpos u hu).ne').pow 3).const_mul (-2)).congr_deriv ?_
    have := (hpos u hu).ne'
    norm_num
    field_simp
    norm_num
  have hcont : ContinuousOn (fun u : ℝ => 6 * u⁻¹ ^ 4) (Set.Ici c₀) :=
    continuousOn_const.mul ((continuousOn_inv₀.mono fun u hu => (hpos u hu).ne').pow 4)
  have pgΦ : PG (fun t x => (A y s K P t x)⁻¹ ^ 2) := by
    refine PG.of_bdd (C := c₀⁻¹ ^ 2) fun t ht x => ?_
    have h := hinv _ (hA t ht x)
    rw [abs_of_nonneg (pow_nonneg h.1 2)]
    exact pow_le_pow_left₀ h.1 h.2 2
  obtain ⟨hcts, hder⟩ := interp y s K P hK (fun u => u⁻¹ ^ 2) (fun u => -2 * u⁻¹ ^ 3)
    (fun u => 6 * u⁻¹ ^ 4) (Set.Ici c₀) (2 * c₀⁻¹ ^ 3 + 6 * c₀⁻¹ ^ 4) hA hΦ hΦ' hcont pgΦ
    (fun u hu => by
      have h := hinv u hu
      have h2 : |(-2 : ℝ)| = 2 := by norm_num
      rw [abs_mul, h2, abs_of_nonneg (pow_nonneg h.1 3)]
      have h3 := pow_le_pow_left₀ h.1 h.2 3
      have h4 : 0 ≤ c₀⁻¹ ^ 4 := by positivity
      linarith)
    (fun u hu => by
      have h := hinv u hu
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg h.1 4))]
      have h3 := pow_le_pow_left₀ h.1 h.2 4
      have h4 : 0 ≤ c₀⁻¹ ^ 3 := by positivity
      linarith)
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, H = fun t => ∫ x, (A y s K P t x)⁻¹ ^ 2 ∂gaussVec n := ⟨_, rfl⟩
  have hH' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ d, HasDerivAt H d t ∧ d ≤ 6 * L * s ^ 2 * t * H t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    refine ⟨_, hH ▸ hder t ht, ?_⟩
    have hAne : ∀ x, A y s K P t x ≠ 0 := fun x => (lt_of_lt_of_le hc₀ (hA t ht' x)).ne'
    have hAc : Continuous fun x => (A y s K P t x)⁻¹ := (continuous_A P t).inv₀ hAne
    have i1 : Integrable (fun x => (A y s K P t x)⁻¹ ^ 2) (gaussVec n) :=
      pgΦ.integrable ht' (hAc.pow 2)
    have pg4 : PG (fun t x => 6 * (A y s K P t x)⁻¹ ^ 4) := by
      refine PG.of_bdd (C := 6 * c₀⁻¹ ^ 4) fun t ht x => ?_
      have h := hinv _ (hA t ht x)
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg h.1 4))]
      have h3 := pow_le_pow_left₀ h.1 h.2 4
      linarith
    have pgt : PG (fun t (_ : Fin n → ℝ) => s ^ 2 * t) := by
      refine PG.of_bdd (C := s ^ 2) fun t ht _ => ?_
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg s) ht.1)]
      exact mul_le_of_le_one_right (sq_nonneg s) ht.2
    have pgsq : PG (fun t x => ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2) := by
      refine PG.sum _ fun m => ?_
      simpa only [sq] using (pg_A (MvPolynomial.pderiv m P)).mul (pg_A (MvPolynomial.pderiv m P))
    have i2 : Integrable (fun x => s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4 *
        ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2)) (gaussVec n) :=
      (pgt.mul (pg4.mul pgsq)).integrable ht' (continuous_const.mul
        ((continuous_const.mul (hAc.pow 4)).mul
          (continuous_finsetSum _ fun m _ => (continuous_A _ t).pow 2)))
    have hmono := integral_mono i2 (i1.const_mul (6 * L * s ^ 2 * t)) fun x => by
      have hx := hgrad t ht' x
      have hne := hAne x
      have h0 : 0 ≤ s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4) := by
        have := ht.1.le
        positivity
      calc s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4 *
            ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2)
          = s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4) *
            ∑ m, A y s K (MvPolynomial.pderiv m P) t x ^ 2 := by ring
        _ ≤ s ^ 2 * t * (6 * (A y s K P t x)⁻¹ ^ 4) * (L * A y s K P t x ^ 2) :=
            mul_le_mul_of_nonneg_left hx h0
        _ = 6 * L * s ^ 2 * t * (A y s K P t x)⁻¹ ^ 2 := by
            field_simp
    rw [integral_const_mul (6 * L * s ^ 2 * t)] at hmono
    rw [hH]
    exact hmono
  -- Grönwall: `t ↦ e^{-3 L s² t²} H(t)` is antitone
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-(3 * L * s ^ 2 * t ^ 2)))
      (Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * (-(6 * L * s ^ 2 * t))) t := by
    intro t
    refine HasDerivAt.exp ?_
    refine (((hasDerivAt_pow 2 t).const_mul (3 * L * s ^ 2)).neg).congr_deriv ?_
    norm_num
    ring
  have hanti : AntitoneOn (fun t => Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * H t) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · refine ContinuousOn.mul (Continuous.continuousOn ?_) (hH ▸ hcts)
      exact continuous_iff_continuousAt.2 fun t => (hexp t).continuousAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, _⟩ := hH' t ht
      exact ((hexp t).mul hd).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hd'⟩ := hH' t ht
      have hdd := ((hexp t).mul hd).deriv
      have hfun : (fun t => Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * H t) =
        (fun t => Real.exp (-(3 * L * s ^ 2 * t ^ 2))) * H := rfl
      rw [hfun, hdd]
      have he := Real.exp_pos (-(3 * L * s ^ 2 * t ^ 2))
      have : Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * (-(6 * L * s ^ 2 * t)) * H t +
          Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * d =
          Real.exp (-(3 * L * s ^ 2 * t ^ 2)) * (d - 6 * L * s ^ 2 * t * H t) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
  have hfinal := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
    zero_le_one
  simp only [one_pow, mul_one, zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero,
    one_mul] at hfinal
  have h1 : H 1 = ∫ x, ((MvPolynomial.eval (y + s • x) P)⁻¹) ^ 2 ∂gaussVec n := by
    rw [hH]
    simp only [A_one P hK0]
  have h0 : H 0 = ((∫ x, MvPolynomial.eval (y + s • x) P ∂gaussVec n)⁻¹) ^ 2 := by
    rw [hH, integral_eval y s hK0 hK]
    simp only [A_zero P (K := K) (y := y) (s := s)]
    simp
  rw [← h1, ← h0]
  have hee : Real.exp (3 * L * s ^ 2) * Real.exp (-(3 * L * s ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc H 1 = Real.exp (3 * L * s ^ 2) * (Real.exp (-(3 * L * s ^ 2)) * H 1) := by
        rw [← mul_assoc, hee, one_mul]
    _ ≤ Real.exp (3 * L * s ^ 2) * H 0 :=
        mul_le_mul_of_nonneg_left hfinal (Real.exp_pos _).le

end

end

end GaussMixGated.ExactReal.JetMomentsProof

end

/-! ## Part `P41_Inv2` -/

section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Finset

/-! # The inverse moment of one quadratic block -/

theorem viewLaw_eq_map (d : ℕ) (u : Fin d → ℝ) {s2 : ℝ} (hs2 : 0 ≤ s2) :
    viewLaw d u s2 = (gaussVec d).map (fun x => u + Real.sqrt s2 • x) := by
  have h1 : (fun x : Fin d → ℝ => u + Real.sqrt s2 • x) =
      fun x i => (fun (i : Fin d) (t : ℝ) => u i + Real.sqrt s2 * t) i (x i) := by
    funext x i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsf : ∀ i : Fin d,
      SigmaFinite ((gaussianReal 0 1).map (fun t : ℝ => u i + Real.sqrt s2 * t)) := by
    intro i
    have := Measure.isProbabilityMeasure_map (μ := gaussianReal 0 1)
      (f := fun t : ℝ => u i + Real.sqrt s2 * t) (by fun_prop)
    infer_instance
  rw [h1]
  unfold gaussVec viewLaw
  rw [Measure.pi_map_pi (hμ := hsf) (fun i => by fun_prop)]
  congr 1
  funext i
  have e : (fun t : ℝ => u i + Real.sqrt s2 * t) =
      (fun t => t + u i) ∘ (fun t => Real.sqrt s2 * t) := by
    funext t; simp only [Function.comp_apply]; ring
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hs2, Real.coe_toNNReal _ hs2]

/-- `(Σ_{i'} B_{m i'} x_{i'} + Σ_i x_i B_{i m})² ≤ 4 B_{mm} xᵀ B x` for a nonnegative form. -/
theorem grad_sq_le (d : ℕ) (B : Fin d → Fin d → ℝ)
    (hB : ∀ y : Fin d → ℝ, 0 ≤ ∑ i, ∑ i', y i * y i' * B i i') (x : Fin d → ℝ) (m : Fin d) :
    (∑ i', B m i' * x i' + ∑ i, x i * B i m) ^ 2 ≤ 4 * B m m * ∑ i, ∑ i', x i * x i' * B i i' := by
  set e : Fin d → ℝ := fun i => if i = m then 1 else 0 with he
  have hxe : ∑ i, ∑ i', x i * e i' * B i i' = ∑ i, x i * B i m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [he, hb]) (by simp)]
    simp [he]
  have hex : ∑ i, ∑ i', e i * x i' * B i i' = ∑ i', B m i' * x i' := by
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [he, hb]) (by simp)]
    exact Finset.sum_congr rfl fun i' _ => by simp [he]; ring
  have hee : ∑ i, ∑ i', e i * e i' * B i i' = B m m := by
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [he, hb]) (by simp)]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [he, hb]) (by simp)]
    simp [he]
  have key : ∀ t : ℝ, 0 ≤ B m m * (t * t) + (∑ i', B m i' * x i' + ∑ i, x i * B i m) * t +
      ∑ i, ∑ i', x i * x i' * B i i' := by
    intro t
    have h := hB (fun i => x i + t * e i)
    have hexp : ∑ i, ∑ i', (x i + t * e i) * (x i' + t * e i') * B i i' =
        ∑ i, ∑ i', x i * x i' * B i i' + t * ∑ i, ∑ i', x i * e i' * B i i' +
          t * ∑ i, ∑ i', e i * x i' * B i i' + t * t * ∑ i, ∑ i', e i * e i' * B i i' := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
    rw [hexp, hxe, hex, hee] at h
    linarith
  have := discrim_le_zero key
  unfold discrim at this
  linarith

open JetMomentsProof in
/-- **One block.** For a nonnegative quadratic form `B` and a view `y ∼ N(u, σ² I)`,
`E (yᵀ B y + σ² tr B + T)⁻² ≤ e³ (E[yᵀ B y + σ² tr B] + T)⁻²`. -/
theorem one_block (d : ℕ) (B : Fin d → Fin d → ℝ)
    (hB : ∀ y : Fin d → ℝ, 0 ≤ ∑ i, ∑ i', y i * y i' * B i i')
    {s2 : ℝ} (hs2 : 0 < s2) {T : ℝ} (hT : 0 < T) (u : Fin d → ℝ) :
    ∫ y, ((∑ i, ∑ i', y i * y i' * B i i' + s2 * ∑ i, B i i + T)⁻¹) ^ 2 ∂(viewLaw d u s2) ≤
      Real.exp 3 *
        ((∑ i, ∑ i', (u i * u i' + if i = i' then 2 * s2 else 0) * B i i' + T)⁻¹) ^ 2 := by
  classical
  set P : Pol d := ∑ i, ∑ i', MvPolynomial.C (B i i') * (MvPolynomial.X i * MvPolynomial.X i') +
    MvPolynomial.C (s2 * ∑ i, B i i + T) with hP
  have hev : ∀ x : Fin d → ℝ, MvPolynomial.eval x P =
      ∑ i, ∑ i', x i * x i' * B i i' + s2 * ∑ i, B i i + T := by
    intro x
    simp only [hP, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have e : ∑ i, ∑ i', B i i' * (x i * x i') = ∑ i, ∑ i', x i * x i' * B i i' :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
    rw [e]; ring
  have hder : ∀ (x : Fin d → ℝ) (m : Fin d), MvPolynomial.eval x (MvPolynomial.pderiv m P) =
      ∑ i', B m i' * x i' + ∑ i, x i * B i m := by
    intro x m
    have h1 : ∀ i i' : Fin d, MvPolynomial.eval x (MvPolynomial.pderiv m
        (MvPolynomial.C (B i i') * (MvPolynomial.X i * MvPolynomial.X i'))) =
        B i i' * (x i * (if i' = m then 1 else 0) + x i' * (if i = m then 1 else 0)) := by
      intro i i'
      rw [MvPolynomial.pderiv_C_mul, Derivation.leibniz, MvPolynomial.pderiv_X,
        MvPolynomial.pderiv_X]
      simp only [smul_eq_mul, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Pi.single_apply]
      by_cases h1 : i = m <;> by_cases h2 : i' = m <;> simp [h1, h2]
    have h2 : MvPolynomial.eval x (MvPolynomial.pderiv m P) = ∑ i, ∑ i', B i i' *
        (x i * (if i' = m then 1 else 0) + x i' * (if i = m then 1 else 0)) := by
      rw [hP]
      simp only [map_add, map_sum, MvPolynomial.pderiv_C, add_zero, h1]
    rw [h2]
    simp only [mul_add, Finset.sum_add_distrib]
    have h3 : ∑ i, ∑ i', B i i' * (x i * (if i' = m then 1 else 0)) = ∑ i, x i * B i m :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]; simp; ring
    have h4 : ∑ i, ∑ i', B i i' * (x i' * (if i = m then 1 else 0)) = ∑ i', B m i' * x i' := by
      rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]; simp
    rw [h3, h4]; ring
  have htr : 0 ≤ ∑ i, B i i := Finset.sum_nonneg fun i _ => by
    have h := hB (fun j => if j = i then 1 else 0)
    have e : ∑ j, ∑ j', (if j = i then (1 : ℝ) else 0) * (if j' = i then 1 else 0) * B j j' =
        B i i := by
      simp [ite_mul, Finset.sum_ite_eq']
    rw [e] at h; exact h
  have hc : ∀ x, T ≤ MvPolynomial.eval x P := fun x => by
    rw [hev]; have := hB x; have := mul_nonneg hs2.le htr; linarith
  have hL : ∀ x, ∑ m, MvPolynomial.eval x (MvPolynomial.pderiv m P) ^ 2 ≤
      (1 / s2) * MvPolynomial.eval x P ^ 2 := by
    intro x
    simp only [hder, hev]
    have hQ0 := hB x
    have h1 : ∑ m, (∑ i', B m i' * x i' + ∑ i, x i * B i m) ^ 2 ≤
        4 * (∑ i, B i i) * ∑ i, ∑ i', x i * x i' * B i i' := by
      refine (Finset.sum_le_sum fun m _ => grad_sq_le d B hB x m).trans (le_of_eq ?_)
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h2 : ∀ Q tr : ℝ, 0 ≤ Q → 0 ≤ tr → 4 * tr * Q ≤ (1 / s2) * (Q + s2 * tr + T) ^ 2 := by
      intro Q tr hQ htr0
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs2]
      nlinarith [sq_nonneg (s2 * tr - Q), mul_nonneg hs2.le htr0, hT.le,
        mul_nonneg (add_nonneg hQ (mul_nonneg hs2.le htr0)) hT.le, sq_nonneg T]
    have := h2 _ _ hQ0 htr
    linarith
  have hmain := inv_sq_bound P hT hc hL u (Real.sqrt s2)
  have hs : 3 * (1 / s2) * Real.sqrt s2 ^ 2 = 3 := by
    rw [Real.sq_sqrt hs2.le]; field_simp
  rw [hs] at hmain
  have hmeas : Measurable (fun x : Fin d → ℝ => u + Real.sqrt s2 • x) := by fun_prop
  have hPm : Measurable (fun y : Fin d → ℝ => MvPolynomial.eval y P) :=
    (MvPolynomial.continuous_eval P).measurable
  have hf2 : Measurable (fun y : Fin d → ℝ => ((MvPolynomial.eval y P)⁻¹) ^ 2) :=
    hPm.inv.pow_const 2
  have hl : ∫ y, ((MvPolynomial.eval y P)⁻¹) ^ 2 ∂(viewLaw d u s2) =
      ∫ x, ((MvPolynomial.eval (u + Real.sqrt s2 • x) P)⁻¹) ^ 2 ∂gaussVec d := by
    rw [viewLaw_eq_map d u hs2.le, integral_map hmeas.aemeasurable hf2.aestronglyMeasurable]
  have hr : ∫ y, MvPolynomial.eval y P ∂(viewLaw d u s2) =
      ∫ x, MvPolynomial.eval (u + Real.sqrt s2 • x) P ∂gaussVec d := by
    rw [viewLaw_eq_map d u hs2.le, integral_map hmeas.aemeasurable hPm.aestronglyMeasurable]
  rw [← hl, ← hr] at hmain
  simp only [hev] at hmain
  have hq := viewLaw_quad u hs2.le B
  have hmean : ∫ y, (∑ i, ∑ i', y i * y i' * B i i' + s2 * ∑ i, B i i + T) ∂(viewLaw d u s2) =
      ∑ i, ∑ i', (u i * u i' + if i = i' then 2 * s2 else 0) * B i i' + T := by
    have hI1 : Integrable (fun y : Fin d → ℝ => ∑ i, ∑ i', y i * y i' * B i i' + s2 * ∑ i, B i i)
        (viewLaw d u s2) := hq.1.add (integrable_const _)
    rw [integral_add hI1 (integrable_const T), integral_add hq.1 (integrable_const _),
      integral_const, integral_const, hq.2]
    simp only [probReal_univ, one_smul]
    have e1 : ∑ i : Fin d, ∑ i' : Fin d, (u i * u i' + if i = i' then 2 * s2 else 0) * B i i' =
        ∑ i : Fin d, ∑ i' : Fin d, (u i * u i' + if i = i' then s2 else 0) * B i i' +
          s2 * ∑ i : Fin d, B i i := by
      have h : ∀ i i' : Fin d, (u i * u i' + if i = i' then 2 * s2 else 0) * B i i' =
          (u i * u i' + if i = i' then s2 else 0) * B i i' +
            (if i = i' then s2 * B i i' else 0) := by
        intro i i'; split_ifs <;> ring
      simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.mul_sum]
    rw [e1]
  rw [hmean] at hmain
  exact hmain

/-! # Gate matrices with general level factors -/

/-- `C_l` built from arbitrary level factors `F l` (the gate uses `F l = x_l x_lᵀ + σ² I`). -/
def gCF (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ _ => 1
  | l + 1 => fun a a' => ∑ c ∈ range (gRows cR k N l), ∑ i ∈ range d,
      ∑ c' ∈ range (gRows cR k N l), ∑ i' ∈ range d,
        cR (l * (1 + k * N) + 1 + a * N + (c * d + i)) *
          cR (l * (1 + k * N) + 1 + a' * N + (c' * d + i')) * gCF cR F d k N l c c' * F l i i'

/-- `P_l = tr C_l · tr F_l`. -/
def gPF (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N l : ℕ) : ℝ :=
  (∑ a ∈ range (gRows cR k N l), gCF cR F d k N l a a) * ∑ i ∈ range d, F l i i

/-- `wᵀ C_l w`. -/
def gQF (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N l : ℕ) (w : ℕ → ℝ) : ℝ :=
  bil (gRows cR k N l) (gCF cR F d k N l) w w

theorem gC_eq_gCF (cR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) :
    ∀ l a a', gC cR X d k N s2 l a a' = gCF cR (gK X d s2) d k N l a a' := by
  intro l
  induction l with
  | zero => intro a a'; rfl
  | succ l ih => intro a a'; simp only [gC, gCF, ih, gK]

theorem gP_eq_gPF (cR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l : ℕ) :
    gP cR X d k N s2 l = gPF cR (gK X d s2) d k N l := by
  unfold gP gPF
  congr 1
  · exact Finset.sum_congr rfl fun a _ => gC_eq_gCF cR X d k N s2 l a a
  · simp only [gK, le_refl, if_true, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]

theorem gCF_congr (cR : ℕ → ℝ) {F F' : ℕ → ℕ → ℕ → ℝ} (d k N : ℕ) :
    ∀ l, (∀ l' < l, ∀ i < d, ∀ i' < d, F l' i i' = F' l' i i') →
      ∀ a a', gCF cR F d k N l a a' = gCF cR F' d k N l a a' := by
  intro l
  induction l with
  | zero => intro _ a a'; rfl
  | succ l ih =>
    intro hF a a'
    simp only [gCF]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun i' hi' => ?_
    rw [Finset.mem_range] at hi hi'
    rw [ih (fun l' hl' => hF l' (by omega)) c c', hF l (by omega) i hi i' hi']

theorem gPF_congr (cR : ℕ → ℝ) {F F' : ℕ → ℕ → ℕ → ℝ} (d k N l : ℕ)
    (hF : ∀ l' ≤ l, ∀ i < d, ∀ i' < d, F l' i i' = F' l' i i') :
    gPF cR F d k N l = gPF cR F' d k N l := by
  unfold gPF
  congr 1
  · exact Finset.sum_congr rfl fun a _ =>
      gCF_congr cR d k N l (fun l' hl' => hF l' hl'.le) a a
  · exact Finset.sum_congr rfl fun i hi => hF l le_rfl i (Finset.mem_range.1 hi) i
      (Finset.mem_range.1 hi)

theorem bil_gCF_succ (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) (l : ℕ) (w w' : ℕ → ℝ) :
    bil (gRows cR k N (l + 1)) (gCF cR F d k N (l + 1)) w w' =
      ∑ i ∈ range d, ∑ i' ∈ range d, F l i i' *
        bil (gRows cR k N l) (gCF cR F d k N l) (gY cR d k N l w i) (gY cR d k N l w' i') := by
  unfold bil
  simp only [gCF]
  set R1 := range (gRows cR k N (l + 1))
  set R0 := range (gRows cR k N l)
  set C := gCF cR F d k N l
  have step1 : ∀ a a', w a * w' a' * (∑ c ∈ R0, ∑ i ∈ range d, ∑ c' ∈ R0, ∑ i' ∈ range d,
      cR (l * (1 + k * N) + 1 + a * N + (c * d + i)) *
        cR (l * (1 + k * N) + 1 + a' * N + (c' * d + i')) * C c c' * F l i i') =
      ∑ c ∈ R0, ∑ i ∈ range d, ∑ c' ∈ R0, ∑ i' ∈ range d,
        (w a * gU cR k N l a (c * d + i)) * (w' a' * gU cR k N l a' (c' * d + i')) *
          C c c' * F l i i' := by
    intro a a'
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun i' _ => ?_
    simp only [gU]
    ring
  simp_rw [step1]
  rw [Finset.sum_congr rfl fun a _ => sum_comm_in4 R1 R0 (range d) R0 (range d) _]
  rw [sum_comm_in4 R1 R0 (range d) R0 (range d) _]
  have step2 : ∀ c i c' i', ∑ a ∈ R1, ∑ a' ∈ R1,
      (w a * gU cR k N l a (c * d + i)) * (w' a' * gU cR k N l a' (c' * d + i')) *
        C c c' * F l i i' =
      gY cR d k N l w i c * gY cR d k N l w' i' c' * C c c' * F l i i' := by
    intro c i c' i'
    simp only [gY]
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [step2]
  have rhs : ∑ i ∈ range d, ∑ i' ∈ range d, F l i i' *
      ∑ c ∈ R0, ∑ c' ∈ R0, gY cR d k N l w i c * gY cR d k N l w' i' c' * C c c' =
      ∑ c ∈ R0, ∑ i ∈ range d, ∑ c' ∈ R0, ∑ i' ∈ range d,
        gY cR d k N l w i c * gY cR d k N l w' i' c' * C c c' * F l i i' := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun i' _ => by ring
  rw [rhs]

/-- The recursion of the quadratic forms for a factor `Y Yᵀ + σ I`. -/
theorem gQF_succ_fx (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N l : ℕ) (Y : ℕ → ℝ) (σ : ℝ)
    (hF : ∀ i < d, ∀ i' < d, F l i i' = Y i * Y i' + eqF i i' σ) (w : ℕ → ℝ) :
    gQF cR F d k N (l + 1) w =
      gQF cR F d k N l (fun c => ∑ i ∈ range d, Y i * gY cR d k N l w i c) +
        σ * ∑ i ∈ range d, gQF cR F d k N l (gY cR d k N l w i) := by
  unfold gQF
  rw [bil_gCF_succ, bil_sum_left]
  simp_rw [bil_sum_right]
  have e : ∀ i ∈ range d, ∑ i' ∈ range d, F l i i' *
        bil (gRows cR k N l) (gCF cR F d k N l) (gY cR d k N l w i) (gY cR d k N l w i') =
      Y i * ∑ i' ∈ range d, Y i' *
        bil (gRows cR k N l) (gCF cR F d k N l) (gY cR d k N l w i) (gY cR d k N l w i') +
      σ * bil (gRows cR k N l) (gCF cR F d k N l) (gY cR d k N l w i) (gY cR d k N l w i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i' hi' => by rw [hF i hi i' (Finset.mem_range.1 hi')]]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i' _ => by ring
    · rw [Finset.sum_eq_single i]
      · rw [eqF_eq, if_pos rfl]
      · intro i' _ hne
        rw [eqF_eq, if_neg (Ne.symm hne), zero_mul]
      · intro h; exact absurd (Finset.mem_range.2 hi) h
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.mul_sum]

theorem gQF_zero (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) (w : ℕ → ℝ) :
    gQF cR F d k N 0 w = w 0 * w 0 := by
  simp [gQF, bil, gRows, gCF]

/-- Positivity for factors of the form `Y_l Y_lᵀ + σ_l I` with `σ_l ≥ 0`. -/
theorem gQF_nonneg (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) (Y : ℕ → ℕ → ℝ) (σ : ℕ → ℝ)
    (hσ : ∀ l, 0 ≤ σ l) (hF : ∀ l, ∀ i < d, ∀ i' < d, F l i i' = Y l i * Y l i' + eqF i i' (σ l)) :
    ∀ l (w : ℕ → ℝ), 0 ≤ gQF cR F d k N l w := by
  intro l
  induction l with
  | zero => intro w; rw [gQF_zero]; exact mul_self_nonneg _
  | succ l ih =>
    intro w
    rw [gQF_succ_fx cR F d k N l (Y l) (σ l) (hF l)]
    have h1 := ih (fun c => ∑ i ∈ range d, Y l i * gY cR d k N l w i c)
    have h2 : 0 ≤ ∑ i ∈ range d, gQF cR F d k N l (gY cR d k N l w i) :=
      Finset.sum_nonneg fun i _ => ih _
    have := mul_nonneg (hσ l) h2
    linarith

theorem gCF_diag_eq (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N l a : ℕ)
    (ha : a < gRows cR k N l) :
    gQF cR F d k N l (fun b => if b = a then 1 else 0) = gCF cR F d k N l a a := by
  unfold gQF bil
  simp [ite_mul, Finset.sum_ite_eq', ha]

theorem gPF_nonneg (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) (Y : ℕ → ℕ → ℝ) (σ : ℕ → ℝ)
    (hσ : ∀ l, 0 ≤ σ l) (hF : ∀ l, ∀ i < d, ∀ i' < d, F l i i' = Y l i * Y l i' + eqF i i' (σ l))
    (l : ℕ) : 0 ≤ gPF cR F d k N l := by
  unfold gPF
  apply mul_nonneg
  · refine Finset.sum_nonneg fun a ha => ?_
    rw [← gCF_diag_eq cR F d k N l a (Finset.mem_range.1 ha)]
    exact gQF_nonneg cR F d k N Y σ hσ hF l _
  · refine Finset.sum_nonneg fun i hi => ?_
    rw [hF l i (Finset.mem_range.1 hi) i (Finset.mem_range.1 hi), eqF_eq, if_pos rfl]
    have := hσ l
    nlinarith [mul_self_nonneg (Y l i)]

/-! ### Linearity in one level factor -/

theorem sum_move3 {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (g : α → β → γ → ℝ) :
    ∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ u, g x y z = ∑ y ∈ t, ∑ z ∈ u, ∑ x ∈ s, g x y z := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_comm

theorem sum4_swap {α β : Type*} (s : Finset α) (t : Finset β) (f : α → α → β → β → ℝ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, ∑ e ∈ t, f a b c e =
      ∑ c ∈ t, ∑ e ∈ t, ∑ a ∈ s, ∑ b ∈ s, f a b c e := by
  calc ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ t, ∑ e ∈ t, f a b c e
      = ∑ a ∈ s, ∑ c ∈ t, ∑ e ∈ t, ∑ b ∈ s, f a b c e :=
        Finset.sum_congr rfl fun a _ => sum_move3 s t t (fun b c e => f a b c e)
    _ = ∑ c ∈ t, ∑ e ∈ t, ∑ a ∈ s, ∑ b ∈ s, f a b c e :=
        sum_move3 s t t (fun a c e => ∑ b ∈ s, f a b c e)

/-- The matrix unit `E_{i i'}`. -/
def Eu (i i' : ℕ) : ℕ → ℕ → ℝ := fun m m' => if m = i then (if m' = i' then 1 else 0) else 0

theorem bil_gCF_lin (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) (j : ℕ) (G : ℕ → ℕ → ℝ) :
    ∀ l, j < l → ∀ w w' : ℕ → ℝ,
      bil (gRows cR k N l) (gCF cR (Function.update F j G) d k N l) w w' =
        ∑ i ∈ range d, ∑ i' ∈ range d, G i i' *
          bil (gRows cR k N l) (gCF cR (Function.update F j (Eu i i')) d k N l) w w' := by
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    intro w w'
    rw [bil_gCF_succ]
    simp_rw [bil_gCF_succ]
    rcases Nat.lt_or_ge j l with hjl | hjl
    · -- a later level: the factor is unchanged
      have hne : l ≠ j := by omega
      simp only [Function.update_of_ne hne]
      simp_rw [ih hjl]
      simp_rw [Finset.mul_sum]
      rw [sum4_swap]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
        Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₁' _ => by ring
    · -- the level `j = l` itself
      have hjl' : j = l := by omega
      subst hjl'
      have hc : ∀ (H : ℕ → ℕ → ℝ) (a a' : ℕ),
          gCF cR (Function.update F j H) d k N j a a' = gCF cR F d k N j a a' := by
        intro H a a'
        refine gCF_congr cR d k N j (fun l' hl' i _ i' _ => ?_) a a'
        rw [Function.update_of_ne (by omega)]
      simp only [Function.update_self]
      have hb : ∀ (H : ℕ → ℕ → ℝ) (u u' : ℕ → ℝ),
          bil (gRows cR k N j) (gCF cR (Function.update F j H) d k N j) u u' =
            bil (gRows cR k N j) (gCF cR F d k N j) u u' := by
        intro H u u'; unfold bil; simp_rw [hc]
      simp_rw [hb]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' => ?_
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i']
      · simp [Eu]
      · intro b _ hb'; simp [Eu, hb']
      · intro h; exact absurd hi' h
      · intro b _ hb'
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [Eu, hb']
      · intro h; exact absurd hi h

theorem gPF_lin (cR : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) (j H : ℕ) (hjH : j ≤ H)
    (G : ℕ → ℕ → ℝ) :
    gPF cR (Function.update F j G) d k N H =
      ∑ i ∈ range d, ∑ i' ∈ range d, G i i' * gPF cR (Function.update F j (Eu i i')) d k N H := by
  rcases Nat.lt_or_ge j H with hjH' | hjH'
  · have hne : H ≠ j := by omega
    unfold gPF
    simp only [Function.update_of_ne hne]
    have htr : ∀ (Hm : ℕ → ℕ → ℝ), ∑ a ∈ range (gRows cR k N H),
        gCF cR (Function.update F j Hm) d k N H a a =
        ∑ a ∈ range (gRows cR k N H), bil (gRows cR k N H)
          (gCF cR (Function.update F j Hm) d k N H)
          (fun b => if b = a then 1 else 0) (fun b => if b = a then 1 else 0) := by
      intro Hm
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← gCF_diag_eq cR _ d k N H a (Finset.mem_range.1 ha)]
      rfl
    simp_rw [htr]
    simp_rw [bil_gCF_lin cR F d k N j G H hjH', Finset.sum_mul, Finset.mul_sum]
    rw [sum_move3]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
      Finset.sum_congr rfl fun a _ => by ring
  · have hjH'' : j = H := by omega
    subst hjH''
    unfold gPF
    have hc : ∀ (Hm : ℕ → ℕ → ℝ) (a a' : ℕ),
        gCF cR (Function.update F j Hm) d k N j a a' = gCF cR F d k N j a a' := by
      intro Hm a a'
      refine gCF_congr cR d k N j (fun l' hl' i _ i' _ => ?_) a a'
      rw [Function.update_of_ne (by omega)]
    simp only [hc, Function.update_self]
    have hE : ∀ i i' : ℕ, i < d → ∑ m ∈ range d, Eu i i' m m = if i' = i then 1 else 0 := by
      intro i i' hi
      simp only [Eu]
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range.2 hi, eq_comm]
    have e : ∀ i ∈ range d, ∑ i' ∈ range d, G i i' * ((∑ a ∈ range (gRows cR k N j),
        gCF cR F d k N j a a) * ∑ m ∈ range d, Eu i i' m m) =
        G i i * ∑ a ∈ range (gRows cR k N j), gCF cR F d k N j a a := by
      intro i hi
      rw [Finset.sum_congr rfl fun i' _ => by rw [hE i i' (Finset.mem_range.1 hi)]]
      simp [mul_ite, Finset.sum_ite_eq', hi]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, mul_comm]

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Inv3` -/

section

open MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Finset

/-! # The inverse moment of the gate statistic -/

/-- Constant views equal to `u`. -/
def Xu (d : ℕ) (u : Fin d → ℝ) : ℕ → ℝ := fun m => xN u (m % d)

theorem Xu_view {d : ℕ} (u : Fin d → ℝ) (l i : ℕ) (hi : i < d) : Xu d u (l * d + i) = xN u i := by
  unfold Xu
  rw [(div_mod_view (l := l) hi).2]

/-- Levels `< j` random (views `X`), levels `≥ j` replaced by their means. -/
def FM (X Y : ℕ → ℝ) (d : ℕ) (s2 : ℝ) (j : ℕ) : ℕ → ℕ → ℕ → ℝ :=
  fun l => if l < j then gK X d s2 l else gK Y d (2 * s2) l

theorem FM_succ (X Y : ℕ → ℝ) (d : ℕ) (s2 : ℝ) (j : ℕ) :
    FM X Y d s2 (j + 1) = Function.update (FM X Y d s2 j) j (gK X d s2 j) := by
  funext l
  by_cases hl : l = j
  · subst hl; simp [FM]
  · rw [Function.update_of_ne hl]
    simp only [FM]
    by_cases h : l < j
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem FM_self (X Y : ℕ → ℝ) (d : ℕ) (s2 : ℝ) (j : ℕ) :
    FM X Y d s2 j = Function.update (FM X Y d s2 j) j (gK Y d (2 * s2) j) := by
  have : FM X Y d s2 j j = gK Y d (2 * s2) j := by simp [FM]
  rw [← this, Function.update_eq_self]

/-- The coefficient matrix of level `j`. -/
def Bm (cR X Y : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (j H : ℕ) (i i' : ℕ) : ℝ :=
  gPF cR (Function.update (FM X Y d s2 j) j (Eu i i')) d k N H

theorem gPF_FM_succ (cR X Y : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (j H : ℕ) (hjH : j ≤ H) :
    gPF cR (FM X Y d s2 (j + 1)) d k N H =
      ∑ i ∈ range d, ∑ i' ∈ range d, gK X d s2 j i i' * Bm cR X Y d k N s2 j H i i' := by
  rw [FM_succ, gPF_lin cR _ d k N j H hjH]
  rfl

theorem gPF_FM (cR X Y : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (j H : ℕ) (hjH : j ≤ H) :
    gPF cR (FM X Y d s2 j) d k N H =
      ∑ i ∈ range d, ∑ i' ∈ range d, gK Y d (2 * s2) j i i' * Bm cR X Y d k N s2 j H i i' := by
  conv_lhs => rw [FM_self X Y d s2 j]
  rw [gPF_lin cR _ d k N j H hjH]
  rfl

theorem Bm_psd (cR X Y : ℕ → ℝ) (d k N : ℕ) {s2 : ℝ} (hs2 : 0 ≤ s2) (j H : ℕ) (hjH : j ≤ H)
    (y : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range d, ∑ i' ∈ range d, y i * y i' * Bm cR X Y d k N s2 j H i i' := by
  have h := gPF_lin cR (FM X Y d s2 j) d k N j H hjH (fun i i' => y i * y i')
  unfold Bm
  rw [← h]
  refine gPF_nonneg cR _ d k N
    (fun l i => if l < j then X (l * d + i) else if l = j then y i else Y (l * d + i))
    (fun l => if l < j then s2 else if l = j then 0 else 2 * s2) (fun l => ?_) (fun l i _ i' _ => ?_) H
  · split_ifs <;> positivity
  · by_cases h1 : l = j
    · subst h1
      simp [Function.update_self, eqF]
    · rw [Function.update_of_ne h1]
      simp only [FM, eqF]
      by_cases h2 : l < j
      · simp [h2, gK]
      · simp [h2, h1, gK]

theorem FM_congr {X X' : ℕ → ℝ} (Y : ℕ → ℝ) (d : ℕ) (s2 : ℝ) (j : ℕ)
    (hX : ∀ m < j * d, X m = X' m) :
    ∀ l, ∀ i < d, ∀ i' < d, FM X Y d s2 j l i i' = FM X' Y d s2 j l i i' := by
  intro l i hi i' hi'
  simp only [FM]
  split_ifs with h
  · have h1 : l * d + i < j * d := by
      have := Nat.mul_le_mul_right d (show l + 1 ≤ j by omega); nlinarith
    have h2 : l * d + i' < j * d := by
      have := Nat.mul_le_mul_right d (show l + 1 ≤ j by omega); nlinarith
    simp only [gK, hX _ h1, hX _ h2]
  · rfl

theorem Bm_congr (cR : ℕ → ℝ) {X X' : ℕ → ℝ} (Y : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (j H : ℕ)
    (hX : ∀ m < j * d, X m = X' m) (i i' : ℕ) :
    Bm cR X Y d k N s2 j H i i' = Bm cR X' Y d k N s2 j H i i' := by
  unfold Bm
  refine gPF_congr cR d k N H (fun l _ m hm m' hm' => ?_)
  by_cases hl : l = j
  · subst hl; simp [Function.update_self]
  · rw [Function.update_of_ne hl, Function.update_of_ne hl]
    exact FM_congr Y d s2 j hX l m hm m' hm'

theorem gPF_FM_congr (cR : ℕ → ℝ) {X X' : ℕ → ℝ} (Y : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (j H : ℕ)
    (hX : ∀ m < j * d, X m = X' m) :
    gPF cR (FM X Y d s2 j) d k N H = gPF cR (FM X' Y d s2 j) d k N H :=
  gPF_congr cR d k N H (fun l _ m hm m' hm' => FM_congr Y d s2 j hX l m hm m' hm')

theorem gPF_FM_top (cR X Y : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (H : ℕ) :
    gPF cR (FM X Y d s2 (H + 1)) d k N H = gP cR X d k N s2 H := by
  rw [gP_eq_gPF]
  refine gPF_congr cR d k N H (fun l hl m _ m' _ => ?_)
  simp only [FM, if_pos (show l < H + 1 by omega)]

theorem gPF_FM_zero (cR X Y : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (H : ℕ) :
    gPF cR (FM X Y d s2 0) d k N H = gP cR Y d k N (2 * s2) H := by
  rw [gP_eq_gPF]
  congr 1

theorem gP_nonneg (cR X : ℕ → ℝ) (d k N : ℕ) {s2 : ℝ} (hs2 : 0 ≤ s2) (l : ℕ) :
    0 ≤ gP cR X d k N s2 l := by
  rw [gP_eq_gPF]
  exact gPF_nonneg cR _ d k N (fun l i => X (l * d + i)) (fun _ => s2) (fun _ => hs2)
    (fun l i _ i' _ => rfl) l

/-! ### Measurability -/

theorem measurable_gCF {Ω : Type*} [MeasurableSpace Ω] (cR : ℕ → ℝ)
    (F : Ω → ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) (hF : ∀ l i i', Measurable (fun ω => F ω l i i')) :
    ∀ l a a', Measurable (fun ω => gCF cR (F ω) d k N l a a') := by
  intro l
  induction l with
  | zero => intro a a'; simp only [gCF]; exact measurable_const
  | succ l ih =>
    intro a a'
    simp only [gCF]
    refine Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun c' _ => Finset.measurable_sum _ fun i' _ => ?_
    have h1 := ih c c'
    have h2 := hF l i i'
    fun_prop

theorem measurable_gPF {Ω : Type*} [MeasurableSpace Ω] (cR : ℕ → ℝ)
    (F : Ω → ℕ → ℕ → ℕ → ℝ) (d k N : ℕ) (hF : ∀ l i i', Measurable (fun ω => F ω l i i'))
    (l : ℕ) : Measurable (fun ω => gPF cR (F ω) d k N l) := by
  unfold gPF
  have h1 : Measurable (fun ω => ∑ a ∈ range (gRows cR k N l), gCF cR (F ω) d k N l a a) :=
    Finset.measurable_sum _ fun a _ => measurable_gCF cR F d k N hF l a a
  have h2 : Measurable (fun ω => ∑ i ∈ range d, F ω l i i) :=
    Finset.measurable_sum _ fun i _ => hF l i i
  exact h1.mul h2

theorem measurable_FM_Xc (d n : ℕ) (Y : ℕ → ℝ) (s2 : ℝ) (j : ℕ) :
    ∀ l i i', Measurable (fun V : Fin n → Fin d → ℝ => FM (Xc d n V) Y d s2 j l i i') := by
  intro l i i'
  simp only [FM]
  split_ifs
  · have h1 := (measurable_pi_apply (l * d + i)).comp (measurable_Xc d n)
    have h2 := (measurable_pi_apply (l * d + i')).comp (measurable_Xc d n)
    simp only [gK]
    exact (h1.mul h2).add measurable_const
  · exact measurable_const

theorem measurable_Bm_Xc (cR Y : ℕ → ℝ) (d k N n : ℕ) (s2 : ℝ) (j H i i' : ℕ) :
    Measurable (fun V : Fin n → Fin d → ℝ => Bm cR (Xc d n V) Y d k N s2 j H i i') := by
  unfold Bm
  refine measurable_gPF cR (fun V => Function.update (FM (Xc d n V) Y d s2 j) j (Eu i i')) d k N
    (fun l m m' => ?_) H
  by_cases hl : l = j
  · subst hl; simp only [Function.update_self]; exact measurable_const
  · simp only [Function.update_of_ne hl]; exact measurable_FM_Xc d n Y s2 j l m m'

/-! ### From range sums to `Fin` sums -/

theorem quad_range_fin (d : ℕ) (Bn : ℕ → ℕ → ℝ) (y : Fin d → ℝ) (σ : ℝ) :
    ∑ i ∈ range d, ∑ i' ∈ range d, (xN y i * xN y i' + eqF i i' σ) * Bn i i' =
      ∑ i : Fin d, ∑ i' : Fin d, y i * y i' * Bn i i' + σ * ∑ i : Fin d, Bn i i := by
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range (fun i' => (xN y _ * xN y i' + eqF _ i' σ) * Bn _ i')]
  have h : ∀ i i' : Fin d, (xN y i * xN y i' + eqF i i' σ) * Bn i i' =
      y i * y i' * Bn i i' + (if i = i' then σ * Bn i i' else 0) := by
    intro i i'
    rw [xN_fin, xN_fin, eqF_eq]
    by_cases h : i = i'
    · subst h; simp; ring
    · have : (i : ℕ) ≠ i' := fun h' => h (Fin.ext h')
      simp [this, h]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.mul_sum]

theorem mean_range_fin (d : ℕ) (Bn : ℕ → ℕ → ℝ) (u : Fin d → ℝ) (σ : ℝ) :
    ∑ i ∈ range d, ∑ i' ∈ range d, (xN u i * xN u i' + eqF i i' (2 * σ)) * Bn i i' =
      ∑ i : Fin d, ∑ i' : Fin d, (u i * u i' + if i = i' then 2 * σ else 0) * Bn i i' := by
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range (fun i' => (xN u _ * xN u i' + eqF _ i' (2 * σ)) * Bn _ i')]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [xN_fin, xN_fin, eqF_eq]
  by_cases h : i = i'
  · subst h; simp
  · have : (i : ℕ) ≠ i' := fun h' => h (Fin.ext h')
    simp [this, h]

/-! ### One level in expectation -/

theorem inv_step (cR : ℕ → ℝ) (d k N H : ℕ) (hd : 0 < d) {s2 : ℝ} (hs2 : 0 < s2) {T : ℝ}
    (hT : 0 < T) (u : Fin d → ℝ) (j : ℕ) (hjH : j ≤ H) (n' : ℕ) (hj : j < n' + 1) :
    ∫⁻ V, ENNReal.ofReal (((gPF cR (FM (Xc d (n' + 1) V) (Xu d u) d s2 (j + 1)) d k N H + T)⁻¹) ^ 2)
        ∂(piV d (n' + 1) u s2) ≤
      ENNReal.ofReal (Real.exp 3) *
        ∫⁻ V, ENNReal.ofReal (((gPF cR (FM (Xc d (n' + 1) V) (Xu d u) d s2 j) d k N H + T)⁻¹) ^ 2)
          ∂(piV d (n' + 1) u s2) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) => Fin d → ℝ) ⟨j, hj⟩ with he
  have hmp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n' + 1) => viewLaw d u s2) ⟨j, hj⟩).symm
  have hΦ : ∀ j', Measurable (fun V : Fin (n' + 1) → Fin d → ℝ =>
      ENNReal.ofReal (((gPF cR (FM (Xc d (n' + 1) V) (Xu d u) d s2 j') d k N H + T)⁻¹) ^ 2)) := by
    intro j'
    have := measurable_gPF cR (fun V : Fin (n' + 1) → Fin d → ℝ => FM (Xc d (n' + 1) V) (Xu d u) d s2 j')
      d k N (measurable_FM_Xc d (n' + 1) (Xu d u) s2 j') H
    exact ENNReal.measurable_ofReal.comp ((this.add_const T).inv.pow_const 2)
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    ← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
    lintegral_prod_symm (fun p => ENNReal.ofReal (((gPF cR (FM (Xc d (n' + 1) (e.symm p)) (Xu d u)
      d s2 (j + 1)) d k N H + T)⁻¹) ^ 2)) ((hΦ (j + 1)).comp (MeasurableEquiv.measurable _)).aemeasurable,
    lintegral_prod_symm (fun p => ENNReal.ofReal (((gPF cR (FM (Xc d (n' + 1) (e.symm p)) (Xu d u)
      d s2 j) d k N H + T)⁻¹) ^ 2)) ((hΦ j).comp (MeasurableEquiv.measurable _)).aemeasurable]
  refine le_trans (lintegral_mono fun V' => ?_) (le_of_eq (lintegral_const_mul _ ?_))
  swap
  · exact ((hΦ j).comp (MeasurableEquiv.measurable _)).lintegral_prod_left'
  dsimp only
  -- the coefficient matrix depends only on `V'`
  set Bn : ℕ → ℕ → ℝ := fun i i' => Bm cR (Xc d n' V') (Xu d u) d k N s2 j H i i' with hBn
  have hbelow : ∀ y : Fin d → ℝ, ∀ m < j * d,
      Xc d (n' + 1) (e.symm (y, V')) m = Xc d n' V' m := by
    intro y m hm
    exact Xc_insertNth_below d n' hd j hj y V' m hm
  have hB : ∀ y : Fin d → ℝ, ∀ i i', Bm cR (Xc d (n' + 1) (e.symm (y, V'))) (Xu d u) d k N s2 j H i i' =
      Bn i i' := fun y i i' => Bm_congr cR (Xu d u) d k N s2 j H (hbelow y) i i'
  have hup : ∀ y : Fin d → ℝ, gPF cR (FM (Xc d (n' + 1) (e.symm (y, V'))) (Xu d u) d s2 (j + 1)) d k N H =
      ∑ i : Fin d, ∑ i' : Fin d, y i * y i' * Bn i i' + s2 * ∑ i : Fin d, Bn i i := by
    intro y
    rw [gPF_FM_succ cR _ (Xu d u) d k N s2 j H hjH, ← quad_range_fin d Bn y s2]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' => ?_
    rw [Finset.mem_range] at hi hi'
    rw [hB y i i']
    congr 1
    have hs : ∀ m (hm : m < d), Xc d (n' + 1) (e.symm (y, V')) (j * d + m) = y ⟨m, hm⟩ :=
      fun m hm => Xc_insertNth_same d n' j hj y V' m hm
    simp only [gK]
    rw [hs i hi, hs i' hi']
    simp [xN, hi, hi', eqF]
  have hlo : ∀ y : Fin d → ℝ, gPF cR (FM (Xc d (n' + 1) (e.symm (y, V'))) (Xu d u) d s2 j) d k N H =
      ∑ i : Fin d, ∑ i' : Fin d, (u i * u i' + if i = i' then 2 * s2 else 0) * Bn i i' := by
    intro y
    rw [gPF_FM cR _ (Xu d u) d k N s2 j H hjH, ← mean_range_fin d Bn u s2]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' => ?_
    rw [Finset.mem_range] at hi hi'
    rw [hB y i i']
    congr 1
    simp only [gK]
    rw [Xu_view u j i hi, Xu_view u j i' hi']
    rfl
  -- the PSD property of the coefficients
  have hpsd : ∀ y : Fin d → ℝ, 0 ≤ ∑ i : Fin d, ∑ i' : Fin d, y i * y i' * Bn i i' := by
    intro y
    have h := Bm_psd cR (Xc d n' V') (Xu d u) d k N hs2.le j H hjH (xN y)
    rw [Finset.sum_range] at h
    simp_rw [Finset.sum_range (fun i' => xN y _ * xN y i' * Bm cR (Xc d n' V') (Xu d u) d k N s2 j H _ i')] at h
    simpa [xN_fin, hBn] using h
  have hone := one_block d (fun i i' => Bn i i') hpsd hs2 hT u
  -- assemble
  simp only [hup, hlo]
  rw [lintegral_const, measure_univ, mul_one]
  set q : (Fin d → ℝ) → ℝ := fun y =>
    ((∑ i : Fin d, ∑ i' : Fin d, y i * y i' * Bn i i' + s2 * ∑ i : Fin d, Bn i i + T)⁻¹) ^ 2 with hq
  have hq0 : ∀ y, 0 ≤ q y := fun y => sq_nonneg _
  have hqm : Measurable q := by
    simp only [hq]
    fun_prop
  have hqb : ∀ y, q y ≤ (T⁻¹) ^ 2 := by
    intro y
    have h1 := hpsd y
    have h2 : 0 ≤ ∑ i : Fin d, Bn i i := by
      have := hpsd
      refine Finset.sum_nonneg fun i _ => ?_
      have h := hpsd (fun m => if m = i then 1 else 0)
      have e2 : ∑ m : Fin d, ∑ m' : Fin d, (if m = i then (1 : ℝ) else 0) *
          (if m' = i then 1 else 0) * Bn m m' = Bn i i := by
        simp [ite_mul, Finset.sum_ite_eq']
      rw [e2] at h; exact h
    simp only [hq]
    have hpos : T ≤ ∑ i : Fin d, ∑ i' : Fin d, y i * y i' * Bn i i' + s2 * ∑ i : Fin d, Bn i i + T := by
      have := mul_nonneg hs2.le h2; linarith
    gcongr
  have hI : Integrable q (viewLaw d u s2) :=
    Integrable.mono' (integrable_const ((T⁻¹) ^ 2)) hqm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hq0 y)]; exact hqb y)
  have hlhs : ∫⁻ y, ENNReal.ofReal (q y) ∂(viewLaw d u s2) = ENNReal.ofReal (∫ y, q y ∂(viewLaw d u s2)) :=
    (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hq0)).symm
  rw [show (fun y : Fin d → ℝ => ENNReal.ofReal
      (((∑ i : Fin d, ∑ i' : Fin d, y i * y i' * Bn i i' + s2 * ∑ i : Fin d, Bn i i + T)⁻¹) ^ 2)) =
      fun y => ENNReal.ofReal (q y) from rfl, hlhs, ← ENNReal.ofReal_mul (Real.exp_pos 3).le]
  exact ENNReal.ofReal_le_ofReal hone

/-! ### All levels -/

theorem inv_moment_views (cR : ℕ → ℝ) (d k N H : ℕ) (hd : 0 < d) {s2 : ℝ} (hs2 : 0 < s2)
    {T : ℝ} (hT : 0 < T) (u : Fin d → ℝ) (n : ℕ) (hn : H < n) :
    ∫⁻ V, ENNReal.ofReal (((gP cR (Xc d n V) d k N s2 H + T)⁻¹) ^ 2) ∂(piV d n u s2) ≤
      ENNReal.ofReal (Real.exp 3) ^ (H + 1) *
        ENNReal.ofReal (((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have key : ∀ j ≤ H + 1,
      ∫⁻ V, ENNReal.ofReal (((gPF cR (FM (Xc d (n' + 1) V) (Xu d u) d s2 j) d k N H + T)⁻¹) ^ 2)
          ∂(piV d (n' + 1) u s2) ≤
        ENNReal.ofReal (Real.exp 3) ^ j *
          ENNReal.ofReal (((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [gPF_FM_zero, lintegral_const, measure_univ, mul_one, pow_zero, one_mul]
      exact le_rfl
    | succ j ih =>
      intro hj
      calc ∫⁻ V, ENNReal.ofReal (((gPF cR (FM (Xc d (n' + 1) V) (Xu d u) d s2 (j + 1)) d k N H
              + T)⁻¹) ^ 2) ∂(piV d (n' + 1) u s2)
          ≤ ENNReal.ofReal (Real.exp 3) *
            ∫⁻ V, ENNReal.ofReal (((gPF cR (FM (Xc d (n' + 1) V) (Xu d u) d s2 j) d k N H
              + T)⁻¹) ^ 2) ∂(piV d (n' + 1) u s2) :=
            inv_step cR d k N H hd hs2 hT u j (by omega) n' (by omega)
        _ ≤ ENNReal.ofReal (Real.exp 3) * (ENNReal.ofReal (Real.exp 3) ^ j *
            ENNReal.ofReal (((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2)) := by
            gcongr; exact ih (by omega)
        _ = ENNReal.ofReal (Real.exp 3) ^ (j + 1) *
            ENNReal.ofReal (((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2) := by
            rw [pow_succ]; ring
  have h := key (H + 1) le_rfl
  simp only [gPF_FM_top] at h
  exact h

/-- The gate passes level `H` only with small probability when its mean is large. -/
theorem gate_pass_small (cR : ℕ → ℝ) (d k N H : ℕ) (hd : 0 < d) {s2 : ℝ} (hs2 : 0 < s2)
    {T : ℝ} (hT : 0 < T) (u : Fin d → ℝ) (n : ℕ) (hn : H < n) :
    piV d n u s2 {V | gP cR (Xc d n V) d k N s2 H ≤ T} ≤
      ENNReal.ofReal (4 * T ^ 2) * (ENNReal.ofReal (Real.exp 3) ^ (H + 1) *
        ENNReal.ofReal (((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2)) := by
  have hmeas : Measurable (fun V : Fin n → Fin d → ℝ => gP cR (Xc d n V) d k N s2 H) :=
    (measurable_gP cR d k N s2 H).comp (measurable_Xc d n)
  have hf : Measurable (fun V : Fin n → Fin d → ℝ =>
      ENNReal.ofReal (((gP cR (Xc d n V) d k N s2 H + T)⁻¹) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hmeas.add_const T).inv.pow_const 2)
  calc piV d n u s2 {V | gP cR (Xc d n V) d k N s2 H ≤ T}
      ≤ ∫⁻ V, ENNReal.ofReal (4 * T ^ 2) *
          ENNReal.ofReal (((gP cR (Xc d n V) d k N s2 H + T)⁻¹) ^ 2) ∂(piV d n u s2) := by
        rw [← lintegral_indicator_one (measurableSet_le hmeas measurable_const)]
        refine lintegral_mono fun V => ?_
        by_cases hV : V ∈ {V | gP cR (Xc d n V) d k N s2 H ≤ T}
        · rw [Set.indicator_of_mem hV, Pi.one_apply, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          have h0 := gP_nonneg cR (Xc d n V) d k N hs2.le H
          have hV' : gP cR (Xc d n V) d k N s2 H ≤ T := hV
          set P := gP cR (Xc d n V) d k N s2 H
          have hpos : 0 < P + T := by linarith
          rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
          nlinarith
        · rw [Set.indicator_of_notMem hV]; exact zero_le
    _ = ENNReal.ofReal (4 * T ^ 2) *
          ∫⁻ V, ENNReal.ofReal (((gP cR (Xc d n V) d k N s2 H + T)⁻¹) ^ 2) ∂(piV d n u s2) :=
        lintegral_const_mul _ hf
    _ ≤ _ := by gcongr; exact inv_moment_views cR d k N H hd hs2 hT u n hn

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Stage` -/

section

open Finset MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

open Stmt HS




/-! # One stage of the description: rows, entries and residuals -/

theorem descOut_stage (p : SPrm) (E : Env) (sg : ℝ) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k) (H : ℕ)
    (hHD : H < p.D) (M : ℕ → ℝ) (hM : descM p E sg (iCells p) H = M) (Xs : ℕ → ℕ → ℝ)
    (hXs : XsAt p E sg H = Xs) :
    stageRows (descOut p E sg) p.d p.k (H + 1) = (stSel p M Xs H).length ∧
    stageRows (descOut p E sg) p.d p.k H * p.d = stNh p M H ∧
    stNh p M H ≤ p.k * p.d ∧
    ∀ a < (stSel p M Xs H).length, ∀ b < stNh p M H,
      stageEntry (descOut p E sg) p.d p.k (H + 1) a b =
        (stSV p M Xs H).2 ((stSel p M Xs H).getD a 0) b := by
  have hN0 : 0 < p.k * p.d := Nat.mul_pos (by omega) (by omega)
  have hhD : H + 1 ≤ p.D := hHD
  have hF : (H + 1) * (1 + p.k * (p.k * p.d)) ≤ iF p.d p.k p.D := Nat.mul_le_mul_right _ hhD
  have hget : ∀ z < (H + 1) * (1 + p.k * (p.k * p.d)),
      (descOut p E sg).getD z 0 = stageCells p M Xs H z := by
    intro z hz
    rw [descOut_getD, if_pos (by omega), descM_stage p E sg (iCells p) H hHD z hz, hM, hXs]
  have hbo : blockOffset p.d p.k (H + 1) = stB0 p H := by simp [blockOffset, stB0]
  have hB0lt : stB0 p H < (H + 1) * (1 + p.k * (p.k * p.d)) := by
    simp only [stB0]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self H) (by omega)
  have hcnt : (descOut p E sg).getD (blockOffset p.d p.k (H + 1)) 0 =
      ((stSel p M Xs H).length : ℝ) := by
    rw [hbo, hget _ hB0lt]; unfold stageCells; rw [if_pos rfl]
  have hrows1 : stageRows (descOut p E sg) p.d p.k (H + 1) = (stSel p M Xs H).length := by
    unfold stageRows; rw [if_neg (by omega), hcnt, Nat.floor_natCast]
  have hrows0 : stageRows (descOut p E sg) p.d p.k H * p.d = stNh p M H := by
    unfold stNh
    congr 1
    rw [← hM, gRows_descM p E sg (iCells p) H hHD.le]
    unfold stageRows
    split_ifs with hH0
    · rfl
    · congr 1
      rw [descOut_getD, if_pos]
      · simp [blockOffset]
      · have : (H - 1) * (1 + p.k * (p.k * p.d)) < iF p.d p.k p.D := by
          unfold iF
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        simp only [blockOffset]; omega
  have hNhN : stNh p M H ≤ p.k * p.d := by
    unfold stNh
    apply Nat.mul_le_mul_right
    rw [← hM]
    exact descM_rows p E sg (iCells p) hN0 hk1 (fun z hz => by unfold iCells; rw [if_pos (by exact hz)])
      H hHD.le H (by omega) (by omega)
  have hent : ∀ a < (stSel p M Xs H).length, ∀ b < stNh p M H,
      stageEntry (descOut p E sg) p.d p.k (H + 1) a b =
        (stSV p M Xs H).2 ((stSel p M Xs H).getD a 0) b := by
    intro a ha b hb
    have hbN : b < p.k * p.d := lt_of_lt_of_le hb hNhN
    have hak : a + 1 ≤ p.k := by have := stSel_length_le p M Xs H; omega
    have hz : stB0 p H + 1 + a * (p.k * p.d) + b < (H + 1) * (1 + p.k * (p.k * p.d)) := by
      have : (a + 1) * (p.k * p.d) ≤ p.k * (p.k * p.d) := Nat.mul_le_mul_right _ hak
      simp only [stB0]; rw [Nat.succ_mul]; nlinarith
    unfold stageEntry
    rw [hbo, hget _ hz]
    have e : stB0 p H + 1 + a * (p.k * p.d) + b - (stB0 p H + 1) = a * (p.k * p.d) + b := by omega
    have ediv : (a * (p.k * p.d) + b) / (p.k * p.d) = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN0, Nat.div_eq_of_lt hbN, zero_add]
    have emod : (a * (p.k * p.d) + b) % (p.k * p.d) = b := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbN]
    unfold stageCells
    rw [if_neg (by omega), if_pos ⟨by omega, by rw [e, ediv]; exact ha, by rw [e, emod]; exact hb⟩,
      e, ediv, emod]
  exact ⟨hrows1, hrows0, hNhN, hent⟩

theorem sum_range_getD (l : List ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ range l.length, f (l.getD a 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

theorem sum_sel (l : List ℕ) (hl : l.Nodup) (n : ℕ) (hlt : ∀ x ∈ l, x < n) (f : ℕ → ℝ) :
    ∑ a ∈ range l.length, f (l.getD a 0) = ∑ r ∈ (range n).filter (fun r => r ∈ l), f r := by
  rw [sum_range_getD, ← List.sum_toFinset f hl]
  congr 1
  ext r
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact ⟨hlt r h, h⟩
  · intro h; exact h.2

theorem parseval (n : ℕ) (V : ℕ → ℕ → ℝ)
    (hV : ∀ a < n, ∀ b < n, mulTM n V V a b = if a = b then 1 else 0) (w : ℕ → ℝ) :
    ∑ r ∈ range n, (∑ b ∈ range n, V r b * w b) ^ 2 = ∑ b ∈ range n, w b ^ 2 := by
  have hc := cols_orth n V hV
  calc ∑ r ∈ range n, (∑ b ∈ range n, V r b * w b) ^ 2
      = ∑ r ∈ range n, ∑ b ∈ range n, ∑ b' ∈ range n, w b * w b' * (V r b * V r b') := by
        refine sum_congr rfl fun r _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
    _ = ∑ b ∈ range n, ∑ r ∈ range n, ∑ b' ∈ range n, w b * w b' * (V r b * V r b') := sum_comm
    _ = ∑ b ∈ range n, ∑ b' ∈ range n, ∑ r ∈ range n, w b * w b' * (V r b * V r b') :=
        sum_congr rfl fun b _ => sum_comm
    _ = ∑ b ∈ range n, ∑ b' ∈ range n, w b * w b' * (if b = b' then 1 else 0) := by
        refine sum_congr rfl fun b hb => sum_congr rfl fun b' hb' => ?_
        rw [← mul_sum, hc b (mem_range.1 hb) b' (mem_range.1 hb')]
    _ = ∑ b ∈ range n, w b ^ 2 := by
        refine sum_congr rfl fun b hb => ?_
        simp only [mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq, if_pos hb, sq]

theorem sqNorm_mul_compressedSq (Dl : List ℝ) (d k : ℕ) (x : Fin d → ℝ) (H : ℕ) :
    sqNorm x * compressedSq Dl d k x H =
      ∑ b ∈ range (stageRows Dl d k H * d),
        (compressedTensor Dl d k x H (b / d) * xN x (b % d)) ^ 2 := by
  have hx : sqNorm x = ∑ i ∈ range d, xN x i ^ 2 := by
    unfold sqNorm
    rw [← Fin.sum_univ_eq_sum_range (fun i => xN x i ^ 2)]
    refine sum_congr rfl fun i _ => ?_
    simp [xN, i.isLt]
  have hsplit : ∑ b ∈ range (stageRows Dl d k H * d),
      (compressedTensor Dl d k x H (b / d) * xN x (b % d)) ^ 2 =
      ∑ c ∈ range (stageRows Dl d k H), ∑ i ∈ range d,
        compressedTensor Dl d k x H c ^ 2 * xN x i ^ 2 := by
    rw [← sum_range_mul_split (stageRows Dl d k H) d
      (fun c i => compressedTensor Dl d k x H c ^ 2 * xN x i ^ 2)]
    exact sum_congr rfl fun b _ => by ring
  rw [hx, hsplit]
  unfold compressedSq
  rw [sum_mul_sum, sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring

/-- The residual of stage `H + 1` is the energy in the unselected rotated directions. -/
theorem resid_stage (p : SPrm) (E : Env) (sg : ℝ) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k) (H : ℕ)
    (hHD : H < p.D) (M : ℕ → ℝ) (hM : descM p E sg (iCells p) H = M) (Xs : ℕ → ℕ → ℝ)
    (hXs : XsAt p E sg H = Xs) (u : Fin p.d → ℝ) :
    compressionResidual (descOut p E sg) p.d p.k u (H + 1) =
      ∑ r ∈ (range (stNh p M H)).filter (fun r => r ∉ stSel p M Xs H),
        (∑ b ∈ range (stNh p M H), (stSV p M Xs H).2 r b *
          (compressedTensor (descOut p E sg) p.d p.k u H (b / p.d) * xN u (b % p.d))) ^ 2 := by
  obtain ⟨hrows1, hrows0, _, hent⟩ := descOut_stage p E sg hd1 hk1 H hHD M hM Xs hXs
  set Nh := stNh p M H with hNh
  set sel := stSel p M Xs H with hsel
  set V := (stSV p M Xs H).2 with hV
  set w : ℕ → ℝ := fun b =>
    compressedTensor (descOut p E sg) p.d p.k u H (b / p.d) * xN u (b % p.d) with hw
  have hlt : ∀ x ∈ sel, x < Nh := fun x hx => selL_lt _ _ _ _ x hx
  have hnd : sel.Nodup := selL_sorted _ _ _ _
  have horth : ∀ a < Nh, ∀ b < Nh, mulTM Nh V V a b = if a = b then 1 else 0 :=
    stage_V_orth p M Xs H
  have hsq1 : compressedSq (descOut p E sg) p.d p.k u (H + 1) =
      ∑ a ∈ range sel.length, (∑ b ∈ range Nh, V (sel.getD a 0) b * w b) ^ 2 := by
    unfold compressedSq
    rw [hrows1]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    have e : compressedTensor (descOut p E sg) p.d p.k u (H + 1) a =
        ∑ b ∈ range Nh, V (sel.getD a 0) b * w b := by
      simp only [compressedTensor]
      rw [if_pos (by rw [hrows1]; exact ha), hrows0]
      refine sum_congr rfl fun b hb => ?_
      rw [hent a ha b (mem_range.1 hb)]
      rfl
    rw [e]
  have hsq0 : sqNorm u * compressedSq (descOut p E sg) p.d p.k u H = ∑ b ∈ range Nh, w b ^ 2 := by
    rw [sqNorm_mul_compressedSq, hrows0]
  unfold compressionResidual
  simp only [Nat.add_sub_cancel]
  rw [hsq0, hsq1, ← parseval Nh V horth w,
    sum_sel sel hnd Nh hlt (fun r => (∑ b ∈ range Nh, V r b * w b) ^ 2),
    ← sum_filter_add_sum_filter_not (range Nh) (fun r => r ∈ sel)]
  ring

/-! ### The compressed tensors are the estimator chain on the noiseless views -/

theorem ct_eq_yV (Dl : List ℝ) (d k D : ℕ) (hd : 0 < d)
    (hcs : ∀ h, 1 ≤ h → h ≤ D → IsCoisometryStage Dl d k h) (u : Fin d → ℝ) (o D' : ℕ) :
    ∀ l ≤ D, ∀ a < stageRows Dl d k l,
      compressedTensor Dl d k u l a = yV (fun z => Dl.getD z 0) (Xu d u) d k (k * d) o D' l a := by
  have hR := rows_eq_stageRows Dl d k D hcs
  intro l
  induction l with
  | zero =>
    intro _ a ha
    simp only [stageRows, if_true] at ha
    have : a = 0 := by omega
    subst this
    simp [compressedTensor, yV]
  | succ l ih =>
    intro hl a ha
    simp only [compressedTensor, if_pos ha, yV]
    rw [hR l (by omega)]
    rw [← sum_range_mul_split (stageRows Dl d k l) d (fun c i =>
      (fun z => Dl.getD z 0) (l * (1 + k * (k * d)) + 1 + a * (k * d) + (c * d + i)) *
        yV (fun z => Dl.getD z 0) (Xu d u) d k (k * d) o D' l c * Xu d u ((o * D' + l) * d + i))]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    have hbd : b / d < stageRows Dl d k l := by
      rw [Nat.div_lt_iff_lt_mul hd]; exact hb
    have hbm : b % d < d := Nat.mod_lt _ hd
    have e1 : b / d * d + b % d = b := Nat.div_add_mod' b d
    rw [← ih (by omega) (b / d) hbd, Xu_view u (o * D' + l) (b % d) hbm, e1]
    simp only [stageEntry, blockOffset, Nat.add_sub_cancel, xN]
    ring

/-! ### The empirical matrix is symmetric and bounded -/

theorem sHatM_symm (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H a b : ℕ) :
    sHatM p cellR Xs H a b = sHatM p cellR Xs H b a := by
  unfold sHatM
  congr 1
  exact sum_congr rfl fun t _ => by ring

theorem clipF_abs (L y : ℝ) (hL : 0 ≤ L) : |clipF L y| ≤ L := by
  unfold clipF
  split_ifs with h1 h2 <;> rw [abs_le] <;> constructor <;> linarith

theorem sHatM_abs (p : SPrm) (cellR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H : ℕ) (hL : 0 ≤ p.L) (a b : ℕ) :
    |sHatM p cellR Xs H a b| ≤ p.L := by
  unfold sHatM
  rcases Nat.eq_zero_or_pos p.n with hn | hn
  · simp [hn]; exact hL
  · have hn' : (0 : ℝ) < 2 * p.n := by positivity
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ t ∈ range p.n,
        |gAL cellR (Xs t) p.d p.k (p.k * p.d) p.s2 p.T (H + 1) *
          (clipF p.L (zM p cellR (Xs t) H 1 a * zM p cellR (Xs t) H 2 b) +
            clipF p.L (zM p cellR (Xs t) H 1 b * zM p cellR (Xs t) H 2 a))| ≤ 2 * p.L := by
      intro t _
      obtain ⟨g0, g1⟩ := gAL_mem cellR (Xs t) p.d p.k (p.k * p.d) p.s2 p.T (H + 1)
      rw [abs_mul, abs_of_nonneg g0]
      have h1 := clipF_abs p.L (zM p cellR (Xs t) H 1 a * zM p cellR (Xs t) H 2 b) hL
      have h2 := clipF_abs p.L (zM p cellR (Xs t) H 1 b * zM p cellR (Xs t) H 2 a) hL
      have h3 := abs_add_le (clipF p.L (zM p cellR (Xs t) H 1 a * zM p cellR (Xs t) H 2 b))
        (clipF p.L (zM p cellR (Xs t) H 1 b * zM p cellR (Xs t) H 2 a))
      have h4 : 0 ≤ |clipF p.L (zM p cellR (Xs t) H 1 a * zM p cellR (Xs t) H 2 b) +
          clipF p.L (zM p cellR (Xs t) H 1 b * zM p cellR (Xs t) H 2 a)| := abs_nonneg _
      nlinarith
    refine le_trans (sum_le_sum hterm) (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    ring

/-! ### The deterministic bound of one stage -/

/-- If the empirical matrix of stage `H + 1` is `ε`-close to the weighted moment matrix of
`s ≤ k` atoms, the weighted residuals of the stage are at most `4 N² ε`. -/
theorem stage_bound (p : SPrm) (E : Env) (sg : ℝ) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k) (H : ℕ)
    (hHD : H < p.D) {ε : ℝ} (hε : 0 < ε) (hL : 0 < p.L)
    (hθ : p.θ = 3 * ((p.k * p.d : ℕ) : ℝ) * ε)
    (htJ : ((p.k * p.d : ℕ) : ℝ) * ((p.k * p.d : ℕ) : ℝ) *
      Real.log (((p.k * p.d : ℕ) : ℝ) * p.L / ε) ≤ p.tJ)
    {s : ℕ} (hsk : s ≤ p.k) (cc : Fin s → ℝ) (hc : ∀ i, 0 ≤ cc i) (us : Fin s → Fin p.d → ℝ)
    (hclose : ∀ a < stNh p (descM p E sg (iCells p) H) H, ∀ b < stNh p (descM p E sg (iCells p) H) H,
      |sHatM p (descM p E sg (iCells p) H) (XsAt p E sg H) H a b -
        ∑ i, cc i * zM p (descM p E sg (iCells p) H) (Xu p.d (us i)) H 1 a *
          zM p (descM p E sg (iCells p) H) (Xu p.d (us i)) H 1 b| ≤ ε) :
    ∑ i, cc i * compressionResidual (descOut p E sg) p.d p.k (us i) (H + 1) ≤
      4 * ((p.k * p.d : ℕ) : ℝ) * ((p.k * p.d : ℕ) : ℝ) * ε := by
  have hd0 : 0 < p.d := hd1
  have hN0 : 0 < p.k * p.d := Nat.mul_pos (by omega) (by omega)
  set M := descM p E sg (iCells p) H with hM
  set Xs := XsAt p E sg H with hXs
  obtain ⟨hrows1, hrows0, hNhN, hent⟩ := descOut_stage p E sg hd1 hk1 H hHD M rfl Xs rfl
  set Nh := stNh p M H with hNh
  set Sh := sHatM p M Xs H with hSh
  set S' := (stSV p M Xs H).1 with hS'
  set V := (stSV p M Xs H).2 with hV
  set zz : Fin s → ℕ → ℝ := fun i b =>
    compressedTensor (descOut p E sg) p.d p.k (us i) H (b / p.d) * xN (us i) (b % p.d) with hzz
  -- the estimator vectors on the noiseless views are the compressed tensors
  have hcs : ∀ h, 1 ≤ h → h ≤ p.D → IsCoisometryStage (descOut p E sg) p.d p.k h :=
    fun h h1 h2 => descOut_coisometry p E sg hd1 hk1 h h1 h2
  obtain ⟨_, _, _, _, _, _, hrowsF⟩ := descOut_facts p E sg hd1 hk1
  have hrowsM : ∀ l ≤ H, gRows M p.k (p.k * p.d) l ≤ p.k := fun l hl =>
    descM_rows p E sg (iCells p) hN0 hk1 (iCells_init p) H hHD.le l (by omega) (by omega)
  have hcM : ∀ z < H * (1 + p.k * (p.k * p.d)), M z = (descOut p E sg).getD z 0 := by
    intro z hz
    have hzF : z < iF p.d p.k p.D := by
      have : H * (1 + p.k * (p.k * p.d)) ≤ iF p.d p.k p.D := Nat.mul_le_mul_right _ hHD.le
      omega
    rw [descOut_getD, if_pos (by omega), descM_low p E sg (iCells p) H p.D hHD.le z hz]
  have hz : ∀ i, ∀ b < Nh, zM p M (Xu p.d (us i)) H 1 b = zz i b := by
    intro i b hb
    have hbd : b / p.d < stageRows (descOut p E sg) p.d p.k H := by
      rw [Nat.div_lt_iff_lt_mul hd0, hrows0]; exact hb
    have hbk : b / p.d < p.k := by
      have := (Nat.div_lt_iff_lt_mul hd0).2 (lt_of_lt_of_le hb hNhN)
      exact this
    have hbm : b % p.d < p.d := Nat.mod_lt _ hd0
    simp only [zM, hzz]
    rw [yV_congr (cellR' := fun z => (descOut p E sg).getD z 0) (X' := Xu p.d (us i)) rfl hrowsM hcM
      (fun _ _ _ _ => rfl) H le_rfl (b / p.d) hbk,
      ← ct_eq_yV (descOut p E sg) p.d p.k p.D hd0 hcs (us i) 1 p.D H hHD.le (b / p.d) hbd,
      Xu_view (us i) (1 * p.D + H) (b % p.d) hbm]
  have hclose' : ∀ a < Nh, ∀ b < Nh, |Sh a b - ∑ i, cc i * zz i a * zz i b| ≤ ε := by
    intro a ha b hb
    have := hclose a ha b hb
    rw [Finset.sum_congr rfl fun i _ => by rw [hz i a ha, hz i b hb]] at this
    exact this
  -- the Jacobi output
  have hconj : ∀ a < Nh, ∀ b < Nh, S' a b = conjM Nh V Sh a b := jacFinal_conj Nh p.tJ Sh
  have hrow : ∀ a < Nh, ∀ b < Nh, mulTM Nh V V a b = if a = b then 1 else 0 := stage_V_orth p M Xs H
  have hoff : ∀ a < Nh, ∀ b < Nh, a ≠ b → |S' a b| ≤ ε :=
    jacFinal_off Nh (p.k * p.d) p.tJ hNhN Sh (fun a _ b _ => sHatM_symm p M Xs H a b) hL hε
      (fun a _ b _ => sHatM_abs p M Xs H hL.le a b) htJ
  have hres := resid_bound Nh (p.k * p.d) p.k s hNhN hsk hε Sh cc hc zz hclose' S' V hconj hrow hoff
  have hsel : stSel p M Xs H = selL S' (3 * ((p.k * p.d : ℕ) : ℝ) * ε) p.k Nh := by
    simp only [stSel, hθ]; rfl
  -- the residuals
  have hres_i : ∀ i, compressionResidual (descOut p E sg) p.d p.k (us i) (H + 1) =
      ∑ r ∈ (range Nh).filter (fun r => r ∉ selL S' (3 * ((p.k * p.d : ℕ) : ℝ) * ε) p.k Nh),
        (∑ a ∈ range Nh, V r a * zz i a) ^ 2 := by
    intro i
    rw [resid_stage p E sg hd1 hk1 H hHD M rfl Xs rfl (us i), hsel]
  calc ∑ i, cc i * compressionResidual (descOut p E sg) p.d p.k (us i) (H + 1)
      = ∑ i, ∑ r ∈ (range Nh).filter (fun r => r ∉ selL S' (3 * ((p.k * p.d : ℕ) : ℝ) * ε) p.k Nh),
          cc i * (∑ a ∈ range Nh, V r a * zz i a) ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        rw [hres_i i, mul_sum]
    _ = ∑ r ∈ (range Nh).filter (fun r => r ∉ selL S' (3 * ((p.k * p.d : ℕ) : ℝ) * ε) p.k Nh),
          ∑ i, cc i * (∑ a ∈ range Nh, V r a * zz i a) ^ 2 := sum_comm
    _ ≤ 4 * ((p.k * p.d : ℕ) : ℝ) * ((p.k * p.d : ℕ) : ℝ) * ε := hres

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Mom` -/

section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # Moments of the estimator chain under independent views -/

/-! ### Congruence in the views -/

theorem yV_congrX {cR X X' : ℕ → ℝ} {d k N o D : ℕ} {l : ℕ}
    (hX : ∀ l' < l, ∀ i < d, X ((o * D + l') * d + i) = X' ((o * D + l') * d + i)) :
    ∀ a, yV cR X d k N o D l a = yV cR X' d k N o D l a := by
  induction l with
  | zero => intro a; rfl
  | succ l ih =>
    intro a
    simp only [yV]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i hi => ?_
    rw [ih (fun l' hl' i hi => hX l' (by omega) i hi) c, hX l (by omega) i (mem_range.1 hi)]

theorem lt_succ_mul {l d i : ℕ} (hi : i < d) : l * d + i < (l + 1) * d := by
  rw [add_one_mul]; exact Nat.add_lt_add_left hi _

theorem lt_succ_mul' {l d j : ℕ} (hj : j < l * d) : j < (l + 1) * d :=
  lt_of_lt_of_le hj (Nat.mul_le_mul_right d (Nat.le_succ l))

theorem gC_congrX {cR X X' : ℕ → ℝ} {d k N : ℕ} {s2 : ℝ} {l : ℕ}
    (hX : ∀ j < l * d, X j = X' j) :
    ∀ a a', gC cR X d k N s2 l a a' = gC cR X' d k N s2 l a a' := by
  induction l with
  | zero => intro a a'; rfl
  | succ l ih =>
    intro a a'
    simp only [gC]
    have hX' : ∀ j < l * d, X j = X' j := fun j hj => hX j (lt_succ_mul' hj)
    refine sum_congr rfl fun c _ => sum_congr rfl fun i hi =>
      sum_congr rfl fun c' _ => sum_congr rfl fun i' hi' => ?_
    rw [mem_range] at hi hi'
    rw [ih hX' c c', hX (l * d + i) (lt_succ_mul hi), hX (l * d + i') (lt_succ_mul hi')]

theorem gP_congrX {cR X X' : ℕ → ℝ} {d k N : ℕ} {s2 : ℝ} {l : ℕ}
    (hX : ∀ j < (l + 1) * d, X j = X' j) : gP cR X d k N s2 l = gP cR X' d k N s2 l := by
  unfold gP
  have h1 : ∀ j < l * d, X j = X' j := fun j hj => hX j (lt_succ_mul' hj)
  rw [sum_congr rfl fun a _ => gC_congrX (s2 := s2) (k := k) (N := N) h1 a a]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  rw [hX _ (lt_succ_mul (mem_range.1 hi))]

theorem gAL_congrX {cR X X' : ℕ → ℝ} {d k N : ℕ} {s2 T : ℝ} :
    ∀ l, (∀ j < l * d, X j = X' j) → gAL cR X d k N s2 T l = gAL cR X' d k N s2 T l := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hX
    simp only [gAL]
    rw [gP_congrX hX, ih (fun j hj => hX j (lt_succ_mul' hj))]

theorem yV_Xu_o (cR : ℕ → ℝ) (d k N o o' D : ℕ) (u : Fin d → ℝ) :
    ∀ l a, yV cR (Xu d u) d k N o D l a = yV cR (Xu d u) d k N o' D l a := by
  intro l
  induction l with
  | zero => intro a; rfl
  | succ l ih =>
    intro a
    simp only [yV]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i hi => ?_
    rw [ih c, Xu_view u _ i (mem_range.1 hi), Xu_view u _ i (mem_range.1 hi)]

theorem zM_Xu_o (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (u : Fin p.d → ℝ) (H o b : ℕ) :
    zM p cR (Xu p.d u) H o b = zM p cR (Xu p.d u) H 1 b := by
  unfold zM
  rw [yV_Xu_o cR p.d p.k (p.k * p.d) o 1 p.D u H (b / p.d),
    Xu_view u _ _ (Nat.mod_lt _ hd), Xu_view u _ _ (Nat.mod_lt _ hd)]

/-! ### Measurability -/

theorem measurable_yV (cR : ℕ → ℝ) (d k N o D : ℕ) :
    ∀ l a, Measurable (fun X : ℕ → ℝ => yV cR X d k N o D l a) := by
  intro l
  induction l with
  | zero => intro a; simp only [yV]; exact measurable_const
  | succ l ih =>
    intro a
    simp only [yV]
    refine Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun i _ => ?_
    have h := ih c
    fun_prop

theorem measurable_gAL (cR : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) :
    ∀ l, Measurable (fun X : ℕ → ℝ => gAL cR X d k N s2 T l) := by
  intro l
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    simp only [gAL]
    exact Measurable.ite (measurableSet_le ((measurable_gP cR d k N s2 l).sub_const T)
      measurable_const) ih measurable_const

theorem measurable_zM (p : SPrm) (cR : ℕ → ℝ) (H o b : ℕ) :
    Measurable (fun X : ℕ → ℝ => zM p cR X H o b) := by
  unfold zM
  have h := measurable_yV cR p.d p.k (p.k * p.d) o p.D H (b / p.d)
  fun_prop

/-! ### Independence of functions of disjoint views -/

theorem indep_dep {n : ℕ} {α : Type*} [MeasurableSpace α] (μs : Fin n → Measure α)
    [∀ i, IsProbabilityMeasure (μs i)] (a₀ : α) (S T : Finset (Fin n)) (hST : Disjoint S T)
    {F G : (Fin n → α) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFS : ∀ V V' : Fin n → α, (∀ i ∈ S, V i = V' i) → F V = F V')
    (hGT : ∀ V V' : Fin n → α, (∀ i ∈ T, V i = V' i) → G V = G V') :
    IndepFun F G (Measure.pi μs) := by
  have hi : iIndepFun (fun i (V : Fin n → α) => V i) (Measure.pi μs) :=
    iIndepFun_pi (X := fun _ (a : α) => a) (fun _ => measurable_id.aemeasurable)
  have h := hi.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  set eS : (S → α) → (Fin n → α) := fun r i => if h : i ∈ S then r ⟨i, h⟩ else a₀ with heS_def
  set eT : (T → α) → (Fin n → α) := fun r i => if h : i ∈ T then r ⟨i, h⟩ else a₀ with heT_def
  have heS : Measurable eS := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases hiS : i ∈ S
    · simp only [heS_def, dif_pos hiS]; exact measurable_pi_apply _
    · simp only [heS_def, dif_neg hiS]; exact measurable_const
  have heT : Measurable eT := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases hiT : i ∈ T
    · simp only [heT_def, dif_pos hiT]; exact measurable_pi_apply _
    · simp only [heT_def, dif_neg hiT]; exact measurable_const
  have hF' : F = (F ∘ eS) ∘ (fun V (i : S) => V i) := by
    funext V
    simp only [Function.comp]
    exact hFS _ _ (fun i hi => by simp [heS_def, hi])
  have hG' : G = (G ∘ eT) ∘ (fun V (i : T) => V i) := by
    funext V
    simp only [Function.comp]
    exact hGT _ _ (fun i hi => by simp [heT_def, hi])
  rw [hF', hG']
  exact h.comp (hF.comp heS) (hG.comp heT)

def vset (n lo hi : ℕ) : Finset (Fin n) := univ.filter (fun j => lo ≤ j.val ∧ j.val < hi)

theorem Xc_agree {d n : ℕ} (hd : 0 < d) {V V' : Fin n → Fin d → ℝ} {lo hi : ℕ}
    (h : ∀ j : Fin n, lo ≤ j.val → j.val < hi → V j = V' j) (x : ℕ) (h1 : lo * d ≤ x)
    (h2 : x < hi * d) : Xc d n V x = Xc d n V' x := by
  unfold Xc
  split_ifs with hc
  · rw [h ⟨x / d, hc.1⟩ ((Nat.le_div_iff_mul_le hd).2 h1) ((Nat.div_lt_iff_lt_mul hd).2 h2)]
  · rfl

theorem indep_views {d n : ℕ} (hd : 0 < d) (u : Fin d → ℝ) (s2 : ℝ) {lo1 hi1 lo2 hi2 : ℕ}
    (h12 : hi1 ≤ lo2) {Φ Ψ : (ℕ → ℝ) → ℝ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hΦd : ∀ X X' : ℕ → ℝ, (∀ x, lo1 * d ≤ x → x < hi1 * d → X x = X' x) → Φ X = Φ X')
    (hΨd : ∀ X X' : ℕ → ℝ, (∀ x, lo2 * d ≤ x → x < hi2 * d → X x = X' x) → Ψ X = Ψ X') :
    IndepFun (fun V => Φ (Xc d n V)) (fun V => Ψ (Xc d n V)) (piV d n u s2) := by
  refine indep_dep (fun _ : Fin n => viewLaw d u s2) 0 (vset n lo1 hi1) (vset n lo2 hi2) ?_
    (hΦ.comp (measurable_Xc d n)) (hΨ.comp (measurable_Xc d n)) ?_ ?_
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [vset, mem_filter, mem_univ, true_and] at hj1 hj2
    omega
  · intro V V' hV
    exact hΦd _ _ fun x h1 h2 =>
      Xc_agree hd (fun j hlo hhi => hV j (by simp only [vset, mem_filter, mem_univ, true_and]; omega))
        x h1 h2
  · intro V V' hV
    exact hΨd _ _ fun x h1 h2 =>
      Xc_agree hd (fun j hlo hhi => hV j (by simp only [vset, mem_filter, mem_univ, true_and]; omega))
        x h1 h2

/-! ### The coordinates -/

theorem piV_eval_mp (d n : ℕ) (u : Fin d → ℝ) (s2 : ℝ) (j : Fin n) :
    MeasurePreserving (fun V : Fin n → Fin d → ℝ => V j) (piV d n u s2) (viewLaw d u s2) :=
  measurePreserving_eval (fun _ : Fin n => viewLaw d u s2) j

theorem piV_integral_eval (d n : ℕ) (u : Fin d → ℝ) (s2 : ℝ) (j : Fin n)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) :
    ∫ V, g (V j) ∂(piV d n u s2) = ∫ y, g y ∂(viewLaw d u s2) := by
  have h := integral_map (μ := piV d n u s2) (φ := fun V : Fin n → Fin d → ℝ => V j)
    (measurable_pi_apply j).aemeasurable (f := g) hg.aestronglyMeasurable
  rw [(piV_eval_mp d n u s2 j).map_eq] at h
  exact h.symm

theorem viewLaw_coord {d : ℕ} (xb : Fin d → ℝ) (s2 : ℝ) (i : Fin d) :
    Integrable (fun y : Fin d → ℝ => y i) (viewLaw d xb s2) ∧
      ∫ y, y i ∂(viewLaw d xb s2) = xb i := by
  have hev := measurePreserving_eval (fun j : Fin d => gaussianReal (xb j) (Real.toNNReal s2)) i
  refine ⟨?_, ?_⟩
  · exact hev.integrable_comp_of_integrable (integrable_id_gaussianReal' (xb i) (Real.toNNReal s2))
  · have h := integral_comp_eval (X := fun _ : Fin d => ℝ)
      (μ := fun j => gaussianReal (xb j) (Real.toNNReal s2)) (i := i)
      (f := fun t : ℝ => t) (by fun_prop)
    have h2 : ∫ y, y i ∂(viewLaw d xb s2) = ∫ t, t ∂(gaussianReal (xb i) (Real.toNNReal s2)) := h
    rw [h2]
    exact integral_id_gaussianReal

theorem Xc_mom (d n : ℕ) (u : Fin d → ℝ) {s2 : ℝ} (hs2 : 0 ≤ s2) (j i i' : ℕ) (hj : j < n)
    (hi : i < d) (hi' : i' < d) :
    Integrable (fun V => Xc d n V (j * d + i)) (piV d n u s2) ∧
    ∫ V, Xc d n V (j * d + i) ∂(piV d n u s2) = xN u i ∧
    Integrable (fun V => Xc d n V (j * d + i) * Xc d n V (j * d + i')) (piV d n u s2) ∧
    ∫ V, Xc d n V (j * d + i) * Xc d n V (j * d + i') ∂(piV d n u s2) =
      xN u i * xN u i' + (if i = i' then s2 else 0) := by
  have e1 : (fun V : Fin n → Fin d → ℝ => Xc d n V (j * d + i)) =
      fun V => (fun y : Fin d → ℝ => y ⟨i, hi⟩) (V ⟨j, hj⟩) :=
    funext fun V => Xc_view d n V j i hj hi
  have e2 : (fun V : Fin n → Fin d → ℝ => Xc d n V (j * d + i) * Xc d n V (j * d + i')) =
      fun V => (fun y : Fin d → ℝ => y ⟨i, hi⟩ * y ⟨i', hi'⟩) (V ⟨j, hj⟩) :=
    funext fun V => by rw [Xc_view d n V j i hj hi, Xc_view d n V j i' hj hi']
  have hmp := piV_eval_mp d n u s2 ⟨j, hj⟩
  have hx : ∀ m (hm : m < d), xN u m = u ⟨m, hm⟩ := fun m hm => by simp [xN, hm]
  have hc := viewLaw_coord u s2 ⟨i, hi⟩
  have hp := viewLaw_pair u hs2 ⟨i, hi⟩ ⟨i', hi'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hmp.integrable_comp_of_integrable hc.1
  · rw [e1, piV_integral_eval d n u s2 ⟨j, hj⟩ (measurable_pi_apply _), hc.2, hx i hi]
  · rw [e2]; exact hmp.integrable_comp_of_integrable hp.1
  · rw [e2, piV_integral_eval d n u s2 ⟨j, hj⟩
      (g := fun y : Fin d → ℝ => y ⟨i, hi⟩ * y ⟨i', hi'⟩) (by fun_prop), hp.2, hx i hi, hx i' hi']
    congr 1
    by_cases h : i = i'
    · subst h; simp
    · rw [if_neg (fun h' => h (Fin.mk.inj_iff.1 h')), if_neg h]

/-! ### The estimator chain -/

theorem yV_dep (cR : ℕ → ℝ) (d k N o D l c : ℕ) (X X' : ℕ → ℝ)
    (h : ∀ x, 0 * d ≤ x → x < (o * D + l) * d → X x = X' x) :
    yV cR X d k N o D l c = yV cR X' d k N o D l c := by
  refine yV_congrX (fun l' hl' i hi => h _ (by simp) ?_) c
  calc (o * D + l') * d + i < (o * D + l' + 1) * d := lt_succ_mul hi
    _ ≤ (o * D + l) * d := Nat.mul_le_mul_right d (by omega)

theorem coord_dep (d j i : ℕ) (hi : i < d) (X X' : ℕ → ℝ)
    (h : ∀ x, j * d ≤ x → x < (j + 1) * d → X x = X' x) : X (j * d + i) = X' (j * d + i) :=
  h _ (Nat.le_add_right _ _) (lt_succ_mul hi)

theorem yV_mom (cR : ℕ → ℝ) (d k N o D n : ℕ) (hd : 0 < d) (u : Fin d → ℝ) {s2 : ℝ}
    (hs2 : 0 ≤ s2) :
    ∀ l, o * D + l ≤ n →
      (∀ a, Integrable (fun V => yV cR (Xc d n V) d k N o D l a) (piV d n u s2)) ∧
      (∀ a a', Integrable (fun V => yV cR (Xc d n V) d k N o D l a *
        yV cR (Xc d n V) d k N o D l a') (piV d n u s2)) ∧
      (∀ a, ∫ V, yV cR (Xc d n V) d k N o D l a ∂(piV d n u s2) = yV cR (Xu d u) d k N o D l a) ∧
      (∀ a a', ∫ V, yV cR (Xc d n V) d k N o D l a * yV cR (Xc d n V) d k N o D l a'
        ∂(piV d n u s2) = gC cR (Xu d u) d k N s2 l a a') := by
  intro l
  induction l with
  | zero =>
    intro _
    simp only [yV, gC, mul_one]
    refine ⟨fun _ => integrable_const _, fun _ _ => integrable_const _, fun _ => ?_, fun _ _ => ?_⟩
    · simp
    · simp
  | succ l ih =>
    intro hl
    obtain ⟨hI1, hI2, hM1, hM2⟩ := ih (by omega)
    set j := o * D + l with hj
    have hjn : j < n := by omega
    -- the pieces
    set Y : ℕ → (Fin n → Fin d → ℝ) → ℝ := fun c V => yV cR (Xc d n V) d k N o D l c with hY
    set Xi : ℕ → (Fin n → Fin d → ℝ) → ℝ := fun i V => Xc d n V (j * d + i) with hXi
    set U : ℕ → ℕ → ℕ → ℝ := fun a c i => cR (l * (1 + k * N) + 1 + a * N + (c * d + i)) with hU
    have hYm : ∀ c, Measurable (Y c) := fun c => (measurable_yV cR d k N o D l c).comp (measurable_Xc d n)
    -- independence
    have hind1 : ∀ c i, i < d → IndepFun (Y c) (Xi i) (piV d n u s2) := by
      intro c i hi
      exact indep_views (lo1 := 0) (hi1 := j) (lo2 := j) (hi2 := j + 1) hd u s2 le_rfl
        (Φ := fun X => yV cR X d k N o D l c) (Ψ := fun X => X (j * d + i))
        (measurable_yV cR d k N o D l c) (measurable_pi_apply (j * d + i))
        (fun X X' h => yV_dep cR d k N o D l c X X' h)
        (fun X X' h => coord_dep d j i hi X X' h)
    have hind2 : ∀ c c' i i', i < d → i' < d → IndepFun (fun V => Y c V * Y c' V)
        (fun V => Xi i V * Xi i' V) (piV d n u s2) := by
      intro c c' i i' hi hi'
      exact indep_views (lo1 := 0) (hi1 := j) (lo2 := j) (hi2 := j + 1) hd u s2 le_rfl
        (Φ := fun X => yV cR X d k N o D l c * yV cR X d k N o D l c')
        (Ψ := fun X => X (j * d + i) * X (j * d + i'))
        ((measurable_yV cR d k N o D l c).mul (measurable_yV cR d k N o D l c'))
        ((measurable_pi_apply _).mul (measurable_pi_apply _))
        (fun X X' h => by rw [yV_dep cR d k N o D l c X X' h, yV_dep cR d k N o D l c' X X' h])
        (fun X X' h => by rw [coord_dep d j i hi X X' h, coord_dep d j i' hi' X X' h])
    have hXm := fun i i' (hi : i < d) (hi' : i' < d) => Xc_mom d n u hs2 j i i' hjn hi hi'
    -- the expansion of one level
    have hexp : ∀ a V, yV cR (Xc d n V) d k N o D (l + 1) a =
        ∑ c ∈ range (gRows cR k N l), ∑ i ∈ range d, U a c i * (Y c V * Xi i V) := by
      intro a V
      simp only [yV, hU, hY, hXi, hj]
      exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by ring
    have hT1 : ∀ a c i, i < d → Integrable (fun V => U a c i * (Y c V * Xi i V)) (piV d n u s2) :=
      fun a c i hi => ((hind1 c i hi).integrable_mul (hI1 c) (hXm i i hi hi).1).const_mul _
    have hT2 : ∀ a a' c i c' i', i < d → i' < d → Integrable (fun V =>
        U a c i * U a' c' i' * ((Y c V * Y c' V) * (Xi i V * Xi i' V))) (piV d n u s2) :=
      fun a a' c i c' i' hi hi' =>
        ((hind2 c c' i i' hi hi').integrable_mul (hI2 c c') (hXm i i' hi hi').2.2.1).const_mul _
    have hexp2 : ∀ a a' V, yV cR (Xc d n V) d k N o D (l + 1) a *
        yV cR (Xc d n V) d k N o D (l + 1) a' =
        ∑ c ∈ range (gRows cR k N l), ∑ i ∈ range d, ∑ c' ∈ range (gRows cR k N l),
          ∑ i' ∈ range d, U a c i * U a' c' i' * ((Y c V * Y c' V) * (Xi i V * Xi i' V)) := by
      intro a a' V
      rw [hexp a V, hexp a' V, sum_mul]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c' _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun i' _ => by ring
    refine ⟨fun a => ?_, fun a a' => ?_, fun a => ?_, fun a a' => ?_⟩
    · rw [funext (hexp a)]
      exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun i hi =>
        hT1 a c i (mem_range.1 hi)
    · rw [funext (hexp2 a a')]
      exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun i hi =>
        integrable_finsetSum _ fun c' _ => integrable_finsetSum _ fun i' hi' =>
          hT2 a a' c i c' i' (mem_range.1 hi) (mem_range.1 hi')
    · rw [funext (hexp a), integral_finsetSum _ fun c _ => integrable_finsetSum _ fun i hi =>
        hT1 a c i (mem_range.1 hi)]
      simp only [yV]
      refine sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun i hi => hT1 a c i (mem_range.1 hi)]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      rw [integral_const_mul, (hind1 c i hi').integral_fun_mul_eq_mul_integral
        (hYm c).aestronglyMeasurable
        ((measurable_pi_apply (j * d + i)).comp (measurable_Xc d n)).aestronglyMeasurable,
        hM1 c, (hXm i i hi' hi').2.1, Xu_view u (o * D + l) i hi']
      simp only [hU]
      ring
    · rw [funext (hexp2 a a'), integral_finsetSum _ fun c _ => integrable_finsetSum _ fun i hi =>
        integrable_finsetSum _ fun c' _ => integrable_finsetSum _ fun i' hi' =>
          hT2 a a' c i c' i' (mem_range.1 hi) (mem_range.1 hi')]
      simp only [gC]
      refine sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun c' _ =>
        integrable_finsetSum _ fun i' hi' => hT2 a a' c i c' i' (mem_range.1 hi) (mem_range.1 hi')]
      refine sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum _ fun c' _ => integrable_finsetSum _ fun i' hi' =>
        hT2 a a' c i c' i' (mem_range.1 hi) (mem_range.1 hi')]
      refine sum_congr rfl fun c' _ => ?_
      rw [integral_finsetSum _ fun i' hi' => hT2 a a' c i c' i' (mem_range.1 hi) (mem_range.1 hi')]
      refine sum_congr rfl fun i' hi' => ?_
      have hi1 := mem_range.1 hi
      have hi2 := mem_range.1 hi'
      rw [integral_const_mul, (hind2 c c' i i' hi1 hi2).integral_fun_mul_eq_mul_integral
        ((hYm c).mul (hYm c')).aestronglyMeasurable
        (((measurable_pi_apply (j * d + i)).comp (measurable_Xc d n)).mul
          ((measurable_pi_apply (j * d + i')).comp (measurable_Xc d n))).aestronglyMeasurable,
        hM2 c c', (hXm i i' hi1 hi2).2.2.2, Xu_view u l i hi1, Xu_view u l i' hi2]
      have e : (if i ≤ i' then (if i' ≤ i then s2 else 0) else 0) = if i = i' then s2 else 0 := by
        by_cases h1 : i = i'
        · subst h1; simp
        · rw [if_neg h1]
          rcases Nat.lt_or_gt_of_ne h1 with h2 | h2
          · rw [if_pos h2.le, if_neg (by omega)]
          · rw [if_neg (by omega)]
      rw [e]
      simp only [hU]
      ring

/-! ### The flat estimator vectors -/

theorem zM_mom (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (u : Fin p.d → ℝ) {s2 : ℝ} (hs2 : 0 ≤ s2)
    (n o H : ℕ) (hn : o * p.D + H < n) (b : ℕ) :
    Integrable (fun V => zM p cR (Xc p.d n V) H o b) (piV p.d n u s2) ∧
    ∫ V, zM p cR (Xc p.d n V) H o b ∂(piV p.d n u s2) = zM p cR (Xu p.d u) H o b ∧
    Integrable (fun V => zM p cR (Xc p.d n V) H o b ^ 2) (piV p.d n u s2) ∧
    ∫ V, zM p cR (Xc p.d n V) H o b ^ 2 ∂(piV p.d n u s2) =
      gC cR (Xu p.d u) p.d p.k (p.k * p.d) s2 H (b / p.d) (b / p.d) *
        (xN u (b % p.d) * xN u (b % p.d) + s2) := by
  obtain ⟨hI1, hI2, hM1, hM2⟩ := yV_mom cR p.d p.k (p.k * p.d) o p.D n hd u hs2 H (by omega)
  set j := o * p.D + H with hj
  have hjn : j < n := hn
  have hbm : b % p.d < p.d := Nat.mod_lt _ hd
  have hXm := Xc_mom p.d n u hs2 j (b % p.d) (b % p.d) hjn hbm hbm
  have hind1 : IndepFun (fun V => yV cR (Xc p.d n V) p.d p.k (p.k * p.d) o p.D H (b / p.d))
      (fun V => Xc p.d n V (j * p.d + b % p.d)) (piV p.d n u s2) :=
    indep_views (lo1 := 0) (hi1 := j) (lo2 := j) (hi2 := j + 1) hd u s2 le_rfl
      (measurable_yV cR p.d p.k (p.k * p.d) o p.D H (b / p.d)) (measurable_pi_apply _)
      (fun X X' h => yV_dep cR p.d p.k (p.k * p.d) o p.D H _ X X' h)
      (fun X X' h => coord_dep p.d j _ hbm X X' h)
  have hind2 : IndepFun (fun V => yV cR (Xc p.d n V) p.d p.k (p.k * p.d) o p.D H (b / p.d) *
        yV cR (Xc p.d n V) p.d p.k (p.k * p.d) o p.D H (b / p.d))
      (fun V => Xc p.d n V (j * p.d + b % p.d) * Xc p.d n V (j * p.d + b % p.d)) (piV p.d n u s2) :=
    indep_views (lo1 := 0) (hi1 := j) (lo2 := j) (hi2 := j + 1) hd u s2 le_rfl
      (Φ := fun X => yV cR X p.d p.k (p.k * p.d) o p.D H (b / p.d) *
        yV cR X p.d p.k (p.k * p.d) o p.D H (b / p.d))
      (Ψ := fun X => X (j * p.d + b % p.d) * X (j * p.d + b % p.d))
      ((measurable_yV _ _ _ _ _ _ _ _).mul (measurable_yV _ _ _ _ _ _ _ _))
      ((measurable_pi_apply _).mul (measurable_pi_apply _))
      (fun X X' h => by rw [yV_dep cR p.d p.k (p.k * p.d) o p.D H _ X X' h])
      (fun X X' h => by rw [coord_dep p.d j _ hbm X X' h])
  have hYm := (measurable_yV cR p.d p.k (p.k * p.d) o p.D H (b / p.d)).comp (measurable_Xc p.d n)
  have hXcm : Measurable (fun V : Fin n → Fin p.d → ℝ => Xc p.d n V (j * p.d + b % p.d)) :=
    (measurable_pi_apply (j * p.d + b % p.d)).comp (measurable_Xc p.d n)
  have e1 : (fun V => zM p cR (Xc p.d n V) H o b) = fun V =>
      yV cR (Xc p.d n V) p.d p.k (p.k * p.d) o p.D H (b / p.d) * Xc p.d n V (j * p.d + b % p.d) := rfl
  have e2 : (fun V => zM p cR (Xc p.d n V) H o b ^ 2) = fun V =>
      (yV cR (Xc p.d n V) p.d p.k (p.k * p.d) o p.D H (b / p.d) *
        yV cR (Xc p.d n V) p.d p.k (p.k * p.d) o p.D H (b / p.d)) *
      (Xc p.d n V (j * p.d + b % p.d) * Xc p.d n V (j * p.d + b % p.d)) := by
    funext V; simp only [zM, hj]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hind1.integrable_mul (hI1 _) hXm.1
  · rw [e1, hind1.integral_fun_mul_eq_mul_integral hYm.aestronglyMeasurable hXcm.aestronglyMeasurable,
      hM1, hXm.2.1]
    unfold zM
    rw [Xu_view u _ _ hbm]
  · rw [e2]; exact hind2.integrable_mul (hI2 _ _) hXm.2.2.1
  · rw [e2, hind2.integral_fun_mul_eq_mul_integral (hYm.mul hYm).aestronglyMeasurable
      (hXcm.mul hXcm).aestronglyMeasurable, hM2, hXm.2.2.2, if_pos rfl]

/-- The second moments of a flat estimator vector sum to `P_H` on the noiseless views. -/
theorem zM_sq_sum (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (u : Fin p.d → ℝ) (s2 : ℝ) (H : ℕ) :
    ∑ b ∈ range (gRows cR p.k (p.k * p.d) H * p.d),
      gC cR (Xu p.d u) p.d p.k (p.k * p.d) s2 H (b / p.d) (b / p.d) *
        (xN u (b % p.d) * xN u (b % p.d) + s2) =
      gP cR (Xu p.d u) p.d p.k (p.k * p.d) s2 H := by
  rw [sum_range_mul_split (gRows cR p.k (p.k * p.d) H) p.d (fun c i =>
    gC cR (Xu p.d u) p.d p.k (p.k * p.d) s2 H c c * (xN u i * xN u i + s2))]
  unfold gP
  rw [sum_mul]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  congr 1
  exact sum_congr rfl fun i hi => by rw [Xu_view u H i (mem_range.1 hi)]

/-! ### Monotonicity of the gate quantities in the noise level -/

theorem gQ_mono (cR X : ℕ → ℝ) (d k N : ℕ) {s2 s2' : ℝ} (hs2 : 0 ≤ s2) (hss : s2 ≤ s2') :
    ∀ l (w : ℕ → ℝ), gQ cR X d k N s2 l w ≤ gQ cR X d k N s2' l w := by
  intro l
  induction l with
  | zero => intro w; rw [gQ_zero, gQ_zero]
  | succ l ih =>
    intro w
    rw [gQ_succ, gQ_succ]
    have h1 := ih (gZ cR X d k N l w)
    have h2 : ∑ i ∈ range d, gQ cR X d k N s2 l (gY cR d k N l w i) ≤
        ∑ i ∈ range d, gQ cR X d k N s2' l (gY cR d k N l w i) :=
      sum_le_sum fun i _ => ih _
    have h3 : 0 ≤ ∑ i ∈ range d, gQ cR X d k N s2' l (gY cR d k N l w i) :=
      sum_nonneg fun i _ => gQ_nonneg cR X d k N (hs2.trans hss) l _
    have h4 : 0 ≤ ∑ i ∈ range d, gQ cR X d k N s2 l (gY cR d k N l w i) :=
      sum_nonneg fun i _ => gQ_nonneg cR X d k N hs2 l _
    nlinarith

theorem gC_diag_eq_gQ (cR X : ℕ → ℝ) (d k N : ℕ) (s2 : ℝ) (l a : ℕ)
    (ha : a < gRows cR k N l) :
    gC cR X d k N s2 l a a = gQ cR X d k N s2 l (fun c => if c = a then 1 else 0) := by
  unfold gQ bil
  rw [sum_eq_single a, sum_eq_single a]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (mem_range.2 ha) h
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (mem_range.2 ha) h

theorem gP_mono (cR X : ℕ → ℝ) (d k N : ℕ) {s2 s2' : ℝ} (hs2 : 0 ≤ s2) (hss : s2 ≤ s2') (l : ℕ) :
    gP cR X d k N s2 l ≤ gP cR X d k N s2' l := by
  unfold gP
  have htr : ∑ a ∈ range (gRows cR k N l), gC cR X d k N s2 l a a ≤
      ∑ a ∈ range (gRows cR k N l), gC cR X d k N s2' l a a := by
    refine sum_le_sum fun a ha => ?_
    rw [gC_diag_eq_gQ cR X d k N s2 l a (mem_range.1 ha),
      gC_diag_eq_gQ cR X d k N s2' l a (mem_range.1 ha)]
    exact gQ_mono cR X d k N hs2 hss l _
  have htr0 : 0 ≤ ∑ a ∈ range (gRows cR k N l), gC cR X d k N s2 l a a := by
    refine sum_nonneg fun a ha => ?_
    rw [gC_diag_eq_gQ cR X d k N s2 l a (mem_range.1 ha)]
    exact gQ_nonneg cR X d k N hs2 l _
  have hx0 : 0 ≤ ∑ i ∈ range d, X (l * d + i) * X (l * d + i) :=
    sum_nonneg fun i _ => mul_self_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : ∑ i ∈ range d, X (l * d + i) * X (l * d + i) + d * s2 ≤
      ∑ i ∈ range d, X (l * d + i) * X (l * d + i) + d * s2' := by nlinarith
  have hk0 : 0 ≤ ∑ i ∈ range d, X (l * d + i) * X (l * d + i) + d * s2 := by nlinarith
  exact mul_le_mul htr hk hk0 (le_trans htr0 htr)

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Bias` -/

section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # The clipping bias of one atom -/

/-- The summand of the empirical matrix for one sample. -/
def Yab (p : SPrm) (cR : ℕ → ℝ) (H : ℕ) (X : ℕ → ℝ) (a b : ℕ) : ℝ :=
  gAL cR X p.d p.k (p.k * p.d) p.s2 p.T (H + 1) *
    (clipF p.L (zM p cR X H 1 a * zM p cR X H 2 b) + clipF p.L (zM p cR X H 1 b * zM p cR X H 2 a)) / 2

theorem sHatM_eq (p : SPrm) (cR : ℕ → ℝ) (Xs : ℕ → ℕ → ℝ) (H a b : ℕ) :
    sHatM p cR Xs H a b = (∑ t ∈ range p.n, Yab p cR H (Xs t) a b) / p.n := by
  unfold sHatM Yab
  rw [← sum_div, div_div]

theorem measurable_Yab (p : SPrm) (cR : ℕ → ℝ) (H a b : ℕ) :
    Measurable (fun X : ℕ → ℝ => Yab p cR H X a b) := by
  unfold Yab
  have h1 := measurable_gAL cR p.d p.k (p.k * p.d) p.s2 p.T (H + 1)
  have h2 := measurable_zM p cR H 1 a
  have h3 := measurable_zM p cR H 2 b
  have h4 := measurable_zM p cR H 1 b
  have h5 := measurable_zM p cR H 2 a
  have hc : Measurable (clipF p.L) := by
    unfold clipF
    refine Measurable.ite (measurableSet_le (measurable_id.sub_const _) measurable_const)
      (Measurable.ite (measurableSet_le (measurable_id.add_const _) measurable_const)
        measurable_const measurable_id) measurable_const
  exact ((h1.mul ((hc.comp (h2.mul h3)).add (hc.comp (h4.mul h5)))).div_const _)

theorem Yab_abs (p : SPrm) (cR : ℕ → ℝ) (H : ℕ) (X : ℕ → ℝ) (a b : ℕ) (hL : 0 ≤ p.L) :
    |Yab p cR H X a b| ≤ p.L := by
  unfold Yab
  obtain ⟨g0, g1⟩ := gAL_mem cR X p.d p.k (p.k * p.d) p.s2 p.T (H + 1)
  have h1 := clipF_abs p.L (zM p cR X H 1 a * zM p cR X H 2 b) hL
  have h2 := clipF_abs p.L (zM p cR X H 1 b * zM p cR X H 2 a) hL
  rw [abs_div, abs_mul, abs_of_nonneg g0, abs_two]
  have h3 := abs_add_le (clipF p.L (zM p cR X H 1 a * zM p cR X H 2 b))
    (clipF p.L (zM p cR X H 1 b * zM p cR X H 2 a))
  have h4 := abs_nonneg (clipF p.L (zM p cR X H 1 a * zM p cR X H 2 b) +
    clipF p.L (zM p cR X H 1 b * zM p cR X H 2 a))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith

theorem clip_err (L y : ℝ) (hL : 0 < L) : |clipF L y - y| ≤ y ^ 2 / L := by
  rw [le_div_iff₀ hL]
  unfold clipF
  split_ifs with h1 h2
  · rw [abs_of_nonneg (by linarith)]; nlinarith
  · rw [sub_self, abs_zero, zero_mul]; positivity
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; nlinarith

/-! ### Dependence on the groups of views -/

theorem zM_dep (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (H o b : ℕ) (hH : H < p.D) (lo hi : ℕ)
    (hlo : lo ≤ o * p.D) (hhi : o * p.D + p.D ≤ hi) (X X' : ℕ → ℝ)
    (h : ∀ x, lo * p.d ≤ x → x < hi * p.d → X x = X' x) :
    zM p cR X H o b = zM p cR X' H o b := by
  unfold zM
  have hbm := Nat.mod_lt b hd
  have h1 : yV cR X p.d p.k (p.k * p.d) o p.D H (b / p.d) =
      yV cR X' p.d p.k (p.k * p.d) o p.D H (b / p.d) := by
    refine yV_congrX (fun l' hl' i hi' => h _ ?_ ?_) (b / p.d)
    · calc lo * p.d ≤ (o * p.D + l') * p.d := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _
    · calc (o * p.D + l') * p.d + i < (o * p.D + l' + 1) * p.d := lt_succ_mul hi'
        _ ≤ hi * p.d := Nat.mul_le_mul_right _ (by omega)
  have h2 : X ((o * p.D + H) * p.d + b % p.d) = X' ((o * p.D + H) * p.d + b % p.d) := by
    refine h _ ?_ ?_
    · calc lo * p.d ≤ (o * p.D + H) * p.d := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_add_right _ _
    · calc (o * p.D + H) * p.d + b % p.d < (o * p.D + H + 1) * p.d := lt_succ_mul hbm
        _ ≤ hi * p.d := Nat.mul_le_mul_right _ (by omega)
  rw [h1, h2]

theorem gA_dep (cR : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) (H D : ℕ) (hH : H < D) (X X' : ℕ → ℝ)
    (h : ∀ x, 0 * d ≤ x → x < D * d → X x = X' x) :
    gAL cR X d k N s2 T (H + 1) = gAL cR X' d k N s2 T (H + 1) :=
  gAL_congrX (H + 1) (fun j hj => h j (by simp) (lt_of_lt_of_le hj (Nat.mul_le_mul_right d hH)))

/-! ### Products over the three groups -/

theorem atom_prod (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (u : Fin p.d → ℝ) {s2 : ℝ}
    (hs2 : 0 ≤ s2) (T : ℝ) (H : ℕ) (hH : H < p.D) (a b : ℕ) :
    Integrable (fun V => gAL cR (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) s2 T (H + 1) *
      (zM p cR (Xc p.d (3 * p.D) V) H 1 a * zM p cR (Xc p.d (3 * p.D) V) H 2 b))
        (piV p.d (3 * p.D) u s2) ∧
    ∫ V, gAL cR (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) s2 T (H + 1) *
      (zM p cR (Xc p.d (3 * p.D) V) H 1 a * zM p cR (Xc p.d (3 * p.D) V) H 2 b)
        ∂(piV p.d (3 * p.D) u s2) =
      (∫ V, gAL cR (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) s2 T (H + 1) ∂(piV p.d (3 * p.D) u s2)) *
        zM p cR (Xu p.d u) H 1 a * zM p cR (Xu p.d u) H 1 b ∧
    Integrable (fun V => gAL cR (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) s2 T (H + 1) *
      (zM p cR (Xc p.d (3 * p.D) V) H 1 a * zM p cR (Xc p.d (3 * p.D) V) H 2 b) ^ 2)
        (piV p.d (3 * p.D) u s2) ∧
    ∫ V, gAL cR (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) s2 T (H + 1) *
      (zM p cR (Xc p.d (3 * p.D) V) H 1 a * zM p cR (Xc p.d (3 * p.D) V) H 2 b) ^ 2
        ∂(piV p.d (3 * p.D) u s2) =
      (∫ V, gAL cR (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) s2 T (H + 1) ∂(piV p.d (3 * p.D) u s2)) *
        (∫ V, zM p cR (Xc p.d (3 * p.D) V) H 1 a ^ 2 ∂(piV p.d (3 * p.D) u s2)) *
        (∫ V, zM p cR (Xc p.d (3 * p.D) V) H 2 b ^ 2 ∂(piV p.d (3 * p.D) u s2)) := by
  set n := 3 * p.D with hn
  have hZ1 := zM_mom p cR hd u hs2 n 1 H (by omega) a
  have hZ2 := zM_mom p cR hd u hs2 n 2 H (by omega) b
  have hAm : Measurable (fun V : Fin n → Fin p.d → ℝ =>
      gAL cR (Xc p.d n V) p.d p.k (p.k * p.d) s2 T (H + 1)) :=
    (measurable_gAL cR p.d p.k (p.k * p.d) s2 T (H + 1)).comp (measurable_Xc p.d n)
  have hAb : ∀ᵐ V ∂(piV p.d n u s2), ‖gAL cR (Xc p.d n V) p.d p.k (p.k * p.d) s2 T (H + 1)‖ ≤ 1 := by
    refine ae_of_all _ fun V => ?_
    obtain ⟨g0, g1⟩ := gAL_mem cR (Xc p.d n V) p.d p.k (p.k * p.d) s2 T (H + 1)
    rw [Real.norm_eq_abs, abs_of_nonneg g0]; exact g1
  have hZm : ∀ o c, Measurable (fun V : Fin n → Fin p.d → ℝ => zM p cR (Xc p.d n V) H o c) :=
    fun o c => (measurable_zM p cR H o c).comp (measurable_Xc p.d n)
  have hdep1 : ∀ c (X X' : ℕ → ℝ), (∀ x, p.D * p.d ≤ x → x < (2 * p.D) * p.d → X x = X' x) →
      zM p cR X H 1 c = zM p cR X' H 1 c := fun c X X' h =>
    zM_dep p cR hd H 1 c hH p.D (2 * p.D) (by omega) (by omega) X X' h
  have hdep2 : ∀ c (X X' : ℕ → ℝ), (∀ x, (2 * p.D) * p.d ≤ x → x < (3 * p.D) * p.d → X x = X' x) →
      zM p cR X H 2 c = zM p cR X' H 2 c := fun c X X' h =>
    zM_dep p cR hd H 2 c hH (2 * p.D) (3 * p.D) (by omega) (by omega) X X' h
  have hdep12 : ∀ c (X X' : ℕ → ℝ), (∀ x, p.D * p.d ≤ x → x < (3 * p.D) * p.d → X x = X' x) →
      zM p cR X H 1 c = zM p cR X' H 1 c ∧ zM p cR X H 2 c = zM p cR X' H 2 c := by
    intro c X X' h
    exact ⟨zM_dep p cR hd H 1 c hH p.D (3 * p.D) (by omega) (by omega) X X' h,
      zM_dep p cR hd H 2 c hH p.D (3 * p.D) (by omega) (by omega) X X' h⟩
  have hdepA : ∀ (X X' : ℕ → ℝ), (∀ x, 0 * p.d ≤ x → x < p.D * p.d → X x = X' x) →
      gAL cR X p.d p.k (p.k * p.d) s2 T (H + 1) = gAL cR X' p.d p.k (p.k * p.d) s2 T (H + 1) :=
    fun X X' h => gA_dep cR p.d p.k (p.k * p.d) s2 T H p.D hH X X' h
  -- independence
  have i12 : IndepFun (fun V => zM p cR (Xc p.d n V) H 1 a) (fun V => zM p cR (Xc p.d n V) H 2 b)
      (piV p.d n u s2) :=
    indep_views (lo1 := p.D) (hi1 := 2 * p.D) (lo2 := 2 * p.D) (hi2 := 3 * p.D) hd u s2 le_rfl
      (Φ := fun X => zM p cR X H 1 a) (Ψ := fun X => zM p cR X H 2 b)
      (measurable_zM p cR H 1 a) (measurable_zM p cR H 2 b) (hdep1 a) (hdep2 b)
  have i12s : IndepFun (fun V => zM p cR (Xc p.d n V) H 1 a ^ 2)
      (fun V => zM p cR (Xc p.d n V) H 2 b ^ 2) (piV p.d n u s2) :=
    indep_views (lo1 := p.D) (hi1 := 2 * p.D) (lo2 := 2 * p.D) (hi2 := 3 * p.D) hd u s2 le_rfl
      (Φ := fun X => zM p cR X H 1 a ^ 2) (Ψ := fun X => zM p cR X H 2 b ^ 2)
      ((measurable_zM p cR H 1 a).pow_const 2) ((measurable_zM p cR H 2 b).pow_const 2)
      (fun X X' h => by rw [hdep1 a X X' h]) (fun X X' h => by rw [hdep2 b X X' h])
  have iA : IndepFun (fun V => gAL cR (Xc p.d n V) p.d p.k (p.k * p.d) s2 T (H + 1))
      (fun V => zM p cR (Xc p.d n V) H 1 a * zM p cR (Xc p.d n V) H 2 b) (piV p.d n u s2) :=
    indep_views (lo1 := 0) (hi1 := p.D) (lo2 := p.D) (hi2 := 3 * p.D) hd u s2 le_rfl
      (Φ := fun X => gAL cR X p.d p.k (p.k * p.d) s2 T (H + 1))
      (Ψ := fun X => zM p cR X H 1 a * zM p cR X H 2 b)
      (measurable_gAL cR p.d p.k (p.k * p.d) s2 T (H + 1))
      ((measurable_zM p cR H 1 a).mul (measurable_zM p cR H 2 b)) hdepA
      (fun X X' h => by rw [(hdep12 a X X' h).1, (hdep12 b X X' h).2])
  have iA2 : IndepFun (fun V => gAL cR (Xc p.d n V) p.d p.k (p.k * p.d) s2 T (H + 1))
      (fun V => (zM p cR (Xc p.d n V) H 1 a * zM p cR (Xc p.d n V) H 2 b) ^ 2) (piV p.d n u s2) :=
    indep_views (lo1 := 0) (hi1 := p.D) (lo2 := p.D) (hi2 := 3 * p.D) hd u s2 le_rfl
      (Φ := fun X => gAL cR X p.d p.k (p.k * p.d) s2 T (H + 1))
      (Ψ := fun X => (zM p cR X H 1 a * zM p cR X H 2 b) ^ 2)
      (measurable_gAL cR p.d p.k (p.k * p.d) s2 T (H + 1))
      (((measurable_zM p cR H 1 a).mul (measurable_zM p cR H 2 b)).pow_const 2) hdepA
      (fun X X' h => by rw [(hdep12 a X X' h).1, (hdep12 b X X' h).2])
  have hI12 : Integrable (fun V => zM p cR (Xc p.d n V) H 1 a * zM p cR (Xc p.d n V) H 2 b)
      (piV p.d n u s2) := i12.integrable_mul hZ1.1 hZ2.1
  have hI12s : Integrable (fun V => (zM p cR (Xc p.d n V) H 1 a * zM p cR (Xc p.d n V) H 2 b) ^ 2)
      (piV p.d n u s2) := by
    have := i12s.integrable_mul hZ1.2.2.1 hZ2.2.2.1
    refine this.congr (ae_of_all _ fun V => ?_)
    simp only [Pi.mul_apply]; ring
  refine ⟨hI12.bdd_mul hAm.aestronglyMeasurable hAb, ?_,
    hI12s.bdd_mul hAm.aestronglyMeasurable hAb, ?_⟩
  · rw [iA.integral_fun_mul_eq_mul_integral hAm.aestronglyMeasurable
      ((hZm 1 a).mul (hZm 2 b)).aestronglyMeasurable,
      i12.integral_fun_mul_eq_mul_integral (hZm 1 a).aestronglyMeasurable
        (hZm 2 b).aestronglyMeasurable, hZ1.2.1, hZ2.2.1, zM_Xu_o p cR hd u H 2 b]
    ring
  · rw [iA2.integral_fun_mul_eq_mul_integral hAm.aestronglyMeasurable
      (((hZm 1 a).mul (hZm 2 b)).pow_const 2).aestronglyMeasurable]
    have e : (fun V => (zM p cR (Xc p.d n V) H 1 a * zM p cR (Xc p.d n V) H 2 b) ^ 2) =
        fun V => zM p cR (Xc p.d n V) H 1 a ^ 2 * zM p cR (Xc p.d n V) H 2 b ^ 2 := by
      funext V; ring
    rw [e, i12s.integral_fun_mul_eq_mul_integral ((hZm 1 a).pow_const 2).aestronglyMeasurable
      ((hZm 2 b).pow_const 2).aestronglyMeasurable]
    ring

/-! ### The pass probability of the gate -/

theorem gA_int_le (cR : ℕ → ℝ) (d k N H : ℕ) (hd : 0 < d) {s2 T : ℝ} (hs2 : 0 < s2) (hT : 0 < T)
    (u : Fin d → ℝ) (n : ℕ) (hn : H < n) :
    ∫ V, gAL cR (Xc d n V) d k N s2 T (H + 1) ∂(piV d n u s2) ≤
      4 * T ^ 2 * (Real.exp 3 ^ (H + 1) * ((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2) := by
  set S : Set (Fin n → Fin d → ℝ) := {V | gP cR (Xc d n V) d k N s2 H ≤ T} with hS
  have hSm : MeasurableSet S :=
    measurableSet_le ((measurable_gP cR d k N s2 H).comp (measurable_Xc d n)) measurable_const
  have hAm : Measurable (fun V : Fin n → Fin d → ℝ => gAL cR (Xc d n V) d k N s2 T (H + 1)) :=
    (measurable_gAL cR d k N s2 T (H + 1)).comp (measurable_Xc d n)
  have hle : ∀ V, gAL cR (Xc d n V) d k N s2 T (H + 1) ≤ S.indicator 1 V := by
    intro V
    simp only [gAL]
    split_ifs with h
    · have hV : V ∈ S := by show gP cR (Xc d n V) d k N s2 H ≤ T; linarith
      rw [Set.indicator_of_mem hV]
      exact (gAL_mem cR (Xc d n V) d k N s2 T H).2
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) V
  have h1 : ∫ V, gAL cR (Xc d n V) d k N s2 T (H + 1) ∂(piV d n u s2) ≤ (piV d n u s2).real S := by
    rw [← integral_indicator_one hSm]
    refine integral_mono ?_ ?_ hle
    · refine Integrable.of_bound hAm.aestronglyMeasurable 1 (ae_of_all _ fun V => ?_)
      obtain ⟨g0, g1⟩ := gAL_mem cR (Xc d n V) d k N s2 T (H + 1)
      rw [Real.norm_eq_abs, abs_of_nonneg g0]; exact g1
    · exact (integrable_const (1 : ℝ)).indicator hSm
  have h2 := gate_pass_small cR d k N H hd hs2 hT u n hn
  have hP2 : 0 ≤ gP cR (Xu d u) d k N (2 * s2) H := gP_nonneg cR _ d k N (by positivity) H
  have hB : ENNReal.ofReal (4 * T ^ 2 * (Real.exp 3 ^ (H + 1) *
        ((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2)) =
      ENNReal.ofReal (4 * T ^ 2) * (ENNReal.ofReal (Real.exp 3) ^ (H + 1) *
        ENNReal.ofReal (((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2)) := by
    rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * T ^ 2),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.exp 3 ^ (H + 1)),
      ENNReal.ofReal_pow (Real.exp_pos 3).le]
  rw [← hB] at h2
  have h3 : (piV d n u s2).real S ≤ 4 * T ^ 2 * (Real.exp 3 ^ (H + 1) *
      ((gP cR (Xu d u) d k N (2 * s2) H + T)⁻¹) ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  linarith

/-! ### The bias -/

theorem atom_bias (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (hs2 : 0 < p.s2) (hT : 0 < p.T)
    (hL : 0 < p.L) (H : ℕ) (hH : H < p.D) (u : Fin p.d → ℝ) (a b : ℕ)
    (ha : a < gRows cR p.k (p.k * p.d) H * p.d) (hb : b < gRows cR p.k (p.k * p.d) H * p.d) :
    |∫ V, Yab p cR H (Xc p.d (3 * p.D) V) a b ∂(piV p.d (3 * p.D) u p.s2) -
      (∫ V, gAL cR (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) p.s2 p.T (H + 1)
        ∂(piV p.d (3 * p.D) u p.s2)) * zM p cR (Xu p.d u) H 1 a * zM p cR (Xu p.d u) H 1 b| ≤
      4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L := by
  set n := 3 * p.D with hn
  set ν := piV p.d n u p.s2 with hν
  set A : (Fin n → Fin p.d → ℝ) → ℝ := fun V =>
    gAL cR (Xc p.d n V) p.d p.k (p.k * p.d) p.s2 p.T (H + 1) with hA
  set Z : ℕ → ℕ → (Fin n → Fin p.d → ℝ) → ℝ := fun o c V => zM p cR (Xc p.d n V) H o c with hZ
  set G := ∫ V, A V ∂ν with hG
  set P1 := gP cR (Xu p.d u) p.d p.k (p.k * p.d) p.s2 H with hP1
  set P2 := gP cR (Xu p.d u) p.d p.k (p.k * p.d) (2 * p.s2) H with hP2
  have hAm : Measurable A := (measurable_gAL cR p.d p.k (p.k * p.d) p.s2 p.T (H + 1)).comp
    (measurable_Xc p.d n)
  have hA01 : ∀ V, 0 ≤ A V ∧ A V ≤ 1 := fun V => gAL_mem _ _ _ _ _ _ _ _
  have hAb : ∀ᵐ V ∂ν, ‖A V‖ ≤ 1 := ae_of_all _ fun V => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hA01 V).1]; exact (hA01 V).2
  have hG0 : 0 ≤ G := integral_nonneg fun V => (hA01 V).1
  -- the second moments of the flat estimators
  have hZsq : ∀ o, 1 ≤ o → o ≤ 2 → ∀ c, c < gRows cR p.k (p.k * p.d) H * p.d →
      0 ≤ ∫ V, Z o c V ^ 2 ∂ν ∧ ∫ V, Z o c V ^ 2 ∂ν ≤ P1 := by
    intro o ho1 ho2 c hc
    have hoD : o * p.D + H < n := by
      have := Nat.mul_le_mul_right p.D ho2
      omega
    refine ⟨integral_nonneg fun V => sq_nonneg _, ?_⟩
    rw [hP1, ← zM_sq_sum p cR hd u p.s2 H]
    have hterm : ∀ c' ∈ range (gRows cR p.k (p.k * p.d) H * p.d),
        0 ≤ gC cR (Xu p.d u) p.d p.k (p.k * p.d) p.s2 H (c' / p.d) (c' / p.d) *
          (xN u (c' % p.d) * xN u (c' % p.d) + p.s2) := by
      intro c' _
      rw [← (zM_mom p cR hd u hs2.le n o H hoD c').2.2.2]
      exact integral_nonneg fun V => sq_nonneg _
    have := single_le_sum hterm (mem_range.2 hc)
    rw [(zM_mom p cR hd u hs2.le n o H hoD c).2.2.2]
    exact this
  -- the gate pass probability
  have hGle := gA_int_le cR p.d p.k (p.k * p.d) H hd hs2 hT u n (by omega)
  have hP1le : P1 ≤ P2 := gP_mono cR (Xu p.d u) p.d p.k (p.k * p.d) hs2.le (by linarith) H
  have hP10 : 0 ≤ P1 := gP_nonneg cR _ p.d p.k (p.k * p.d) hs2.le H
  have hGP : G * (P1 * P1) ≤ 4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) := by
    have hPT : 0 < P2 + p.T := by linarith
    have hfrac : P1 * P1 * ((P2 + p.T)⁻¹) ^ 2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    calc G * (P1 * P1) ≤ 4 * p.T ^ 2 * (Real.exp 3 ^ (H + 1) * ((P2 + p.T)⁻¹) ^ 2) * (P1 * P1) :=
          mul_le_mul_of_nonneg_right hGle (by positivity)
      _ = 4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) * (P1 * P1 * ((P2 + p.T)⁻¹) ^ 2) := by ring
      _ ≤ 4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) * 1 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = _ := mul_one _
  -- one clipped term
  have hone : ∀ c c', c < gRows cR p.k (p.k * p.d) H * p.d → c' < gRows cR p.k (p.k * p.d) H * p.d →
      Integrable (fun V => A V * clipF p.L (Z 1 c V * Z 2 c' V)) ν ∧
      |∫ V, A V * clipF p.L (Z 1 c V * Z 2 c' V) ∂ν -
        G * zM p cR (Xu p.d u) H 1 c * zM p cR (Xu p.d u) H 1 c'| ≤ G * (P1 * P1) / p.L := by
    intro c c' hc hc'
    obtain ⟨hI1, hE1, hI2, hE2⟩ := atom_prod p cR hd u hs2.le p.T H hH c c'
    have hclm : Measurable (clipF p.L) := by
      unfold clipF
      refine Measurable.ite (measurableSet_le (measurable_id.sub_const _) measurable_const)
        (Measurable.ite (measurableSet_le (measurable_id.add_const _) measurable_const)
          measurable_const measurable_id) measurable_const
    have hZm : ∀ o c, Measurable (Z o c) := fun o c =>
      (measurable_zM p cR H o c).comp (measurable_Xc p.d n)
    have hIc : Integrable (fun V => A V * clipF p.L (Z 1 c V * Z 2 c' V)) ν := by
      refine Integrable.of_bound (hAm.mul (hclm.comp ((hZm 1 c).mul (hZm 2 c')))).aestronglyMeasurable
        p.L (ae_of_all _ fun V => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA01 V).1]
      have := clipF_abs p.L (Z 1 c V * Z 2 c' V) hL.le
      nlinarith [(hA01 V).2, abs_nonneg (clipF p.L (Z 1 c V * Z 2 c' V))]
    refine ⟨hIc, ?_⟩
    have hsub : ∫ V, A V * clipF p.L (Z 1 c V * Z 2 c' V) ∂ν -
        G * zM p cR (Xu p.d u) H 1 c * zM p cR (Xu p.d u) H 1 c' =
        ∫ V, A V * (clipF p.L (Z 1 c V * Z 2 c' V) - Z 1 c V * Z 2 c' V) ∂ν := by
      rw [← hE1, ← integral_sub hIc hI1]
      congr 1; funext V; ring
    rw [hsub]
    have hint : Integrable (fun V => A V * (clipF p.L (Z 1 c V * Z 2 c' V) - Z 1 c V * Z 2 c' V)) ν :=
      (hIc.sub hI1).congr (ae_of_all _ fun V => by simp only [Pi.sub_apply]; ring)
    calc |∫ V, A V * (clipF p.L (Z 1 c V * Z 2 c' V) - Z 1 c V * Z 2 c' V) ∂ν|
        ≤ ∫ V, |A V * (clipF p.L (Z 1 c V * Z 2 c' V) - Z 1 c V * Z 2 c' V)| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ V, A V * (Z 1 c V * Z 2 c' V) ^ 2 / p.L ∂ν := by
          refine integral_mono hint.abs (hI2.div_const _) fun V => ?_
          rw [abs_mul, abs_of_nonneg (hA01 V).1, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (clip_err p.L _ hL) (hA01 V).1
      _ = (∫ V, A V * (Z 1 c V * Z 2 c' V) ^ 2 ∂ν) / p.L := integral_div _ _
      _ ≤ G * (P1 * P1) / p.L := by
          rw [hE2]
          apply div_le_div_of_nonneg_right _ hL.le
          obtain ⟨h10, h11⟩ := hZsq 1 le_rfl (by norm_num) c hc
          obtain ⟨h20, h21⟩ := hZsq 2 (by norm_num) le_rfl c' hc'
          have : (∫ V, Z 1 c V ^ 2 ∂ν) * (∫ V, Z 2 c' V ^ 2 ∂ν) ≤ P1 * P1 :=
            mul_le_mul h11 h21 h20 hP10
          calc G * (∫ V, Z 1 c V ^ 2 ∂ν) * (∫ V, Z 2 c' V ^ 2 ∂ν)
              = G * ((∫ V, Z 1 c V ^ 2 ∂ν) * (∫ V, Z 2 c' V ^ 2 ∂ν)) := by ring
            _ ≤ G * (P1 * P1) := mul_le_mul_of_nonneg_left this hG0
  obtain ⟨hIab, hab⟩ := hone a b ha hb
  obtain ⟨hIba, hba⟩ := hone b a hb ha
  have hY : ∫ V, Yab p cR H (Xc p.d n V) a b ∂ν =
      ((∫ V, A V * clipF p.L (Z 1 a V * Z 2 b V) ∂ν) +
        ∫ V, A V * clipF p.L (Z 1 b V * Z 2 a V) ∂ν) / 2 := by
    rw [← integral_add hIab hIba, ← integral_div]
    congr 1; funext V
    simp only [Yab, hA, hZ]; ring
  rw [hY]
  have hsym : G * zM p cR (Xu p.d u) H 1 b * zM p cR (Xu p.d u) H 1 a =
      G * zM p cR (Xu p.d u) H 1 a * zM p cR (Xu p.d u) H 1 b := by ring
  rw [hsym] at hba
  have key : ((∫ V, A V * clipF p.L (Z 1 a V * Z 2 b V) ∂ν) +
        ∫ V, A V * clipF p.L (Z 1 b V * Z 2 a V) ∂ν) / 2 -
      G * zM p cR (Xu p.d u) H 1 a * zM p cR (Xu p.d u) H 1 b =
      ((∫ V, A V * clipF p.L (Z 1 a V * Z 2 b V) ∂ν -
          G * zM p cR (Xu p.d u) H 1 a * zM p cR (Xu p.d u) H 1 b) +
        (∫ V, A V * clipF p.L (Z 1 b V * Z 2 a V) ∂ν -
          G * zM p cR (Xu p.d u) H 1 a * zM p cR (Xu p.d u) H 1 b)) / 2 := by ring
  rw [key, abs_div, abs_two]
  have htri := abs_add_le (∫ V, A V * clipF p.L (Z 1 a V * Z 2 b V) ∂ν -
          G * zM p cR (Xu p.d u) H 1 a * zM p cR (Xu p.d u) H 1 b)
        (∫ V, A V * clipF p.L (Z 1 b V * Z 2 a V) ∂ν -
          G * zM p cR (Xu p.d u) H 1 a * zM p cR (Xu p.d u) H 1 b)
  have hfin : G * (P1 * P1) / p.L ≤ 4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L :=
    div_le_div_of_nonneg_right hGP hL.le
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have : 4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L * 2 =
      4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L + 4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L := by ring
  rw [this]
  linarith

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Meas` -/

section

open Finset MeasureTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # Measurability of the stage computations in the samples -/

/-- The discrete σ-algebra on index lists. -/
instance instMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

instance : DiscreteMeasurableSpace (List ℕ) := inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_comp_idx {ι β : Type*} [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] [MeasurableSpace β] {f : ι → Ω → β} (hf : ∀ m, Measurable (f m))
    {r : Ω → ι} (hr : Measurable r) : Measurable (fun ω => f (r ω) ω) := by
  have h : Measurable (fun q : Ω × ι => f q.2 q.1) :=
    measurable_from_prod_countable_left (fun m => hf m)
  exact h.comp (measurable_id.prodMk hr)

theorem measurable_sum_range {f : ℕ → Ω → ℝ} (hf : ∀ j, Measurable (f j)) {r : Ω → ℕ}
    (hr : Measurable r) : Measurable (fun ω => ∑ j ∈ range (r ω), f j ω) :=
  measurable_comp_idx (f := fun m ω => ∑ j ∈ range m, f j ω)
    (fun _ => Finset.measurable_sum _ fun j _ => hf j) hr

/-! ### The gate and the estimator chain -/

variable {c : Ω → ℕ → ℝ} (hc : ∀ z, Measurable fun ω => c ω z)

include hc in
theorem measurable_gRows_om (k N : ℕ) : ∀ l, Measurable (fun ω => gRows (c ω) k N l)
  | 0 => measurable_const
  | l + 1 => Nat.measurable_ceil.comp (hc _)

include hc in
theorem measurable_gC_om {X : Ω → ℕ → ℝ} (hX : ∀ j, Measurable fun ω => X ω j) (d k N : ℕ)
    (s2 : ℝ) : ∀ l a a', Measurable (fun ω => gC (c ω) (X ω) d k N s2 l a a') := by
  intro l
  induction l with
  | zero => intro a a'; exact measurable_const
  | succ l ih =>
    intro a a'
    simp only [gC]
    refine measurable_comp_idx (f := fun m ω => ∑ c' ∈ range m, ∑ i ∈ range d,
        ∑ c'' ∈ range m, ∑ i' ∈ range d,
          c ω (l * (1 + k * N) + 1 + a * N + (c' * d + i)) *
            c ω (l * (1 + k * N) + 1 + a' * N + (c'' * d + i')) *
            gC (c ω) (X ω) d k N s2 l c' c'' *
            (X ω (l * d + i) * X ω (l * d + i') + (if i ≤ i' then (if i' ≤ i then s2 else 0) else 0)))
      (fun m => ?_) (measurable_gRows_om hc k N l)
    refine Finset.measurable_sum _ fun c' _ => Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun c'' _ => Finset.measurable_sum _ fun i' _ => ?_
    exact (((hc _).mul (hc _)).mul (ih c' c'')).mul (((hX _).mul (hX _)).add measurable_const)

include hc in
theorem measurable_gP_om {X : Ω → ℕ → ℝ} (hX : ∀ j, Measurable fun ω => X ω j) (d k N : ℕ)
    (s2 : ℝ) (l : ℕ) : Measurable (fun ω => gP (c ω) (X ω) d k N s2 l) := by
  unfold gP
  refine (measurable_sum_range (fun a => measurable_gC_om hc hX d k N s2 l a a)
    (measurable_gRows_om hc k N l)).mul ?_
  exact (Finset.measurable_sum _ fun i _ => (hX _).mul (hX _)).add measurable_const

include hc in
theorem measurable_gAL_om {X : Ω → ℕ → ℝ} (hX : ∀ j, Measurable fun ω => X ω j) (d k N : ℕ)
    (s2 T : ℝ) : ∀ l, Measurable (fun ω => gAL (c ω) (X ω) d k N s2 T l) := by
  intro l
  induction l with
  | zero => exact measurable_const
  | succ l ih =>
    simp only [gAL]
    exact Measurable.ite (measurableSet_le ((measurable_gP_om hc hX d k N s2 l).sub_const T)
      measurable_const) ih measurable_const

include hc in
theorem measurable_yV_om {X : Ω → ℕ → ℝ} (hX : ∀ j, Measurable fun ω => X ω j) (d k N o D : ℕ) :
    ∀ l a, Measurable (fun ω => yV (c ω) (X ω) d k N o D l a) := by
  intro l
  induction l with
  | zero => intro a; exact measurable_const
  | succ l ih =>
    intro a
    simp only [yV]
    refine measurable_comp_idx (f := fun m ω => ∑ c' ∈ range m, ∑ i ∈ range d,
        c ω (l * (1 + k * N) + 1 + a * N + (c' * d + i)) * yV (c ω) (X ω) d k N o D l c' *
          X ω ((o * D + l) * d + i))
      (fun m => ?_) (measurable_gRows_om hc k N l)
    exact Finset.measurable_sum _ fun c' _ => Finset.measurable_sum _ fun i _ =>
      ((hc _).mul (ih c')).mul (hX _)

include hc in
theorem measurable_zM_om (p : SPrm) {X : Ω → ℕ → ℝ} (hX : ∀ j, Measurable fun ω => X ω j)
    (H o b : ℕ) : Measurable (fun ω => zM p (c ω) (X ω) H o b) := by
  unfold zM
  exact (measurable_yV_om hc hX _ _ _ _ _ _ _).mul (hX _)

theorem measurable_clipF (L : ℝ) : Measurable (clipF L) := by
  unfold clipF
  exact Measurable.ite (measurableSet_le (measurable_id.sub_const _) measurable_const)
    (Measurable.ite (measurableSet_le (measurable_id.add_const _) measurable_const)
      measurable_const measurable_id) measurable_const

include hc in
theorem measurable_Yab_om (p : SPrm) {X : Ω → ℕ → ℝ} (hX : ∀ j, Measurable fun ω => X ω j)
    (H a b : ℕ) : Measurable (fun ω => Yab p (c ω) H (X ω) a b) := by
  unfold Yab
  have h1 := measurable_gAL_om hc hX p.d p.k (p.k * p.d) p.s2 p.T (H + 1)
  have hz : ∀ o e, Measurable (fun ω => zM p (c ω) (X ω) H o e) :=
    fun o e => measurable_zM_om hc p hX H o e
  exact (h1.mul (((measurable_clipF p.L).comp ((hz 1 a).mul (hz 2 b))).add
    ((measurable_clipF p.L).comp ((hz 1 b).mul (hz 2 a))))).div_const _

include hc in
theorem measurable_sHatM_om (p : SPrm) {X : Ω → ℕ → ℕ → ℝ}
    (hX : ∀ t j, Measurable fun ω => X ω t j) (H a b : ℕ) :
    Measurable (fun ω => sHatM p (c ω) (X ω) H a b) := by
  simp only [sHatM_eq]
  exact (Finset.measurable_sum _ fun t _ => measurable_Yab_om hc p (hX t) H a b).div_const _

/-! ### The Jacobi iteration -/

theorem measurable_pivIn {S : Ω → ℕ → ℕ → ℝ} (hS : ∀ i j, Measurable fun ω => S ω i j) (a : ℕ)
    {acc : Ω → ℝ × ℕ × ℕ} (hacc : Measurable acc) :
    ∀ b, Measurable (fun ω => pivIn (S ω) a (acc ω) b) := by
  intro b
  induction b with
  | zero => exact hacc
  | succ b ih =>
    simp only [pivIn, pivStep]
    by_cases hba : b ≤ a
    · simp only [if_pos hba]; exact ih
    · simp only [if_neg hba]
      refine Measurable.ite (measurableSet_le (((hS a b).mul (hS a b)).sub
        (measurable_fst.comp ih)) measurable_const) ih ?_
      exact ((hS a b).mul (hS a b)).prodMk measurable_const

theorem measurable_pivOut {S : Ω → ℕ → ℕ → ℝ} (hS : ∀ i j, Measurable fun ω => S ω i j) (n : ℕ) :
    ∀ a, Measurable (fun ω => pivOut (S ω) n a) := by
  intro a
  induction a with
  | zero => exact measurable_const
  | succ a ih => exact measurable_pivIn hS a ih n

theorem measurable_rotCS {S : Ω → ℕ → ℕ → ℝ} (hS : ∀ i j, Measurable fun ω => S ω i j) (P Q : ℕ) :
    Measurable (fun ω => rotCS (S ω) P Q) := by
  unfold rotCS
  have h1 := hS P Q
  have h2 := hS Q Q
  have h3 := hS P P
  refine Measurable.ite (measurableSet_le (h1.mul h1) measurable_const) measurable_const ?_
  fun_prop

theorem measurable_eqF (i j : ℕ) {x : Ω → ℝ} (hx : Measurable x) :
    Measurable (fun ω => eqF i j (x ω)) := by
  unfold eqF
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · simp only [if_pos h1, if_pos h2]; exact hx
    · simp only [if_pos h1, if_neg h2]; exact measurable_const
  · simp only [if_neg h1]; exact measurable_const

theorem measurable_jM {P Q : Ω → ℕ} (hP : Measurable P) (hQ : Measurable Q) {cc s : Ω → ℝ}
    (hcc : Measurable cc) (hs : Measurable s) (a e : ℕ) :
    Measurable (fun ω => jM (P ω) (Q ω) (cc ω) (s ω) a e) := by
  refine measurable_comp_idx (ι := ℕ × ℕ) (f := fun pq ω => jM pq.1 pq.2 (cc ω) (s ω) a e)
    (fun pq => ?_) (hP.prodMk hQ)
  unfold jM
  exact ((measurable_eqF a e (measurable_const.add ((measurable_eqF a pq.1 (hcc.sub_const 1)).add
    (measurable_eqF a pq.2 (hcc.sub_const 1))))).add
      (measurable_eqF a pq.1 (measurable_eqF e pq.2 (measurable_const.sub hs)))).add
    (measurable_eqF a pq.2 (measurable_eqF e pq.1 hs))

theorem measurable_mulM (n : ℕ) {A B : Ω → ℕ → ℕ → ℝ} (hA : ∀ i j, Measurable fun ω => A ω i j)
    (hB : ∀ i j, Measurable fun ω => B ω i j) (a b : ℕ) :
    Measurable (fun ω => mulM n (A ω) (B ω) a b) := by
  unfold mulM
  exact Finset.measurable_sum _ fun e _ => (hA a e).mul (hB e b)

theorem measurable_mulTM (n : ℕ) {A B : Ω → ℕ → ℕ → ℝ} (hA : ∀ i j, Measurable fun ω => A ω i j)
    (hB : ∀ i j, Measurable fun ω => B ω i j) (a b : ℕ) :
    Measurable (fun ω => mulTM n (A ω) (B ω) a b) := by
  unfold mulTM
  exact Finset.measurable_sum _ fun e _ => (hA a e).mul (hB b e)

theorem measurable_jacStepM (n : ℕ) {S V : Ω → ℕ → ℕ → ℝ} (hS : ∀ i j, Measurable fun ω => S ω i j)
    (hV : ∀ i j, Measurable fun ω => V ω i j) :
    (∀ i j, Measurable fun ω => (jacStepM n (S ω) (V ω)).1 i j) ∧
      (∀ i j, Measurable fun ω => (jacStepM n (S ω) (V ω)).2 i j) := by
  have hpo := measurable_pivOut hS n n
  have hP : Measurable (fun ω => (pivOut (S ω) n n).2.1) := measurable_fst.comp (measurable_snd.comp hpo)
  have hQ : Measurable (fun ω => (pivOut (S ω) n n).2.2) := measurable_snd.comp (measurable_snd.comp hpo)
  have hcs : Measurable (fun ω => rotCS (S ω) (pivOut (S ω) n n).2.1 (pivOut (S ω) n n).2.2) :=
    measurable_comp_idx (ι := ℕ × ℕ) (f := fun pq ω => rotCS (S ω) pq.1 pq.2)
      (fun pq => measurable_rotCS hS pq.1 pq.2) (hP.prodMk hQ)
  have hJ : ∀ a e, Measurable (fun ω => jM (pivOut (S ω) n n).2.1 (pivOut (S ω) n n).2.2
      (rotCS (S ω) (pivOut (S ω) n n).2.1 (pivOut (S ω) n n).2.2).1
      (rotCS (S ω) (pivOut (S ω) n n).2.1 (pivOut (S ω) n n).2.2).2 a e) :=
    fun a e => measurable_jM hP hQ (measurable_fst.comp hcs) (measurable_snd.comp hcs) a e
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · exact measurable_mulTM n (fun a b => measurable_mulM n hJ hS a b) hJ i j
  · exact measurable_mulM n hJ hV i j

theorem measurable_jacM (n : ℕ) {S V : Ω → ℕ → ℕ → ℝ} (hS : ∀ i j, Measurable fun ω => S ω i j)
    (hV : ∀ i j, Measurable fun ω => V ω i j) :
    ∀ t, (∀ i j, Measurable fun ω => (jacM n (S ω) (V ω) t).1 i j) ∧
      (∀ i j, Measurable fun ω => (jacM n (S ω) (V ω) t).2 i j) := by
  intro t
  induction t with
  | zero => exact ⟨hS, hV⟩
  | succ t ih => exact measurable_jacStepM n ih.1 ih.2

theorem measurable_jacFinal (tJ : ℕ) {Nh : Ω → ℕ} (hNh : Measurable Nh) {S : Ω → ℕ → ℕ → ℝ}
    (hS : ∀ i j, Measurable fun ω => S ω i j) :
    (∀ i j, Measurable fun ω => (jacFinal (Nh ω) tJ (S ω)).1 i j) ∧
      (∀ i j, Measurable fun ω => (jacFinal (Nh ω) tJ (S ω)).2 i j) := by
  have hfix : ∀ m, (∀ i j, Measurable fun ω => (jacFinal m tJ (S ω)).1 i j) ∧
      (∀ i j, Measurable fun ω => (jacFinal m tJ (S ω)).2 i j) := by
    intro m
    unfold jacFinal
    by_cases hm : 2 ≤ m
    · simp only [if_pos hm]
      exact measurable_jacM m hS (V := fun _ => idM) (fun _ _ => measurable_const) tJ
    · simp only [if_neg hm]
      exact ⟨hS, fun _ _ => measurable_const⟩
  exact ⟨fun i j => measurable_comp_idx (f := fun m ω => (jacFinal m tJ (S ω)).1 i j)
      (fun m => (hfix m).1 i j) hNh,
    fun i j => measurable_comp_idx (f := fun m ω => (jacFinal m tJ (S ω)).2 i j)
      (fun m => (hfix m).2 i j) hNh⟩

theorem measurable_selL {S : Ω → ℕ → ℕ → ℝ} (hS : ∀ i j, Measurable fun ω => S ω i j) (θ : ℝ)
    (k : ℕ) : ∀ m, Measurable (fun ω => selL (S ω) θ k m) := by
  intro m
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    simp only [selL]
    refine Measurable.ite (measurableSet_le ((hS m m).sub_const θ) measurable_const) ih
      (Measurable.ite (ih (MeasurableSet.of_discrete (s := {l : List ℕ | k ≤ l.length}))) ih ?_)
    exact (Measurable.of_discrete (f := fun l : List ℕ => l ++ [m])).comp ih

/-! ### One stage -/

include hc in
theorem measurable_stage (p : SPrm) {X : Ω → ℕ → ℕ → ℝ} (hX : ∀ t j, Measurable fun ω => X ω t j)
    (H : ℕ) :
    Measurable (fun ω => stNh p (c ω) H) ∧
    (∀ i j, Measurable fun ω => (stSV p (c ω) (X ω) H).1 i j) ∧
    (∀ i j, Measurable fun ω => (stSV p (c ω) (X ω) H).2 i j) ∧
    Measurable (fun ω => stSel p (c ω) (X ω) H) := by
  have hNh : Measurable (fun ω => stNh p (c ω) H) := by
    unfold stNh
    exact (measurable_gRows_om hc p.k (p.k * p.d) H).mul_const _
  have hS : ∀ i j, Measurable fun ω => sHatM p (c ω) (X ω) H i j :=
    fun i j => measurable_sHatM_om hc p hX H i j
  have hJ := measurable_jacFinal p.tJ hNh hS
  refine ⟨hNh, hJ.1, hJ.2, ?_⟩
  unfold stSel
  exact measurable_comp_idx (f := fun m ω => selL (stSV p (c ω) (X ω) H).1 p.θ p.k m)
    (fun m => measurable_selL hJ.1 p.θ p.k m) hNh

include hc in
theorem measurable_stageCells (p : SPrm) {X : Ω → ℕ → ℕ → ℝ}
    (hX : ∀ t j, Measurable fun ω => X ω t j) (H z : ℕ) :
    Measurable (fun ω => stageCells p (c ω) (X ω) H z) := by
  obtain ⟨hNh, _, hV, hsel⟩ := measurable_stage hc p hX H
  have hlen : Measurable (fun ω => (stSel p (c ω) (X ω) H).length) :=
    (Measurable.of_discrete (f := fun l : List ℕ => l.length)).comp hsel
  unfold stageCells
  by_cases hz : z = stB0 p H
  · simp only [if_pos hz]
    exact (Measurable.of_discrete (f := fun m : ℕ => (m : ℝ))).comp hlen
  · simp only [if_neg hz]
    refine Measurable.ite ?_ ?_ (hc z)
    · by_cases h0 : stB0 p H + 1 ≤ z
      · have e : {ω | stB0 p H + 1 ≤ z ∧
            (z - (stB0 p H + 1)) / (p.k * p.d) < (stSel p (c ω) (X ω) H).length ∧
            (z - (stB0 p H + 1)) % (p.k * p.d) < stNh p (c ω) H} =
            (fun ω => (stSel p (c ω) (X ω) H).length) ⁻¹' {m | (z - (stB0 p H + 1)) / (p.k * p.d) < m} ∩
            (fun ω => stNh p (c ω) H) ⁻¹' {m | (z - (stB0 p H + 1)) % (p.k * p.d) < m} := by
          ext ω; simp [h0]
        rw [e]
        exact (hlen MeasurableSet.of_discrete).inter (hNh MeasurableSet.of_discrete)
      · have e : {ω | stB0 p H + 1 ≤ z ∧
            (z - (stB0 p H + 1)) / (p.k * p.d) < (stSel p (c ω) (X ω) H).length ∧
            (z - (stB0 p H + 1)) % (p.k * p.d) < stNh p (c ω) H} = ∅ := by
          ext ω; simp [h0]
        rw [e]; exact MeasurableSet.empty
    · have hidx : Measurable (fun ω => (stSel p (c ω) (X ω) H).getD
          ((z - (stB0 p H + 1)) / (p.k * p.d)) 0) :=
        (Measurable.of_discrete (f := fun l : List ℕ => l.getD ((z - (stB0 p H + 1)) / (p.k * p.d)) 0)).comp
          hsel
      exact measurable_comp_idx (f := fun m ω => (stSV p (c ω) (X ω) H).2 m
        ((z - (stB0 p H + 1)) % (p.k * p.d))) (fun m => hV m _) hidx

end Meas

/-! ### The description as a function of the views -/

/-- The description cells after `H` stages run on the view arrays `Xa`. -/
def descZ (p : SPrm) (Xa : ℕ → ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => iCells p
  | H + 1 => stageCells p (descZ p Xa H) (Xa H) H

theorem measurable_descZ {Ω : Type*} [MeasurableSpace Ω] (p : SPrm) {Xa : Ω → ℕ → ℕ → ℕ → ℝ}
    (hXa : ∀ H t j, Measurable fun ω => Xa ω H t j) :
    ∀ H z, Measurable (fun ω => descZ p (Xa ω) H z) := by
  intro H
  induction H with
  | zero => intro z; exact measurable_const
  | succ H ih =>
    intro z
    exact measurable_stageCells ih p (hXa H) H z

theorem descM_eq_descZ (p : SPrm) (E : Env) (sg : ℝ) :
    ∀ H, descM p E sg (iCells p) H = descZ p (fun H => XsAt p E sg H) H := by
  intro H
  induction H with
  | zero => rfl
  | succ H ih => simp only [descM, descZ, ih]

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Samp` -/

section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # One sample: its law, its views and the concentration of one stage -/

/-- One sample: a view pair and a block of `m × d` tape entries. -/
abbrev Zs (s d m : ℕ) := (Fin s × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin m × Fin d → ℝ)

/-- The law of one sample. -/
def nuS {s : ℕ} (d : ℕ) (w : Fin s → ℝ) (m : ℕ) : Measure (Zs s d m) :=
  (viewPairLaw (d := d) w).prod (Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1))

/-- The `m` views of one sample. -/
def vwz {s d m : ℕ} (u : Fin s → Fin d → ℝ) (v : ℝ) (z : Zs s d m) : Fin m → Fin d → ℝ :=
  fun l i => splitV (u z.1.1) v z.1.2.1 z.2 (l, i)

theorem measurable_vwz {s d m : ℕ} (u : Fin s → Fin d → ℝ) (v : ℝ) :
    Measurable (vwz (m := m) u v) := by
  unfold vwz splitV
  refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun i => ?_
  have hu : Measurable (fun z : Zs s d m => u z.1.1 i) :=
    (measurable_of_finite (fun j : Fin s => u j i)).comp (measurable_fst.comp measurable_fst)
  fun_prop

theorem atomLaw_isProb {s : ℕ} (w : Fin s → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    IsProbabilityMeasure (atomLaw w) := by
  constructor
  simp only [atomLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]

theorem atomLaw_real_singleton {s : ℕ} (w : Fin s → ℝ) (hw0 : ∀ i, 0 ≤ w i) (i : Fin s) :
    (atomLaw w).real {i} = w i := by
  simp only [measureReal_def, atomLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Measure.dirac_apply_of_mem (Set.mem_singleton i), mul_one, ENNReal.toReal_ofReal (hw0 i)]
  · intro j _ hj
    rw [Measure.dirac_apply' _ (measurableSet_singleton i), Set.indicator_of_notMem
      (by simpa using hj), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem nuS_isProb {s : ℕ} (d : ℕ) (w : Fin s → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (m : ℕ) : IsProbabilityMeasure (nuS d w m) := by
  haveI := atomLaw_isProb w hw0 hw1
  unfold nuS viewPairLaw; infer_instance

/-- The law of the views built from one view and one tape block. -/
theorem splitViews_law (d m : ℕ) (hm : 1 ≤ m) (x : Fin d → ℝ) (v : ℝ) (hv : 0 < v) :
    ((gaussVec d).prod (Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1))).map
      (fun p => fun (l : Fin m) (i : Fin d) => splitV x v p.1 p.2 (l, i)) =
      Measure.pi (fun _ : Fin m => viewLaw d x (m * v)) := by
  have hS := splitV_law d m hm v hv x
  have hC : (Measure.pi (fun q : Fin m × Fin d => gaussianReal (x q.2) (Real.toNNReal (m * v)))).map
      (fun f : Fin m × Fin d → ℝ => fun (l : Fin m) (i : Fin d) => f (l, i)) =
      Measure.pi (fun _ : Fin m => viewLaw d x (m * v)) := by
    have := Measure.infinitePi_map_curry
      (fun (_ : Fin m) (i : Fin d) => gaussianReal (x i) (Real.toNNReal (m * v)))
    simp only [Measure.infinitePi_eq_pi] at this
    unfold viewLaw
    exact this
  have h2 : Measurable (fun p : (Fin d → ℝ) × (Fin m × Fin d → ℝ) => splitV x v p.1 p.2) :=
    measurable_splitV x v
  have h3 : Measurable (fun f : Fin m × Fin d → ℝ => fun (l : Fin m) (i : Fin d) => f (l, i)) := by
    fun_prop
  have e : (fun p : (Fin d → ℝ) × (Fin m × Fin d → ℝ) =>
      fun (l : Fin m) (i : Fin d) => splitV x v p.1 p.2 (l, i)) =
      (fun f : Fin m × Fin d → ℝ => fun (l : Fin m) (i : Fin d) => f (l, i)) ∘
        (fun p => splitV x v p.1 p.2) := rfl
  rw [e, ← Measure.map_map h3 h2, hS, hC]

/-- The integral over one sample of a bounded function of its views is the mixture of the
integrals over the views of the atoms. -/
theorem mix_integral {s d m : ℕ} (hm : 1 ≤ m) (w : Fin s → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (u : Fin s → Fin d → ℝ) {v : ℝ} (hv : 0 < v)
    {F : (Fin m → Fin d → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ V, |F V| ≤ C) :
    ∫ z, F (vwz u v z) ∂(nuS d w m) = ∑ i, w i * ∫ V, F V ∂(piV d m (u i) (m * v)) := by
  haveI := atomLaw_isProb w hw0 hw1
  haveI : IsProbabilityMeasure (viewPairLaw (d := d) w) := by unfold viewPairLaw; infer_instance
  set ρ := Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1) with hρ
  have hbd : ∀ {α : Type _} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ),
      Measurable f → (∀ x, |f x| ≤ C) → Integrable f μ :=
    fun μ _ f hf hb => Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hintb : ∀ {α : Type _} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (f : α → ℝ), (∀ x, |f x| ≤ C) → |∫ x, f x ∂μ| ≤ C := by
    intro α _ μ _ f hb
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hb x
    · rw [probReal_univ, mul_one]
  have hFm : Measurable (fun z : Zs s d m => F (vwz u v z)) := hF.comp (measurable_vwz u v)
  rw [nuS, integral_prod _ (hbd _ _ hFm fun z => hFb _)]
  have hΦm : Measurable (fun x : Fin s × (Fin d → ℝ) × (Fin d → ℝ) =>
      ∫ g, F (vwz u v (x, g)) ∂ρ) :=
    (hFm.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable
  have hΦb : ∀ x : Fin s × (Fin d → ℝ) × (Fin d → ℝ), |∫ g, F (vwz u v (x, g)) ∂ρ| ≤ C :=
    fun x => hintb ρ _ fun g => hFb _
  rw [viewPairLaw, integral_prod _ (hbd _ _ hΦm hΦb)]
  have hΨm : Measurable (fun i : Fin s => ∫ q, ∫ g, F (vwz u v ((i, q), g)) ∂ρ
      ∂((gaussVec d).prod (gaussVec d))) := measurable_of_finite _
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atomLaw_real_singleton w hw0 i, smul_eq_mul]
  congr 1
  -- for one atom
  have hstep : ∫ q : (Fin d → ℝ) × (Fin d → ℝ), ∫ g, F (vwz u v ((i, q), g)) ∂ρ
      ∂((gaussVec d).prod (gaussVec d)) =
      ∫ G : Fin d → ℝ, ∫ g, F (fun l i' => splitV (u i) v G g (l, i')) ∂ρ ∂(gaussVec d) := by
    have := integral_fun_fst (μ := gaussVec d) (ν := gaussVec d)
      (fun G : Fin d → ℝ => ∫ g, F (fun l i' => splitV (u i) v G g (l, i')) ∂ρ)
    rw [probReal_univ, one_smul] at this
    exact this
  rw [hstep]
  have hsm : Measurable (fun p : (Fin d → ℝ) × (Fin m × Fin d → ℝ) =>
      fun (l : Fin m) (i' : Fin d) => splitV (u i) v p.1 p.2 (l, i')) := by
    have := measurable_splitV (m := m) (u i) v
    fun_prop
  rw [← integral_prod (fun p : (Fin d → ℝ) × (Fin m × Fin d → ℝ) =>
      F (fun l i' => splitV (u i) v p.1 p.2 (l, i'))) (hbd _ _ (hF.comp hsm) fun _ => hFb _),
    ← integral_map hsm.aemeasurable hF.aestronglyMeasurable, splitViews_law d m hm (u i) v hv]

/-! ### Hoeffding's inequality for the empirical means -/

theorem hoeff_one {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] (n : ℕ)
    {f : Z → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 ≤ L) (hfL : ∀ z, |f z| ≤ L) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : Fin n => ν)).real {ζ | ε ≤ ∑ t, (f (ζ t) - ∫ z, f z ∂ν)} ≤
      Real.exp (-ε ^ 2 / (2 * (n * L ^ 2))) := by
  set P := Measure.pi (fun _ : Fin n => ν) with hP
  have hind : iIndepFun (fun t (ζ : Fin n → Z) => f (ζ t) - ∫ z, f z ∂ν) P :=
    iIndepFun_pi (X := fun _ (z : Z) => f z - ∫ z, f z ∂ν) (fun _ => (hf.sub_const _).aemeasurable)
  have hmean : ∀ t : Fin n, ∫ ζ, f (ζ t) ∂P = ∫ z, f z ∂ν := fun t =>
    integral_comp_eval (μ := fun _ : Fin n => ν) (i := t) hf.aestronglyMeasurable
  have hsub : ∀ t ∈ (univ : Finset (Fin n)),
      HasSubgaussianMGF (fun ζ : Fin n → Z => f (ζ t) - ∫ z, f z ∂ν) ((‖L - -L‖₊ / 2) ^ 2) P := by
    intro t _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun ζ : Fin n → Z => f (ζ t))
      (a := -L) (b := L) (hf.comp (measurable_pi_apply t)).aemeasurable
      (ae_of_all _ fun ζ => abs_le.1 (hfL _))
    rw [hmean t] at h
    exact h
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  have hc : ((∑ _t ∈ (univ : Finset (Fin n)), (‖L - -L‖₊ / 2) ^ 2 : NNReal) : ℝ) = n * L ^ 2 := by
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [Real.norm_eq_abs, show L - -L = 2 * L by ring, abs_of_nonneg (by linarith)]
    ring
  rw [hc] at h
  exact h

theorem hoeff_two {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν] (n : ℕ)
    (hn : 0 < n) {f : Z → ℝ} (hf : Measurable f) {L : ℝ} (hL : 0 < L) (hfL : ∀ z, |f z| ≤ L)
    {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi (fun _ : Fin n => ν)).real {ζ | η < |(∑ t, f (ζ t)) / n - ∫ z, f z ∂ν|} ≤
      2 * Real.exp (-(n * η ^ 2) / (2 * L ^ 2)) := by
  set P := Measure.pi (fun _ : Fin n => ν) with hP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hoeff_one ν n hf hL.le hfL (ε := n * η) (by positivity)
  have h2 := hoeff_one ν n (f := fun z => -f z) hf.neg hL.le
    (fun z => by rw [abs_neg]; exact hfL z) (ε := n * η) (by positivity)
  have hsub : {ζ : Fin n → Z | η < |(∑ t, f (ζ t)) / n - ∫ z, f z ∂ν|} ⊆
      {ζ | (n : ℝ) * η ≤ ∑ t, (f (ζ t) - ∫ z, f z ∂ν)} ∪
        {ζ | (n : ℝ) * η ≤ ∑ t, (-f (ζ t) - ∫ z, -f z ∂ν)} := by
    intro ζ hζ
    simp only [Set.mem_setOf_eq] at hζ
    have e1 : ∑ t, (f (ζ t) - ∫ z, f z ∂ν) = n * ((∑ t, f (ζ t)) / n - ∫ z, f z ∂ν) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have e2 : ∑ t, (-f (ζ t) - ∫ z, -f z ∂ν) = n * (-((∑ t, f (ζ t)) / n - ∫ z, f z ∂ν)) := by
      rw [integral_neg, sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      ring
    rcases lt_abs.1 hζ with h | h
    · left; simp only [Set.mem_setOf_eq]; rw [e1]; nlinarith
    · right; simp only [Set.mem_setOf_eq]; rw [e2]; nlinarith
  have e : -((n : ℝ) * η) ^ 2 / (2 * (n * L ^ 2)) = -(n * η ^ 2) / (2 * L ^ 2) := by
    field_simp
  calc P.real {ζ : Fin n → Z | η < |(∑ t, f (ζ t)) / n - ∫ z, f z ∂ν|}
      ≤ P.real ({ζ | (n : ℝ) * η ≤ ∑ t, (f (ζ t) - ∫ z, f z ∂ν)} ∪
          {ζ | (n : ℝ) * η ≤ ∑ t, (-f (ζ t) - ∫ z, -f z ∂ν)}) := measureReal_mono hsub
    _ ≤ P.real {ζ | (n : ℝ) * η ≤ ∑ t, (f (ζ t) - ∫ z, f z ∂ν)} +
          P.real {ζ | (n : ℝ) * η ≤ ∑ t, (-f (ζ t) - ∫ z, -f z ∂ν)} := measureReal_union_le _ _
    _ ≤ Real.exp (-((n : ℝ) * η) ^ 2 / (2 * (n * L ^ 2))) +
          Real.exp (-((n : ℝ) * η) ^ 2 / (2 * (n * L ^ 2))) := add_le_add h1 h2
    _ = 2 * Real.exp (-(n * η ^ 2) / (2 * L ^ 2)) := by rw [e]; ring

/-- The empirical matrix of one stage is uniformly close to its mean, for fixed cells. -/
theorem stage_conc {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (p : SPrm) (hn : 0 < p.n) (hL : 0 < p.L) (Xz : Z → ℕ → ℝ) (hXz : Measurable Xz)
    (cR : ℕ → ℝ) (H N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    (Measure.pi (fun _ : Fin p.n => ν)).real {ζ | ∃ a < N, ∃ b < N,
        η < |(∑ t, Yab p cR H (Xz (ζ t)) a b) / p.n - ∫ z, Yab p cR H (Xz z) a b ∂ν|} ≤
      N * N * (2 * Real.exp (-(p.n * η ^ 2) / (2 * p.L ^ 2))) := by
  set P := Measure.pi (fun _ : Fin p.n => ν) with hP
  have hset : {ζ : Fin p.n → Z | ∃ a < N, ∃ b < N,
        η < |(∑ t, Yab p cR H (Xz (ζ t)) a b) / p.n - ∫ z, Yab p cR H (Xz z) a b ∂ν|} =
      ⋃ a ∈ range N, ⋃ b ∈ range N, {ζ | η < |(∑ t, Yab p cR H (Xz (ζ t)) a b) / p.n -
        ∫ z, Yab p cR H (Xz z) a b ∂ν|} := by
    ext ζ; simp
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hb : ∀ a ∈ range N, P.real (⋃ b ∈ range N, {ζ | η < |(∑ t, Yab p cR H (Xz (ζ t)) a b) /
      p.n - ∫ z, Yab p cR H (Xz z) a b ∂ν|}) ≤ N * (2 * Real.exp (-(p.n * η ^ 2) / (2 * p.L ^ 2))) := by
    intro a _
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have := fun b => hoeff_two ν p.n hn ((measurable_Yab p cR H a b).comp hXz) hL
      (fun z => Yab_abs p cR H (Xz z) a b hL.le) hη
    refine (sum_le_sum fun b _ => this b).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  refine (sum_le_sum hb).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

/-! ### The stage computations depend on the first `3 D d` entries of the views only -/

theorem Yab_congrX (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (H : ℕ) (hH : H < p.D)
    (X X' : ℕ → ℝ) (h : ∀ j < 3 * p.D * p.d, X j = X' j) (a b : ℕ) :
    Yab p cR H X a b = Yab p cR H X' a b := by
  have h3 : ∀ x, 0 * p.d ≤ x → x < (3 * p.D) * p.d → X x = X' x := fun x _ hx => h x hx
  have hz : ∀ o, o ≤ 2 → ∀ e, zM p cR X H o e = zM p cR X' H o e := by
    intro o ho e
    refine zM_dep p cR hd H o e hH 0 (3 * p.D) (Nat.zero_le _) ?_ X X' h3
    have := Nat.mul_le_mul_right p.D ho
    omega
  have hA : gAL cR X p.d p.k (p.k * p.d) p.s2 p.T (H + 1) =
      gAL cR X' p.d p.k (p.k * p.d) p.s2 p.T (H + 1) :=
    gA_dep cR p.d p.k (p.k * p.d) p.s2 p.T H p.D hH X X' fun x _ hx =>
      h x (lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by omega)))
  unfold Yab
  rw [hA, hz 1 (by norm_num) a, hz 2 le_rfl b, hz 1 (by norm_num) b, hz 2 le_rfl a]

theorem sHatM_congrX (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (H : ℕ) (hH : H < p.D)
    (Xs Xs' : ℕ → ℕ → ℝ) (h : ∀ t < p.n, ∀ j < 3 * p.D * p.d, Xs t j = Xs' t j) :
    sHatM p cR Xs H = sHatM p cR Xs' H := by
  funext a b
  rw [sHatM_eq, sHatM_eq]
  congr 1
  exact sum_congr rfl fun t ht => Yab_congrX p cR hd H hH _ _ (h t (mem_range.1 ht)) a b

theorem stageCells_congrX (p : SPrm) (cR : ℕ → ℝ) (hd : 0 < p.d) (H : ℕ) (hH : H < p.D)
    (Xs Xs' : ℕ → ℕ → ℝ) (h : ∀ t < p.n, ∀ j < 3 * p.D * p.d, Xs t j = Xs' t j) :
    stageCells p cR Xs H = stageCells p cR Xs' H := by
  have hS := sHatM_congrX p cR hd H hH Xs Xs' h
  unfold stageCells stSel stSV
  rw [hS]

theorem descZ_congrX (p : SPrm) (hd : 0 < p.d) (Xa Xa' : ℕ → ℕ → ℕ → ℝ)
    (h : ∀ H < p.D, ∀ t < p.n, ∀ j < 3 * p.D * p.d, Xa H t j = Xa' H t j) :
    ∀ H ≤ p.D, descZ p Xa H = descZ p Xa' H := by
  intro H
  induction H with
  | zero => intro _; rfl
  | succ H ih =>
    intro hH
    simp only [descZ]
    rw [ih (by omega), stageCells_congrX p _ hd H (by omega) (Xa H) (Xa' H) (h H (by omega))]

/-! ### The views of the construction's environment are the views of the samples -/

theorem vX_congrA {A A' : ℕ → ℝ} (G : ℕ → ℝ) (sg : ℝ) (m d : ℕ) (hd : 0 < d)
    (h : ∀ i < d, A i = A' i) (j : ℕ) : vX A G sg m d j = vX A' G sg m d j := by
  simp only [vX, xview, h (j % d) (Nat.mod_lt _ hd)]

/-- The sample number `t'` of an outcome. -/
def sampleOf {s d : ℕ} {Ω₀ : Type*} (D : ℕ)
    (ω : (ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) × (ℕ → Ω₀) × (ℕ → ℝ)) (t' : ℕ) : Zs s d (3 * D) :=
  (ω.1 t', tapeBlock d (3 * D) (fun c => ω.2.2 (t' * (3 * D * d) + c)))

theorem XsAt_eq_sample (p : SPrm) {s d : ℕ} (hpd : p.d = d) (hd : 0 < d) (v : ℝ)
    (u : Fin s → Fin d → ℝ) {Ω₀ : Type*} (H₀ : (Fin d → ℝ) → Ω₀ → Prop) (c₀ : ℕ)
    (ω : (ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) × (ℕ → Ω₀) × (ℕ → ℝ)) (H t j : ℕ)
    (hj : j < 3 * p.D * d) :
    XsAt p (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2) (Real.sqrt (3 * (p.D : ℝ) * v)) H t j =
      Xc d (3 * p.D) (vwz u v (sampleOf p.D ω (H * p.n + t))) j := by
  subst hpd
  unfold XsAt
  have hA : ∀ i < p.d, ((compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2).chan 0).answer (H * p.n + t)
      (fun _ => 0) i = (fun i => if h : i < p.d then
        (u (ω.1 (H * p.n + t)).1 + Real.sqrt v • (ω.1 (H * p.n + t)).2.1) ⟨i, h⟩ else 0) i := by
    intro i hi
    simp [compressionEnv, Env.chan, viewChannel, hi]
  rw [vX_congrA _ _ _ _ hd hA]
  have e : (fun c => (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2).gtape
      (H * (p.n * (3 * p.D * p.d)) + t * (3 * p.D * p.d) + c)) =
      fun c => ω.2.2 ((H * p.n + t) * (3 * p.D * p.d) + c) := by
    funext c
    show ω.2.2 _ = ω.2.2 _
    congr 1
    ring
  rw [e, vX_eq_Xc p.d p.D hd (u (ω.1 (H * p.n + t)).1) v (ω.1 (H * p.n + t)).2.1 _ j hj]
  rfl

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Law` -/

section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # The joint law of the samples of the construction -/

instance iidTape_isProb {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (iidTape μ) := by
  unfold iidTape; infer_instance

theorem iid_reindex_law {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (D n : ℕ) :
    (iidTape μ).map (fun ω₀ : ℕ → α => fun q : Fin D × Fin n => ω₀ ((q.1 : ℕ) * n + q.2)) =
      Measure.pi (fun _ : Fin D × Fin n => μ) := by
  unfold iidTape
  rw [Measure.map_infinitePi_infinitePi_of_inj (tapeBlock_injective n D), Measure.infinitePi_eq_pi]

theorem blocks_injective (d m D n : ℕ) :
    Function.Injective (fun q : (Fin D × Fin n) × (Fin m × Fin d) =>
      ((q.1.1 : ℕ) * n + q.1.2) * (m * d) + ((q.2.1 : ℕ) * d + q.2.2)) := by
  intro q q' h
  simp only at h
  have hB : ∀ r : Fin m × Fin d, (r.1 : ℕ) * d + r.2 < m * d := fun r =>
    calc (r.1 : ℕ) * d + r.2 < (r.1 + 1) * d := lt_succ_mul r.2.2
      _ ≤ m * d := Nat.mul_le_mul_right _ r.1.2
  have hmd : 0 < m * d := lt_of_le_of_lt (Nat.zero_le _) (hB q.2)
  have e1 : ∀ A B : ℕ, B < m * d → (A * (m * d) + B) / (m * d) = A := fun A B hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmd, Nat.div_eq_of_lt hb, zero_add]
  have e2 : ∀ A B : ℕ, B < m * d → (A * (m * d) + B) % (m * d) = B := fun A B hb => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have hA : (q.1.1 : ℕ) * n + q.1.2 = (q'.1.1 : ℕ) * n + q'.1.2 :=
    calc (q.1.1 : ℕ) * n + q.1.2
        = (((q.1.1 : ℕ) * n + q.1.2) * (m * d) + ((q.2.1 : ℕ) * d + q.2.2)) / (m * d) :=
          (e1 _ _ (hB q.2)).symm
      _ = (((q'.1.1 : ℕ) * n + q'.1.2) * (m * d) + ((q'.2.1 : ℕ) * d + q'.2.2)) / (m * d) := by
          rw [h]
      _ = (q'.1.1 : ℕ) * n + q'.1.2 := e1 _ _ (hB q'.2)
  have hB' : (q.2.1 : ℕ) * d + q.2.2 = (q'.2.1 : ℕ) * d + q'.2.2 :=
    calc (q.2.1 : ℕ) * d + q.2.2
        = (((q.1.1 : ℕ) * n + q.1.2) * (m * d) + ((q.2.1 : ℕ) * d + q.2.2)) % (m * d) :=
          (e2 _ _ (hB q.2)).symm
      _ = (((q'.1.1 : ℕ) * n + q'.1.2) * (m * d) + ((q'.2.1 : ℕ) * d + q'.2.2)) % (m * d) := by
          rw [h]
      _ = (q'.2.1 : ℕ) * d + q'.2.2 := e2 _ _ (hB q'.2)
  exact Prod.ext (tapeBlock_injective n D hA) (tapeBlock_injective d m hB')

theorem tape_blocks_law (d m D n : ℕ) :
    gaussTape.map (fun g : ℕ → ℝ => fun q : Fin D × Fin n =>
        tapeBlock d m (fun c => g (((q.1 : ℕ) * n + q.2) * (m * d) + c))) =
      Measure.pi (fun _ : Fin D × Fin n => Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1)) := by
  have h1 : gaussTape.map (fun g : ℕ → ℝ => fun q : (Fin D × Fin n) × (Fin m × Fin d) =>
      g (((q.1.1 : ℕ) * n + q.1.2) * (m * d) + ((q.2.1 : ℕ) * d + q.2.2))) =
      Measure.infinitePi (fun _ : (Fin D × Fin n) × (Fin m × Fin d) => gaussianReal 0 1) := by
    unfold gaussTape iidTape
    rw [Measure.map_infinitePi_infinitePi_of_inj (blocks_injective d m D n)]
  have h2 := Measure.infinitePi_map_curry
    (fun (_ : Fin D × Fin n) (_ : Fin m × Fin d) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h1 h2
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem joint_law {s d : ℕ} (w : Fin s → ℝ) [IsProbabilityMeasure (viewPairLaw (d := d) w)]
    (Ω₀ : Type*) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀) [IsProbabilityMeasure lam₀]
    (m D n : ℕ) :
    ((iidTape (viewPairLaw (d := d) w)).prod ((iidTape lam₀).prod gaussTape)).map
      (fun ω => ((fun q : Fin D × Fin n => ω.1 ((q.1 : ℕ) * n + q.2)),
        (fun q : Fin D × Fin n => tapeBlock d m (fun c => ω.2.2 (((q.1 : ℕ) * n + q.2) * (m * d) + c))))) =
      (Measure.pi (fun _ : Fin D × Fin n => viewPairLaw (d := d) w)).prod
        (Measure.pi (fun _ : Fin D × Fin n => Measure.pi (fun _ : Fin m × Fin d => gaussianReal 0 1))) := by
  set fA : (ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) → (Fin D × Fin n → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) :=
    fun ω₀ q => ω₀ ((q.1 : ℕ) * n + q.2) with hfA
  set fB : (ℕ → ℝ) → (Fin D × Fin n → Fin m × Fin d → ℝ) :=
    fun g q => tapeBlock d m (fun c => g (((q.1 : ℕ) * n + q.2) * (m * d) + c)) with hfB
  have hfAm : Measurable fA := by rw [hfA]; fun_prop
  have hfBm : Measurable fB := by rw [hfB]; unfold tapeBlock; fun_prop
  have hsnd : ((iidTape lam₀).prod gaussTape).map (fB ∘ Prod.snd) = gaussTape.map fB := by
    rw [← Measure.map_map hfBm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have e : (fun ω : (ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) × (ℕ → Ω₀) × (ℕ → ℝ) =>
      (fA ω.1, fB ω.2.2)) = Prod.map fA (fB ∘ Prod.snd) := rfl
  rw [e, ← Measure.map_prod_map _ _ hfAm (hfBm.comp measurable_snd), hsnd]
  unfold fA fB
  rw [iid_reindex_law, tape_blocks_law]

/-- The law of the samples of all stages. -/
theorem samples_law {s d : ℕ} (w : Fin s → ℝ) [IsProbabilityMeasure (viewPairLaw (d := d) w)]
    (Ω₀ : Type*) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀) [IsProbabilityMeasure lam₀] (D n : ℕ) :
    ((iidTape (viewPairLaw (d := d) w)).prod ((iidTape lam₀).prod gaussTape)).map
      (fun ω => fun (H : Fin D) (t : Fin n) => sampleOf D ω ((H : ℕ) * n + t)) =
      Measure.pi (fun _ : Fin D => Measure.pi (fun _ : Fin n => nuS d w (3 * D))) := by
  set I := Fin D × Fin n
  set A := Fin s × (Fin d → ℝ) × (Fin d → ℝ)
  set B := Fin (3 * D) × Fin d → ℝ
  set ρ := Measure.pi (fun _ : Fin (3 * D) × Fin d => gaussianReal 0 1)
  haveI : IsProbabilityMeasure (nuS d w (3 * D)) := by unfold nuS; infer_instance
  have hz := (measurePreserving_arrowProdEquivProdArrow A B I (fun _ => viewPairLaw (d := d) w)
    (fun _ => ρ)).symm
  have hC := Measure.infinitePi_map_curry (fun (_ : Fin D) (_ : Fin n) => nuS d w (3 * D))
  simp only [Measure.infinitePi_eq_pi] at hC
  have hj := joint_law (d := d) w Ω₀ lam₀ (3 * D) D n
  set J := (fun ω : (ℕ → A) × (ℕ → Ω₀) × (ℕ → ℝ) =>
    ((fun q : Fin D × Fin n => ω.1 ((q.1 : ℕ) * n + q.2)),
      (fun q : Fin D × Fin n => tapeBlock d (3 * D)
        (fun c => ω.2.2 (((q.1 : ℕ) * n + q.2) * (3 * D * d) + c))))) with hJ
  have hJm : Measurable J := by
    rw [hJ]
    refine Measurable.prodMk (by fun_prop) ?_
    unfold tapeBlock; fun_prop
  have e : (fun ω : (ℕ → A) × (ℕ → Ω₀) × (ℕ → ℝ) =>
      fun (H : Fin D) (t : Fin n) => sampleOf D ω ((H : ℕ) * n + t)) =
      (MeasurableEquiv.curry (Fin D) (Fin n) (Zs s d (3 * D))) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow A B I).symm ∘ J := rfl
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _)
      ((MeasurableEquiv.measurable _).comp hJm),
    ← Measure.map_map (MeasurableEquiv.measurable _) hJm, hj, hz.map_eq]
  exact hC

/-! ### Peeling one stage off the product -/

theorem insertNth_below {α : Type*} {D' : ℕ} (H : Fin (D' + 1)) (a a' : α) (ζ' : Fin D' → α)
    (h : Fin (D' + 1)) (hh : h ≠ H) :
    Fin.insertNth (α := fun _ => α) H a ζ' h = Fin.insertNth (α := fun _ => α) H a' ζ' h := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hh
  simp only [Fin.insertNth_apply_succAbove]

/-- If the cells read at stage `H` depend on the earlier stages only, and the bad set of a stage
has probability at most `r` for any fixed cells, the bad event of stage `H` has probability at
most `r`. -/
theorem stage_bad_le {Z : Type*} [MeasurableSpace Z] (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (D' : ℕ) (H : Fin (D' + 1)) (Cf : (Fin (D' + 1) → Z) → (ℕ → ℝ))
    (hC : ∀ ζ ζ' : Fin (D' + 1) → Z, (∀ h : Fin (D' + 1), h ≠ H → ζ h = ζ' h) → Cf ζ = Cf ζ')
    (A : (ℕ → ℝ) → Set Z) {r : ENNReal} (hA : ∀ c, μZ (A c) ≤ r)
    (hB : MeasurableSet {ζ : Fin (D' + 1) → Z | ζ H ∈ A (Cf ζ)}) :
    (Measure.pi (fun _ : Fin (D' + 1) => μZ)) {ζ | ζ H ∈ A (Cf ζ)} ≤ r := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (D' + 1) => Z) H with he
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (D' + 1) => μZ) H
  set B := {ζ : Fin (D' + 1) → Z | ζ H ∈ A (Cf ζ)} with hBdef
  have hB' : e ⁻¹' (e.symm ⁻¹' B) = B := by
    ext ζ; simp
  rw [← hB', hmp.measure_preimage_equiv]
  have hS : MeasurableSet (e.symm ⁻¹' B) := e.symm.measurable hB
  rw [Measure.prod_apply_symm hS]
  have hsec : ∀ y : Fin D' → Z, μZ ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' B)) ≤ r := by
    intro y
    by_cases hne : ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' B)).Nonempty
    · obtain ⟨a₀, _⟩ := hne
      refine le_trans (measure_mono ?_) (hA (Cf (Fin.insertNth (α := fun _ => Z) H a₀ y)))
      intro a ha
      simp only [Set.mem_preimage, he, MeasurableEquiv.piFinSuccAbove_symm_apply, hBdef,
        Set.mem_setOf_eq, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same] at ha
      rw [hC _ _ (fun h hh => insertNth_below H a a₀ y h hh)] at ha
      exact ha
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le
  calc ∫⁻ y, μZ ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' B)) ∂(Measure.pi fun j => μZ)
      ≤ ∫⁻ _y, r ∂(Measure.pi fun j : Fin D' => μZ) := lintegral_mono hsec
    _ = r := by rw [lintegral_const, measure_univ, mul_one]

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Good` -/

section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # The bound of one stage on a good outcome -/

theorem gAL_01 (cR X : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) :
    ∀ l, gAL cR X d k N s2 T l = 0 ∨ gAL cR X d k N s2 T l = 1
  | 0 => Or.inr rfl
  | l + 1 => by
    simp only [gAL]
    split_ifs
    · exact gAL_01 cR X d k N s2 T l
    · exact Or.inl rfl

theorem gAL_succ_le (cR X : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) (l : ℕ) :
    gAL cR X d k N s2 T (l + 1) ≤ gAL cR X d k N s2 T l := by
  simp only [gAL]
  split_ifs
  · exact le_rfl
  · exact (gAL_mem cR X d k N s2 T l).1

theorem gAL_antitone (cR X : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) {l l' : ℕ} (h : l ≤ l') :
    gAL cR X d k N s2 T l' ≤ gAL cR X d k N s2 T l := by
  induction l', h using Nat.le_induction with
  | base => exact le_rfl
  | succ l' _ ih => exact (gAL_succ_le cR X d k N s2 T l').trans ih

theorem gLEV_le_of_zero (cR X : ℕ → ℝ) (d k N : ℕ) (s2 T : ℝ) (H : ℕ)
    (h0 : gAL cR X d k N s2 T (H + 1) = 0) : ∀ l, gLEV cR X d k N s2 T l ≤ H := by
  intro l
  induction l with
  | zero => simp [gLEV]
  | succ l ih =>
    by_cases hl : l + 1 ≤ H
    · have h1 := (gLEV_le cR X d k N s2 T (l + 1)).2
      have h2 : ((l + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hl
      linarith
    · have h1 : gAL cR X d k N s2 T (l + 1) = 0 := by
        have := gAL_antitone cR X d k N s2 T (show H + 1 ≤ l + 1 by omega)
        rw [h0] at this
        linarith [(gAL_mem cR X d k N s2 T (l + 1)).1]
      simp only [gLEV]
      rw [h1, add_zero]
      exact ih

theorem views_map_law (d D : ℕ) (hD : 1 ≤ D) (x : Fin d → ℝ) {v : ℝ} (hv : 0 < v) (Ω₀ : Type)
    [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀) [IsProbabilityMeasure lam₀] :
    ((gaussVec d).prod (lam₀.prod gaussTape)).map (fun q => viewsOf d (3 * D) x v (q.1, q.2.2)) =
      piV d (3 * D) x (3 * (D : ℝ) * v) := by
  have hπ : Measurable (fun q : (Fin d → ℝ) × Ω₀ × (ℕ → ℝ) => (q.1, q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h1 : (fun q : (Fin d → ℝ) × Ω₀ × (ℕ → ℝ) => viewsOf d (3 * D) x v (q.1, q.2.2)) =
      viewsOf d (3 * D) x v ∘ (fun q : (Fin d → ℝ) × Ω₀ × (ℕ → ℝ) => (q.1, q.2.2)) := rfl
  rw [h1, ← Measure.map_map (measurable_viewsOf d (3 * D) x v) hπ, map_proj_law,
    viewsOf_law d (3 * D) (by omega) x v hv]
  have e : ((3 * D : ℕ) : ℝ) * v = 3 * (D : ℝ) * v := by push_cast; ring
  rw [e]

/-- The acceptance of the stored history is at most the pass probability of the gates of the
first `H + 1` stages. -/
theorem acc_le_G (p : SPrm) (E : Env) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k) (hD1 : 1 ≤ p.D) {v : ℝ}
    (hv : 0 < v) (hs2 : p.s2 = 3 * (p.D : ℝ) * v) (Ω₀ : Type) [MeasurableSpace Ω₀]
    (lam₀ : Measure Ω₀) [IsProbabilityMeasure lam₀] (H₀ : (Fin p.d → ℝ) → Ω₀ → Prop) (H : ℕ)
    (hH : H < p.D) (x : Fin p.d → ℝ) :
    historyAcceptance evProg (descOut p E (Real.sqrt (3 * (p.D : ℝ) * v))) v lam₀ H₀ p.D x ≤
      ∫ V, gAL (descM p E (Real.sqrt (3 * (p.D : ℝ) * v)) (iCells p) H) (Xc p.d (3 * p.D) V)
        p.d p.k (p.k * p.d) p.s2 p.T (H + 1) ∂(piV p.d (3 * p.D) x p.s2) := by
  set sg := Real.sqrt (3 * (p.D : ℝ) * v) with hsg
  set dsc := descOut p E sg with hdsc
  set M := descM p E sg (iCells p) H with hM
  have hd0 : 0 < p.d := hd1
  obtain ⟨hF, hFm, hkk, hDD, hss, hTT, hrows⟩ := descOut_facts p E sg hd1 hk1
  set μ0 := (gaussVec p.d).prod (lam₀.prod gaussTape) with hμ0
  set Φ : (Fin p.d → ℝ) × Ω₀ × (ℕ → ℝ) → Fin (3 * p.D) → Fin p.d → ℝ :=
    fun q => viewsOf p.d (3 * p.D) x v (q.1, q.2.2) with hΦ
  have hΦm : Measurable Φ := (measurable_viewsOf p.d (3 * p.D) x v).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  set S : Set (Fin (3 * p.D) → Fin p.d → ℝ) :=
    {V | gAL M (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) p.s2 p.T (H + 1) = 1} with hS
  have hSm : MeasurableSet S :=
    measurableSet_eq_fun ((measurable_gAL M p.d p.k (p.k * p.d) p.s2 p.T (H + 1)).comp
      (measurable_Xc p.d (3 * p.D))) measurable_const
  have hcM : ∀ z < H * (1 + p.k * (p.k * p.d)), dsc.getD z 0 = M z := by
    intro z hz
    have hzF : z < iF p.d p.k p.D := lt_of_lt_of_le hz (Nat.mul_le_mul_right _ hH.le)
    rw [hdsc, descOut_getD, if_pos (by omega), descM_low p E sg (iCells p) H p.D hH.le z hz]
  have hsub : {q : (Fin p.d → ℝ) × Ω₀ × (ℕ → ℝ) | H₀ (x + Real.sqrt v • q.1) q.2.1 ∧
      (p.D = 0 ∨ (p.D : ℤ) ≤ historyLevel evProg dsc (x + Real.sqrt v • q.1) q.2.2)} ⊆
      Φ ⁻¹' S := by
    intro q hq
    obtain ⟨_, hq2⟩ := hq
    have hlev := (evProg_run dsc p.d (x + Real.sqrt v • q.1) q.2.2 (iF p.d p.k p.D) p.k p.D p.s2 p.T
      hF hFm hkk hDD hss hTT hD1 hrows).1
    have hDl : (p.D : ℤ) ≤ historyLevel evProg dsc (x + Real.sqrt v • q.1) q.2.2 := by
      rcases hq2 with h | h
      · omega
      · exact h
    rw [hlev] at hDl
    set X := vX (fun i => if h : i < p.d then (x + Real.sqrt v • q.1) ⟨i, h⟩ else 0) q.2.2
      (Real.sqrt p.s2) (3 * p.D) p.d with hX
    have hpass : gAL (fun z => dsc.getD z 0) X p.d p.k (p.k * p.d) p.s2 p.T (H + 1) = 1 := by
      rcases gAL_01 (fun z => dsc.getD z 0) X p.d p.k (p.k * p.d) p.s2 p.T (H + 1) with h0 | h1
      · exfalso
        have hle := gLEV_le_of_zero _ X p.d p.k (p.k * p.d) p.s2 p.T H h0 p.D
        have h2 : ⌈gLEV (fun z => dsc.getD z 0) X p.d p.k (p.k * p.d) p.s2 p.T p.D⌉₊ ≤ H :=
          Nat.ceil_le.2 hle
        have h3 : ((⌈gLEV (fun z => dsc.getD z 0) X p.d p.k (p.k * p.d) p.s2 p.T p.D⌉₊ : ℕ) : ℤ) ≤
            H := by exact_mod_cast h2
        omega
      · exact h1
    have hpass' : gAL M X p.d p.k (p.k * p.d) p.s2 p.T (H + 1) = 1 := by
      rw [← gAL_congr (cellR := fun z => dsc.getD z 0) rfl (fun l hl => hrows l (by omega)) hcM
        (fun j _ => rfl) (H + 1) le_rfl]
      exact hpass
    show gAL M (Xc p.d (3 * p.D) (Φ q)) p.d p.k (p.k * p.d) p.s2 p.T (H + 1) = 1
    have hXe : ∀ j < (H + 1) * p.d, X j = Xc p.d (3 * p.D) (Φ q) j := by
      intro j hj
      rw [hX, hs2]
      exact vX_eq_Xc p.d p.D hd0 x v q.1 q.2.2 j
        (lt_of_lt_of_le hj (Nat.mul_le_mul_right _ (by omega)))
    rw [← gAL_congrX (H + 1) hXe]
    exact hpass'
  have h1 : historyAcceptance evProg dsc v lam₀ H₀ p.D x ≤ μ0.real (Φ ⁻¹' S) :=
    measureReal_mono hsub
  have h2 : μ0.real (Φ ⁻¹' S) = (piV p.d (3 * p.D) x p.s2).real S := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hΦm hSm, hμ0, hΦ,
      views_map_law p.d p.D hD1 x hv Ω₀ lam₀, hs2]
  have h3 : (piV p.d (3 * p.D) x p.s2).real S = ∫ V, gAL M (Xc p.d (3 * p.D) V) p.d p.k
      (p.k * p.d) p.s2 p.T (H + 1) ∂(piV p.d (3 * p.D) x p.s2) := by
    rw [← integral_indicator_one hSm]
    congr 1
    funext V
    rcases gAL_01 M (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) p.s2 p.T (H + 1) with h0 | h1
    · rw [Set.indicator_of_notMem (by simp [hS, h0]), h0]
    · rw [Set.indicator_of_mem (by simp [hS, h1]), h1]; rfl
  linarith

/-- On an outcome where the empirical matrix of stage `H + 1` is within `ε/2` of its mean, the
weighted residuals of the stage are at most `4 N² ε`. -/
theorem good_stage (p : SPrm) (E : Env) {s : ℕ} (w : Fin s → ℝ) (u : Fin s → Fin p.d → ℝ)
    (hw : IsMixingMeasure p.k s w) (hd1 : 1 ≤ p.d) (hk1 : 1 ≤ p.k) (hD1 : 1 ≤ p.D) {v : ℝ}
    (hv : 0 < v) (hs2 : p.s2 = 3 * (p.D : ℝ) * v) {ε : ℝ} (hε : 0 < ε) (hL : 0 < p.L)
    (hT : 0 < p.T) (hθ : p.θ = 3 * ((p.k * p.d : ℕ) : ℝ) * ε)
    (htJ : ((p.k * p.d : ℕ) : ℝ) * ((p.k * p.d : ℕ) : ℝ) *
      Real.log (((p.k * p.d : ℕ) : ℝ) * p.L / ε) ≤ p.tJ)
    (hbias : ∀ H < p.D, 4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L ≤ ε / 2)
    (Ω₀ : Type) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀) [IsProbabilityMeasure lam₀]
    (H₀ : (Fin p.d → ℝ) → Ω₀ → Prop) (H : ℕ) (hH : H < p.D) (Ys : ℕ → ℕ → ℝ)
    (hYs : ∀ t < p.n, ∀ j < 3 * p.D * p.d,
      XsAt p E (Real.sqrt (3 * (p.D : ℝ) * v)) H t j = Ys t j)
    (hgood : ∀ a < p.k * p.d, ∀ b < p.k * p.d,
      |(∑ t ∈ range p.n, Yab p (descM p E (Real.sqrt (3 * (p.D : ℝ) * v)) (iCells p) H) H
          (Ys t) a b) / p.n -
        ∑ i, w i * ∫ V, Yab p (descM p E (Real.sqrt (3 * (p.D : ℝ) * v)) (iCells p) H) H
          (Xc p.d (3 * p.D) V) a b ∂(piV p.d (3 * p.D) (u i) p.s2)| ≤ ε / 2) :
    ∑ i, w i * historyAcceptance evProg (descOut p E (Real.sqrt (3 * (p.D : ℝ) * v))) v lam₀ H₀
        p.D (u i) *
      compressionResidual (descOut p E (Real.sqrt (3 * (p.D : ℝ) * v))) p.d p.k (u i) (H + 1) ≤
      4 * ((p.k * p.d : ℕ) : ℝ) * ((p.k * p.d : ℕ) : ℝ) * ε := by
  set sg := Real.sqrt (3 * (p.D : ℝ) * v) with hsg
  set M := descM p E sg (iCells p) H with hM
  have hd0 : 0 < p.d := hd1
  have hN0 : 0 < p.k * p.d := Nat.mul_pos (by omega) hd0
  have hs2pos : 0 < p.s2 := by
    rw [hs2]
    have : (0 : ℝ) < p.D := by exact_mod_cast hD1
    positivity
  obtain ⟨hsk, hw0, hw1⟩ := hw
  set G : Fin s → ℝ := fun i => ∫ V, gAL M (Xc p.d (3 * p.D) V) p.d p.k (p.k * p.d) p.s2 p.T
    (H + 1) ∂(piV p.d (3 * p.D) (u i) p.s2) with hG
  have hG0 : ∀ i, 0 ≤ G i := fun i => integral_nonneg fun V => (gAL_mem _ _ _ _ _ _ _ _).1
  have hNh : stNh p M H ≤ p.k * p.d := by
    unfold stNh
    exact Nat.mul_le_mul_right _ (descM_rows p E sg (iCells p) hN0 hk1 (iCells_init p) H hH.le H
      (by omega) (by omega))
  -- closeness of the empirical matrix
  have hclose : ∀ a < stNh p M H, ∀ b < stNh p M H,
      |sHatM p M (XsAt p E sg H) H a b -
        ∑ i, (w i * G i) * zM p M (Xu p.d (u i)) H 1 a * zM p M (Xu p.d (u i)) H 1 b| ≤ ε := by
    intro a ha b hb
    have hS : sHatM p M (XsAt p E sg H) H = sHatM p M Ys H :=
      sHatM_congrX p M hd0 H hH _ _ hYs
    rw [hS, sHatM_eq]
    have hg := hgood a (lt_of_lt_of_le ha hNh) b (lt_of_lt_of_le hb hNh)
    have hbi : ∀ i, |∫ V, Yab p M H (Xc p.d (3 * p.D) V) a b ∂(piV p.d (3 * p.D) (u i) p.s2) -
        G i * zM p M (Xu p.d (u i)) H 1 a * zM p M (Xu p.d (u i)) H 1 b| ≤
        4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L :=
      fun i => atom_bias p M hd0 hs2pos hT hL H hH (u i) a b ha hb
    have hmix : |∑ i, w i * ∫ V, Yab p M H (Xc p.d (3 * p.D) V) a b ∂(piV p.d (3 * p.D) (u i) p.s2) -
        ∑ i, (w i * G i) * zM p M (Xu p.d (u i)) H 1 a * zM p M (Xu p.d (u i)) H 1 b| ≤ ε / 2 := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |w i * ∫ V, Yab p M H (Xc p.d (3 * p.D) V) a b ∂(piV p.d (3 * p.D) (u i) p.s2) -
            (w i * G i) * zM p M (Xu p.d (u i)) H 1 a * zM p M (Xu p.d (u i)) H 1 b|
          = ∑ i, w i * |∫ V, Yab p M H (Xc p.d (3 * p.D) V) a b ∂(piV p.d (3 * p.D) (u i) p.s2) -
            G i * zM p M (Xu p.d (u i)) H 1 a * zM p M (Xu p.d (u i)) H 1 b| := by
            refine sum_congr rfl fun i _ => ?_
            rw [← abs_of_pos (hw0 i), ← abs_mul, abs_of_pos (hw0 i)]
            congr 1; ring
        _ ≤ ∑ i, w i * (4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L) :=
            sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbi i) (hw0 i).le
        _ = 4 * p.T ^ 2 * Real.exp 3 ^ (H + 1) / p.L := by rw [← sum_mul, hw1, one_mul]
        _ ≤ ε / 2 := hbias H hH
    have := abs_sub_le ((∑ t ∈ range p.n, Yab p M H (Ys t) a b) / p.n)
      (∑ i, w i * ∫ V, Yab p M H (Xc p.d (3 * p.D) V) a b ∂(piV p.d (3 * p.D) (u i) p.s2))
      (∑ i, (w i * G i) * zM p M (Xu p.d (u i)) H 1 a * zM p M (Xu p.d (u i)) H 1 b)
    linarith
  have hst := stage_bound p E sg hd1 hk1 H hH hε hL hθ htJ hsk (fun i => w i * G i)
    (fun i => mul_nonneg (hw0 i).le (hG0 i)) u hclose
  -- the acceptances are at most the pass probabilities
  have hres0 : ∀ i, 0 ≤ compressionResidual (descOut p E sg) p.d p.k (u i) (H + 1) :=
    fun i => residual_nonneg _ _ _ _ (by omega)
      (descOut_coisometry p E sg hd1 hk1 (H + 1) (by omega) hH) (u i)
  have hacc : ∀ i, historyAcceptance evProg (descOut p E sg) v lam₀ H₀ p.D (u i) ≤ G i :=
    fun i => acc_le_G p E hd1 hk1 hD1 hv hs2 Ω₀ lam₀ H₀ H hH (u i)
  calc ∑ i, w i * historyAcceptance evProg (descOut p E sg) v lam₀ H₀ p.D (u i) *
        compressionResidual (descOut p E sg) p.d p.k (u i) (H + 1)
      ≤ ∑ i, (w i * G i) * compressionResidual (descOut p E sg) p.d p.k (u i) (H + 1) := by
        refine sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hacc i) (hw0 i).le) (hres0 i)
    _ ≤ _ := hst

end P41
end GaussMixGated.ExactReal
end
end

/-! ## Part `P41_Fin` -/

section

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace GaussMixGated.ExactReal
namespace P41

/-! # The constants of the construction and the assembly of (21) -/

section Consts

variable (c d k D : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D) (v τ ξ δ' : ℝ) (hv : 0 < v)
  (hτ : 0 < τ) (hξ : 0 < ξ) (hδ0 : 0 < δ') (hδ1 : δ' < 1)

include hd hk in
theorem N_pos : (0 : ℝ) < ((k * d : ℕ) : ℝ) := by
  have : 0 < k * d := Nat.mul_pos (by omega) (by omega)
  exact_mod_cast this

include hd hk hξ in
theorem eps_pos : 0 < ieps d k ξ := by
  have hN := N_pos d k hd hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold ieps; positivity

include hd hk hD hτ in
theorem T_pos : 0 < iT (gamC c) d k D τ := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hN := N_pos d k hd hk
  unfold iT
  exact div_pos (mul_pos (mul_pos hD0 hN) (Real.exp_pos _)) hτ

include hd hk hD hτ in
theorem S2_pos : 0 < iS2 (gamC c) cEC d k D τ := by
  have hT := T_pos c d k D hd hk hD τ hτ
  unfold iS2; positivity

include hd hk hD hτ hξ in
theorem L_pos : 0 < iL (gamC c) cEC d k D τ ξ := by
  have h1 := S2_pos c d k D hd hk hD τ hτ
  have h2 := eps_pos d k hd hk ξ hξ
  unfold iL; positivity

theorem exp3_le : Real.exp 3 ≤ ((cEC : ℚ) : ℝ) := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have h4 : ((cEC : ℚ) : ℝ) = 162755 := by simp [cEC]
  rw [h2, h4]; nlinarith

include hd hk hD hτ hξ in
theorem bias_le : ∀ H < D, 4 * iT (gamC c) d k D τ ^ 2 * Real.exp 3 ^ (H + 1) /
    iL (gamC c) cEC d k D τ ξ ≤ ieps d k ξ / 2 := by
  intro H hH
  have hT := T_pos c d k D hd hk hD τ hτ
  have hε := eps_pos d k hd hk ξ hξ
  have hS := S2_pos c d k D hd hk hD τ hτ
  have hlog : 3 ≤ Real.log ((cEC : ℚ) : ℝ) :=
    (Real.le_log_iff_exp_le (by simp [cEC])).2 exp3_le
  have he : Real.exp 3 ^ (H + 1) ≤ Real.exp ((D : ℝ) * Real.log ((cEC : ℚ) : ℝ)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : ((H + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast hH
    have h0 : (0 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  unfold iL
  rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold iS2
  have hT2 : 0 < iT (gamC c) d k D τ ^ 2 := by positivity
  have : iT (gamC c) d k D τ * iT (gamC c) d k D τ = iT (gamC c) d k D τ ^ 2 := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 4 * iT (gamC c) d k D τ ^ 2 * ieps d k ξ)]

include hd hk hD hτ hξ hδ0 hδ1 in
theorem n_pos : 0 < iNs (gamC c) cEC d k D τ ξ δ' := by
  have hN := N_pos d k hd hk
  have hε := eps_pos d k hd hk ξ hξ
  have hL := L_pos c d k D hd hk hD τ ξ hτ hξ
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hN1 : (1 : ℝ) ≤ ((k * d : ℕ) : ℝ) := by
    have : 1 ≤ k * d := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hlog : 0 < Real.log (2 * (((k * d : ℕ) : ℝ) * ((k * d : ℕ) : ℝ)) * (D : ℝ) / δ') := by
    apply Real.log_pos
    rw [lt_div_iff₀ hδ0]
    nlinarith
  unfold iNs
  exact Nat.ceil_pos.2 (by positivity)

include hd hk hD hτ hξ hδ0 hδ1 in
theorem hoeff_le : ((k * d : ℕ) : ℝ) * ((k * d : ℕ) : ℝ) *
    (2 * Real.exp (-((iNs (gamC c) cEC d k D τ ξ δ' : ℕ) * (ieps d k ξ / 2) ^ 2) /
      (2 * iL (gamC c) cEC d k D τ ξ ^ 2))) ≤ δ' / D := by
  have hN := N_pos d k hd hk
  have hε := eps_pos d k hd hk ξ hξ
  have hL := L_pos c d k D hd hk hD τ ξ hτ hξ
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set N := ((k * d : ℕ) : ℝ) with hNdef
  set L := iL (gamC c) cEC d k D τ ξ with hLdef
  set ε := ieps d k ξ with hεdef
  set Lg := Real.log (2 * (N * N) * (D : ℝ) / δ') with hLg
  have hn : 8 * (L * L) / (ε * ε) * Lg ≤ (iNs (gamC c) cEC d k D τ ξ δ' : ℝ) := Nat.le_ceil _
  have hx : Lg ≤ (iNs (gamC c) cEC d k D τ ξ δ' : ℝ) * (ε / 2) ^ 2 / (2 * L ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : 8 * (L * L) / (ε * ε) * Lg * (ε * ε) = 8 * (L * L) * Lg := by field_simp
    have h2 : (8 * (L * L) / (ε * ε) * Lg) * (ε * ε) ≤
        (iNs (gamC c) cEC d k D τ ξ δ' : ℝ) * (ε * ε) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    nlinarith
  have hexp : Real.exp (-((iNs (gamC c) cEC d k D τ ξ δ' : ℕ) * (ε / 2) ^ 2) / (2 * L ^ 2)) ≤
      δ' / (2 * (N * N) * D) := by
    have h1 : Real.exp (-Lg) = δ' / (2 * (N * N) * D) := by
      rw [Real.exp_neg, hLg, Real.exp_log (by positivity), inv_div]
    rw [← h1]
    apply Real.exp_le_exp.2
    rw [neg_div]
    linarith
  calc N * N * (2 * Real.exp (-((iNs (gamC c) cEC d k D τ ξ δ' : ℕ) * (ε / 2) ^ 2) / (2 * L ^ 2)))
      ≤ N * N * (2 * (δ' / (2 * (N * N) * D))) := by gcongr
    _ = δ' / D := by field_simp

include hd hk in
theorem eps_id : 4 * ((k * d : ℕ) : ℝ) * ((k * d : ℕ) : ℝ) * ieps d k ξ = 2 * k * ξ := by
  have hN := N_pos d k hd hk
  unfold ieps
  field_simp
  ring

end Consts

/-! ### Dependence of the cells on the earlier stages -/

theorem descZ_congr_lt (p : SPrm) (Xa Xa' : ℕ → ℕ → ℕ → ℝ) :
    ∀ H, (∀ H' < H, Xa H' = Xa' H') → descZ p Xa H = descZ p Xa' H := by
  intro H
  induction H with
  | zero => intro _; rfl
  | succ H ih =>
    intro h
    simp only [descZ]
    rw [ih (fun H' hH' => h H' (by omega)), h H (by omega)]

/-- **(21) with probability at least `1 − δ'`.** -/
theorem residual_whp (c : ℕ) (d k D : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (v τ ξ δ' : ℝ) (hv : 0 < v) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hδ0 : 0 < δ') (hδ1 : δ' < 1) (s : ℕ) (w : Fin s → ℝ) (u : Fin s → Fin d → ℝ)
    (hw : IsMixingMeasure k s w) (Ω₀ : Type) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀)
    [IsProbabilityMeasure lam₀] (H₀ : (Fin d → ℝ) → Ω₀ → Prop) (c₀ : ℕ) :
    ∃ G : Set ((ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) × (ℕ → Ω₀) × (ℕ → ℝ)),
      MeasurableSet G ∧
      (∀ ω ∈ G, ∀ h, 1 ≤ h → h ≤ D →
        ∑ i, w i *
          historyAcceptance evProg (desc (final (PcProg c)
            (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2) (compressionStart d k D v τ ξ δ')))
            v lam₀ H₀ D (u i) *
          compressionResidual (desc (final (PcProg c) (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
            (compressionStart d k D v τ ξ δ'))) d k (u i) h ≤ 2 * k * ξ) ∧
      ENNReal.ofReal (1 - δ') ≤
        ((iidTape (viewPairLaw (d := d) w)).prod ((iidTape lam₀).prod gaussTape)) G := by
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  have hw' := hw
  obtain ⟨hsk, hw0, hw1⟩ := hw
  have hw0' : ∀ i, 0 ≤ w i := fun i => (hw0 i).le
  haveI := atomLaw_isProb w hw0' hw1
  haveI hVP : IsProbabilityMeasure (viewPairLaw (d := d) w) := by
    unfold viewPairLaw; infer_instance
  haveI hνP : IsProbabilityMeasure (nuS d w (3 * (D' + 1))) := nuS_isProb d w hw0' hw1 _
  set D := D' + 1 with hDdef
  set p := pcPrm (gamC c) cEC d k D v τ ξ δ' with hp
  set ε := ieps d k ξ with hε
  set n := p.n with hn
  set sg := Real.sqrt (3 * (D : ℝ) * v) with hsg
  set ν := nuS d w (3 * D) with hνdef
  have hd0 : 0 < d := hd
  have hεpos : 0 < ε := eps_pos d k hd hk ξ hξ
  have hLpos : 0 < p.L := L_pos c d k D hd hk hD τ ξ hτ hξ
  have hTpos : 0 < p.T := T_pos c d k D hd hk hD τ hτ
  have hnpos : 0 < n := n_pos c d k D hd hk hD τ ξ δ' hτ hξ hδ0 hδ1
  set Xz : Zs s d (3 * D) → ℕ → ℝ := fun z => Xc d (3 * D) (vwz u v z) with hXz
  have hXzm : Measurable Xz := (measurable_Xc d (3 * D)).comp (measurable_vwz u v)
  have hXzj : ∀ j, Measurable fun z => Xz z j := fun j => (measurable_pi_apply j).comp hXzm
  -- the samples
  set Ψ : ((ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) × (ℕ → Ω₀) × (ℕ → ℝ)) →
      (Fin D → Fin n → Zs s d (3 * D)) := fun ω H t => sampleOf D ω ((H : ℕ) * n + t) with hΨ
  have hΨm : Measurable Ψ := by
    rw [hΨ]
    unfold sampleOf tapeBlock
    fun_prop
  have hΨlaw := samples_law (d := d) w Ω₀ lam₀ D n
  -- the views of a sample array, and the cells it produces
  set XaOf : (Fin D → Fin n → Zs s d (3 * D)) → ℕ → ℕ → ℕ → ℝ := fun ζ H t j =>
    if h : H < D ∧ t < n then Xz (ζ ⟨H, h.1⟩ ⟨t, h.2⟩) j else 0 with hXaOf
  have hXaOfm : ∀ H t j, Measurable fun ζ => XaOf ζ H t j := by
    intro H t j
    by_cases h : H < D ∧ t < n
    · simp only [hXaOf, dif_pos h]
      exact (hXzj j).comp ((measurable_pi_apply _).comp (measurable_pi_apply _))
    · simp only [hXaOf, dif_neg h]; exact measurable_const
  set Cf : ℕ → (Fin D → Fin n → Zs s d (3 * D)) → ℕ → ℝ := fun H ζ => descZ p (XaOf ζ) H with hCf
  have hCfm : ∀ H z, Measurable fun ζ => Cf H ζ z := fun H z => measurable_descZ p hXaOfm H z
  -- the bad sets
  set A : ℕ → (ℕ → ℝ) → Set (Fin n → Zs s d (3 * D)) := fun H cR =>
    {st | ∃ a < k * d, ∃ b < k * d,
      ε / 2 < |(∑ t, Yab p cR H (Xz (st t)) a b) / n - ∫ z, Yab p cR H (Xz z) a b ∂ν|} with hA
  set B : Fin D → Set (Fin D → Fin n → Zs s d (3 * D)) := fun H =>
    {ζ | ζ H ∈ A H (Cf H ζ)} with hB
  have hBm : ∀ H, MeasurableSet (B H) := by
    intro H
    have hF : ∀ a b, Measurable fun ζ : Fin D → Fin n → Zs s d (3 * D) =>
        (∑ t, Yab p (Cf H ζ) H (Xz (ζ H t)) a b) / n - ∫ z, Yab p (Cf H ζ) H (Xz z) a b ∂ν := by
      intro a b
      refine Measurable.sub ?_ ?_
      · refine (Finset.measurable_sum _ fun t _ => ?_).div_const _
        exact measurable_Yab_om (hCfm H) p
          (fun j => (hXzj j).comp ((measurable_pi_apply t).comp (measurable_pi_apply H))) H a b
      · have hm := measurable_Yab_om (Ω := (Fin D → Fin n → Zs s d (3 * D)) × Zs s d (3 * D))
          (c := fun q => Cf H q.1) (fun z => (hCfm H z).comp measurable_fst) p
          (X := fun q => Xz q.2) (fun j => (hXzj j).comp measurable_snd) H a b
        exact (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
    have e : B H = ⋃ a ∈ range (k * d), ⋃ b ∈ range (k * d),
        {ζ : Fin D → Fin n → Zs s d (3 * D) | ε / 2 < |(∑ t, Yab p (Cf H ζ) H (Xz (ζ H t)) a b) / n -
          ∫ z, Yab p (Cf H ζ) H (Xz z) a b ∂ν|} := by
      ext ζ; simp [hB, hA]
    rw [e]
    exact MeasurableSet.biUnion (Set.to_countable _) fun a _ =>
      MeasurableSet.biUnion (Set.to_countable _) fun b _ =>
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (hF a b))
  have hBμ : ∀ H, (Measure.pi (fun _ : Fin D => Measure.pi (fun _ : Fin n => ν))) (B H) ≤
      ENNReal.ofReal (δ' / D) := by
    intro H
    refine stage_bad_le (Measure.pi (fun _ : Fin n => ν)) D' H (Cf H) ?_ (A H) (fun cR => ?_) (hBm H)
    · intro ζ ζ' hζ
      refine descZ_congr_lt p _ _ H fun H' hH' => ?_
      funext t j
      simp only [hXaOf]
      by_cases h : H' < D ∧ t < n
      · rw [dif_pos h, dif_pos h, hζ ⟨H', h.1⟩ (fun he => by
          have := congrArg Fin.val he; simp at this; omega)]
      · rw [dif_neg h, dif_neg h]
    · have h1 := stage_conc ν p hnpos hLpos Xz hXzm cR H (k * d) (η := ε / 2) (by positivity)
      have h2 := hoeff_le c d k D hd hk hD τ ξ δ' hτ hξ hδ0 hδ1
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (h1.trans h2)
  -- the good set
  refine ⟨Ψ ⁻¹' (⋃ H, B H)ᶜ, hΨm (MeasurableSet.iUnion hBm).compl, ?_, ?_⟩
  · intro ω hω h h1 h2
    obtain ⟨H, rfl⟩ : ∃ H, h = H + 1 := ⟨h - 1, by omega⟩
    have hH : H < D := by omega
    set E := compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2 with hE
    rw [PcProg_desc c d k D hd hk hD v τ ξ δ' hτ hξ hδ0 hδ1 E rfl rfl rfl]
    set M := descM p E sg (iCells p) H with hM
    have hgoodB : Ψ ω ∉ B ⟨H, hH⟩ := by
      intro hb
      exact hω (Set.mem_iUnion.2 ⟨⟨H, hH⟩, hb⟩)
    -- the cells of the sample array are those of the run
    have hYs : ∀ H' t j, j < 3 * D * d →
        XsAt p E sg H' t j = Xz (sampleOf D ω (H' * n + t)) j := fun H' t j hj =>
      XsAt_eq_sample p rfl hd0 v u H₀ c₀ ω H' t j hj
    have hCM : Cf H (Ψ ω) = M := by
      rw [hM, descM_eq_descZ]
      refine descZ_congrX p hd0 _ _ (fun H' hH' t ht j hj => ?_) H hH.le
      simp only [hXaOf]
      rw [dif_pos (show H' < D ∧ t < n from ⟨hH', ht⟩)]
      exact (hYs H' t j hj).symm
    have hgood : ∀ a < k * d, ∀ b < k * d,
        |(∑ t ∈ range n, Yab p M H (Xz (sampleOf D ω (H * n + t))) a b) / n -
          ∑ i, w i * ∫ V, Yab p M H (Xc d (3 * D) V) a b ∂(piV d (3 * D) (u i) p.s2)| ≤ ε / 2 := by
      intro a ha b hb
      have hnot : ¬ (ε / 2 < |(∑ t, Yab p M H (Xz (Ψ ω ⟨H, hH⟩ t)) a b) / n -
          ∫ z, Yab p M H (Xz z) a b ∂ν|) := by
        intro hlt
        apply hgoodB
        show Ψ ω ⟨H, hH⟩ ∈ A H (Cf H (Ψ ω))
        rw [hCM]
        exact ⟨a, ha, b, hb, hlt⟩
      have hsum : ∑ t, Yab p M H (Xz (Ψ ω ⟨H, hH⟩ t)) a b =
          ∑ t ∈ range n, Yab p M H (Xz (sampleOf D ω (H * n + t))) a b :=
        Fin.sum_univ_eq_sum_range (fun t => Yab p M H (Xz (sampleOf D ω (H * n + t))) a b) n
      have hmix : ∫ z, Yab p M H (Xz z) a b ∂ν =
          ∑ i, w i * ∫ V, Yab p M H (Xc d (3 * D) V) a b ∂(piV d (3 * D) (u i) p.s2) := by
        have := mix_integral (m := 3 * D) (by omega) w hw0' hw1 u hv
          (F := fun V => Yab p M H (Xc d (3 * D) V) a b)
          ((measurable_Yab p M H a b).comp (measurable_Xc d (3 * D)))
          (fun V => Yab_abs p M H _ a b hLpos.le)
        have e : ((3 * D : ℕ) : ℝ) * v = p.s2 := by
          simp only [hp, pcPrm]; push_cast; ring
        rw [e] at this
        exact this
      rw [hsum, hmix] at hnot
      exact not_lt.1 hnot
    have hst := good_stage p E w u hw' hd hk hD hv rfl hεpos hLpos hTpos rfl
      (Nat.le_ceil _) (bias_le c d k D hd hk hD τ ξ hτ hξ) Ω₀ lam₀ H₀ H hH
      (fun t => Xz (sampleOf D ω (H * n + t))) (fun t _ j hj => hYs H t j hj) hgood
    have hid := eps_id d k hd hk ξ
    exact hst.trans (le_of_eq hid)
  · rw [← Measure.map_apply hΨm (MeasurableSet.iUnion hBm).compl, hΨlaw,
      prob_compl_eq_one_sub (MeasurableSet.iUnion hBm)]
    have hU : (Measure.pi (fun _ : Fin D => Measure.pi (fun _ : Fin n => ν))) (⋃ H, B H) ≤
        ENNReal.ofReal δ' := by
      refine (measure_iUnion_fintype_le _ _).trans ?_
      refine (Finset.sum_le_sum fun H _ => hBμ H).trans (le_of_eq ?_)
      rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      have : (D : ℝ) ≠ 0 := by positivity
      field_simp
    rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hU 1

end P41

open P41 in
theorem proposition_4_1_proof (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ Pc Ev : Program, Admissible Pc ∧ Admissible Ev ∧ OracleFree Ev ∧ ∃ C : ℕ,
    ∀ (d k D : ℕ), 1 ≤ d → 1 ≤ k → 1 ≤ D →
    ∀ (v τ ξ δ' : ℝ), 0 < v → v * D ≤ C₀ → 0 < τ → τ < 1 → 0 < ξ → 0 < δ' → δ' < 1 →
    ∀ (s : ℕ) (w : Fin s → ℝ) (u : Fin s → Fin d → ℝ), IsMixingMeasure k s w →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀), IsProbabilityMeasure lam₀ →
    ∀ (H₀ : (Fin d → ℝ) → Ω₀ → Prop), MeasurableSet {p : (Fin d → ℝ) × Ω₀ | H₀ p.1 p.2} →
    ∀ c₀ : ℕ,
      (∀ (ω₀ : ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) (ω₁ : ℕ → Ω₀) (g : ℕ → ℝ),
        HaltsWithin Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g) (compressionStart d k D v τ ξ δ')
          (C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C) ∧
        0 ≤ (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
          (compressionStart d k D v τ ξ δ')).ptrs 0 ∧
        (descLen (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ')) : ℝ) ≤
          C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C ∧
        (∀ h, 1 ≤ h → h ≤ D →
          IsCoisometryStage (desc (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ'))) d k h) ∧
        (∀ h, 1 ≤ h → h ≤ D → ∀ x : Fin d → ℝ,
          0 ≤ compressionResidual (desc (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ'))) d k x h) ∧
        (∀ (A : Fin d → ℝ) (g' : ℕ → ℝ),
          HaltsWithin Ev (samplerEnv g')
            (historyStart (desc (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
              (compressionStart d k D v τ ξ δ'))) A)
            (C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C))) ∧
      ∃ E : Set ((ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) × (ℕ → Ω₀) × (ℕ → ℝ)),
        MeasurableSet E ∧
        (∀ ω ∈ E,
          (∀ i, sqNorm (u i) ≤ 1 →
            historyAcceptance Ev (desc (final Pc (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
                (compressionStart d k D v τ ξ δ'))) v lam₀ H₀ 0 (u i) - τ ≤
              historyAcceptance Ev (desc (final Pc (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
                (compressionStart d k D v τ ξ δ'))) v lam₀ H₀ D (u i)) ∧
          (∀ h, 1 ≤ h → h ≤ D →
            ∑ i, w i *
              historyAcceptance Ev (desc (final Pc (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
                (compressionStart d k D v τ ξ δ'))) v lam₀ H₀ D (u i) *
              compressionResidual (desc (final Pc (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
                (compressionStart d k D v τ ξ δ'))) d k (u i) h ≤ 2 * k * ξ)) ∧
        ENNReal.ofReal (1 - δ') ≤
          ((iidTape (viewPairLaw (d := d) w)).prod ((iidTape lam₀).prod gaussTape)) E := by
  obtain ⟨C, hC⟩ := det_part ⌈C₀⌉₊
  refine ⟨PcProg ⌈C₀⌉₊, evProg, PcProg_admissible _, evProg_admissible, evProg_oracleFree, C, ?_⟩
  intro d k D hd hk hD v τ ξ δ' hv hvD hτ hτ1 hξ hδ0 hδ1 s w u hw Ω₀ _ lam₀ hlam H₀ hH₀ c₀
  have hvc : v * D ≤ ((⌈C₀⌉₊ : ℕ) : ℝ) := hvD.trans (Nat.le_ceil _)
  refine ⟨fun ω₀ ω₁ g => hC d k D hd hk hD v τ ξ δ' hτ hξ hδ0 hδ1 s u Ω₀ H₀ c₀ ω₀ ω₁ g, ?_⟩
  obtain ⟨G, hGm, hG, hGμ⟩ := residual_whp ⌈C₀⌉₊ d k D hd hk hD v τ ξ δ' hv hτ hξ hδ0
    hδ1 s w u hw Ω₀ lam₀ H₀ c₀
  refine ⟨G, hGm, fun ω hω => ⟨?_, hG ω hω⟩, hGμ⟩
  intro i hi
  exact retention_all ⌈C₀⌉₊ d k D hd hk hD v τ ξ δ' hv hvc hτ hτ1 hξ hδ0 hδ1 Ω₀ lam₀ H₀
    (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2) rfl rfl rfl (u i) hi

end GaussMixGated.ExactReal
end
end

open MeasureTheory GaussMixGated.ExactReal

theorem solution (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ Pc Ev : Program, Admissible Pc ∧ Admissible Ev ∧ OracleFree Ev ∧ ∃ C : ℕ,
    ∀ (d k D : ℕ), 1 ≤ d → 1 ≤ k → 1 ≤ D →
    ∀ (v τ ξ δ' : ℝ), 0 < v → v * D ≤ C₀ → 0 < τ → τ < 1 → 0 < ξ → 0 < δ' → δ' < 1 →
    ∀ (s : ℕ) (w : Fin s → ℝ) (u : Fin s → Fin d → ℝ), IsMixingMeasure k s w →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀), IsProbabilityMeasure lam₀ →
    ∀ (H₀ : (Fin d → ℝ) → Ω₀ → Prop), MeasurableSet {p : (Fin d → ℝ) × Ω₀ | H₀ p.1 p.2} →
    ∀ c₀ : ℕ,
      (∀ (ω₀ : ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) (ω₁ : ℕ → Ω₀) (g : ℕ → ℝ),
        HaltsWithin Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g) (compressionStart d k D v τ ξ δ')
          (C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C) ∧
        0 ≤ (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
          (compressionStart d k D v τ ξ δ')).ptrs 0 ∧
        (descLen (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ')) : ℝ) ≤
          C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C ∧
        (∀ h, 1 ≤ h → h ≤ D →
          IsCoisometryStage (desc (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ'))) d k h) ∧
        (∀ h, 1 ≤ h → h ≤ D → ∀ x : Fin d → ℝ,
          0 ≤ compressionResidual (desc (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
            (compressionStart d k D v τ ξ δ'))) d k x h) ∧
        (∀ (A : Fin d → ℝ) (g' : ℕ → ℝ),
          HaltsWithin Ev (samplerEnv g')
            (historyStart (desc (final Pc (compressionEnv v u H₀ c₀ ω₀ ω₁ g)
              (compressionStart d k D v τ ξ δ'))) A)
            (C * ((d : ℝ) + k + τ⁻¹ + ξ⁻¹ + Real.exp D + Real.log (1 / δ') + c₀) ^ C))) ∧
      ∃ E : Set ((ℕ → Fin s × (Fin d → ℝ) × (Fin d → ℝ)) × (ℕ → Ω₀) × (ℕ → ℝ)),
        MeasurableSet E ∧
        (∀ ω ∈ E,
          (∀ i, sqNorm (u i) ≤ 1 →
            historyAcceptance Ev (desc (final Pc (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
                (compressionStart d k D v τ ξ δ'))) v lam₀ H₀ 0 (u i) - τ ≤
              historyAcceptance Ev (desc (final Pc (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
                (compressionStart d k D v τ ξ δ'))) v lam₀ H₀ D (u i)) ∧
          (∀ h, 1 ≤ h → h ≤ D →
            ∑ i, w i *
              historyAcceptance Ev (desc (final Pc (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
                (compressionStart d k D v τ ξ δ'))) v lam₀ H₀ D (u i) *
              compressionResidual (desc (final Pc (compressionEnv v u H₀ c₀ ω.1 ω.2.1 ω.2.2)
                (compressionStart d k D v τ ξ δ'))) d k (u i) h ≤ 2 * k * ξ)) ∧
        ENNReal.ofReal (1 - δ') ≤
          ((iidTape (viewPairLaw (d := d) w)).prod ((iidTape lam₀).prod gaussTape)) E :=
  GaussMixGated.ExactReal.proposition_4_1_proof C₀ hC₀
