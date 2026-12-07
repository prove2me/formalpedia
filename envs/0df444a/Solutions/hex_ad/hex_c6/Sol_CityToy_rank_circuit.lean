-- Prove2me | solution 1 for CityToy.rank_circuit
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:04:15.596106+00:00
-- url     : https://prove2.me/submissions/0c04ed4d-cf79-4263-9a58-4a9c8dc5cfc4

import Mathlib
import Definitions.hex_d5.hex_ca.Def_CityToy


/-! Generic machinery: compiling expression trees and simultaneous register updates into
`CityToy` circuits. -/

namespace CityToy

variable {F : Type} [Field F] [DecidableEq F] {ι : Type}

/-- Values of the wires of a gate list. -/
def vals (gs : List (Gate F ι)) (x : ι → F) : List F :=
  gs.foldl (fun vs g => vs ++ [g.eval x vs]) []

lemma vals_append_single (gs : List (Gate F ι)) (g : Gate F ι) (x : ι → F) :
    vals (gs ++ [g]) x = vals gs x ++ [g.eval x (vals gs x)] := by
  simp [vals, List.foldl_append]

lemma length_vals (gs : List (Gate F ι)) (x : ι → F) : (vals gs x).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals]
  | append_singleton gs g ih => simp [vals_append_single, ih]

lemma vals_append (gs hs : List (Gate F ι)) (x : ι → F) :
    ∃ t, vals (gs ++ hs) x = vals gs x ++ t := by
  induction hs using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton hs g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.eval x (vals (gs ++ hs) x)], ?_⟩
    rw [← List.append_assoc, vals_append_single, ht, List.append_assoc]

/-- Value of wire `k`. -/
def val (gs : List (Gate F ι)) (x : ι → F) (k : ℕ) : F := (vals gs x).getD k 0

lemma val_append (gs hs : List (Gate F ι)) (x : ι → F) {k : ℕ} (hk : k < gs.length) :
    val (gs ++ hs) x k = val gs x k := by
  obtain ⟨t, ht⟩ := vals_append gs hs x
  simp only [val, ht]
  rw [List.getD_append _ _ _ _ (by rwa [length_vals])]

lemma val_last (gs : List (Gate F ι)) (g : Gate F ι) (x : ι → F) :
    val (gs ++ [g]) x gs.length = g.eval x (vals gs x) := by
  simp only [val, vals_append_single]
  rw [List.getD_append_right _ _ _ _ (by rw [length_vals])]
  simp [length_vals]

lemma output_eq (gs : List (Gate F ι)) (g : Gate F ι) (x : ι → F) :
    (Circuit.mk (gs ++ [g])).output x = val (gs ++ [g]) x gs.length := by
  have : (Circuit.mk (gs ++ [g])).values x = vals (gs ++ [g]) x := rfl
  simp only [Circuit.output, this, vals_append_single, List.getLastD_eq_getLast?,
    List.getLast?_append, List.getLast?_singleton, Option.some_or]
  rw [val_last]; rfl

/-! ## Expressions over registers -/

/-- Expression trees over registers `R` and circuit inputs `ι`. -/
inductive Expr (R : Type) (ι : Type)
  | reg (r : R)
  | inp (i : ι)
  | one
  | zero
  | add (a b : Expr R ι)
  | sub (a b : Expr R ι)
  | mul (a b : Expr R ι)
  | isZero (a : Expr R ι)

variable {R : Type}

/-- Semantics of an expression. -/
def Expr.eval (σ : R → F) (x : ι → F) : Expr R ι → F
  | .reg r => σ r
  | .inp i => x i
  | .one => 1
  | .zero => 0
  | .add a b => a.eval σ x + b.eval σ x
  | .sub a b => a.eval σ x - b.eval σ x
  | .mul a b => a.eval σ x * b.eval σ x
  | .isZero a => if a.eval σ x = 0 then 1 else 0

/-- Number of gates an expression compiles to (register leaves are free). -/
def Expr.size : Expr R ι → ℕ
  | .reg _ => 0
  | .inp _ => 1
  | .one => 1
  | .zero => 1
  | .add a b => a.size + b.size + 1
  | .sub a b => a.size + b.size + 1
  | .mul a b => a.size + b.size + 1
  | .isZero a => a.size + 1

/-- Compile an expression, given the wires `env` holding the registers; returns the extended
gate list and the root wire. -/
def compile (env : R → ℕ) : List (Gate F ι) → Expr R ι → List (Gate F ι) × ℕ
  | gs, .reg r => (gs, env r)
  | gs, .inp i => (gs ++ [.input i], gs.length)
  | gs, .one => (gs ++ [.const 1], gs.length)
  | gs, .zero => (gs ++ [.const 0], gs.length)
  | gs, .add a b =>
    let p := compile env gs a
    let q := compile env p.1 b
    (q.1 ++ [.add p.2 q.2], q.1.length)
  | gs, .sub a b =>
    let p := compile env gs a
    let q := compile env p.1 b
    (q.1 ++ [.sub p.2 q.2], q.1.length)
  | gs, .mul a b =>
    let p := compile env gs a
    let q := compile env p.1 b
    (q.1 ++ [.mul p.2 q.2], q.1.length)
  | gs, .isZero a =>
    let p := compile env gs a
    (p.1 ++ [.isZero p.2], p.1.length)

/-- `env` represents the register state `σ` in `gs` on input `x`. -/
def Rep (gs : List (Gate F ι)) (x : ι → F) (env : R → ℕ) (σ : R → F) : Prop :=
  ∀ r, env r < gs.length ∧ val gs x (env r) = σ r

lemma Rep.mono {gs : List (Gate F ι)} {x : ι → F} {env : R → ℕ} {σ : R → F}
    (h : Rep gs x env σ) (hs : List (Gate F ι)) : Rep (gs ++ hs) x env σ := by
  intro r
  obtain ⟨h1, h2⟩ := h r
  exact ⟨by simp; omega, by rw [val_append _ _ _ h1, h2]⟩

lemma compile_spec (env : R → ℕ) (e : Expr R ι) :
    ∀ (gs : List (Gate F ι)),
      (∃ hs, (compile env gs e).1 = gs ++ hs) ∧
      (compile env gs e).1.length = gs.length + e.size ∧
      ∀ x σ, Rep gs x env σ →
        (compile env gs e).2 < (compile env gs e).1.length ∧
        val (compile env gs e).1 x (compile env gs e).2 = e.eval σ x := by
  induction e with
  | reg r =>
    intro gs
    refine ⟨⟨[], by simp [compile]⟩, by simp [compile, Expr.size], fun x σ h => ?_⟩
    exact h r
  | inp i =>
    intro gs
    refine ⟨⟨_, rfl⟩, by simp [compile, Expr.size], fun x σ h => ?_⟩
    refine ⟨by simp [compile], ?_⟩
    simp only [compile]; rw [val_last]; rfl
  | one =>
    intro gs
    refine ⟨⟨_, rfl⟩, by simp [compile, Expr.size], fun x σ h => ?_⟩
    refine ⟨by simp [compile], ?_⟩
    simp only [compile]; rw [val_last]; rfl
  | zero =>
    intro gs
    refine ⟨⟨_, rfl⟩, by simp [compile, Expr.size], fun x σ h => ?_⟩
    refine ⟨by simp [compile], ?_⟩
    simp only [compile]; rw [val_last]; rfl
  | add a b iha ihb =>
    intro gs
    obtain ⟨⟨ha, hae⟩, hal, has⟩ := iha gs
    obtain ⟨⟨hb, hbe⟩, hbl, hbs⟩ := ihb (compile env gs a).1
    refine ⟨by simp only [compile]; rw [hbe, hae]; exact ⟨_, List.append_assoc _ _ _ |>.trans (List.append_assoc _ _ _)⟩,
      by simp only [compile]; simp [hbl, hal, Expr.size]; omega, fun x σ h => ?_⟩
    have hA := has x σ h
    have h' : Rep (compile env gs a).1 x env σ := by rw [hae]; exact h.mono ha
    have hB := hbs x σ h'
    refine ⟨by simp [compile], ?_⟩
    simp only [compile]
    rw [val_last]
    simp only [Gate.eval, Expr.eval]
    have e1 : (vals (compile env (compile env gs a).1 b).1 x).getD (compile env gs a).2 0 =
        a.eval σ x := by
      have := hA.2
      rw [← this, hbe]
      exact val_append _ _ _ hA.1
    have e2 : (vals (compile env (compile env gs a).1 b).1 x).getD
        (compile env (compile env gs a).1 b).2 0 = b.eval σ x := hB.2
    rw [e1, e2]
  | sub a b iha ihb =>
    intro gs
    obtain ⟨⟨ha, hae⟩, hal, has⟩ := iha gs
    obtain ⟨⟨hb, hbe⟩, hbl, hbs⟩ := ihb (compile env gs a).1
    refine ⟨by simp only [compile]; rw [hbe, hae]; exact ⟨_, List.append_assoc _ _ _ |>.trans (List.append_assoc _ _ _)⟩,
      by simp only [compile]; simp [hbl, hal, Expr.size]; omega, fun x σ h => ?_⟩
    have hA := has x σ h
    have h' : Rep (compile env gs a).1 x env σ := by rw [hae]; exact h.mono ha
    have hB := hbs x σ h'
    refine ⟨by simp [compile], ?_⟩
    simp only [compile]
    rw [val_last]
    simp only [Gate.eval, Expr.eval]
    have e1 : (vals (compile env (compile env gs a).1 b).1 x).getD (compile env gs a).2 0 =
        a.eval σ x := by
      have := hA.2
      rw [← this, hbe]
      exact val_append _ _ _ hA.1
    have e2 : (vals (compile env (compile env gs a).1 b).1 x).getD
        (compile env (compile env gs a).1 b).2 0 = b.eval σ x := hB.2
    rw [e1, e2]
  | mul a b iha ihb =>
    intro gs
    obtain ⟨⟨ha, hae⟩, hal, has⟩ := iha gs
    obtain ⟨⟨hb, hbe⟩, hbl, hbs⟩ := ihb (compile env gs a).1
    refine ⟨by simp only [compile]; rw [hbe, hae]; exact ⟨_, List.append_assoc _ _ _ |>.trans (List.append_assoc _ _ _)⟩,
      by simp only [compile]; simp [hbl, hal, Expr.size]; omega, fun x σ h => ?_⟩
    have hA := has x σ h
    have h' : Rep (compile env gs a).1 x env σ := by rw [hae]; exact h.mono ha
    have hB := hbs x σ h'
    refine ⟨by simp [compile], ?_⟩
    simp only [compile]
    rw [val_last]
    simp only [Gate.eval, Expr.eval]
    have e1 : (vals (compile env (compile env gs a).1 b).1 x).getD (compile env gs a).2 0 =
        a.eval σ x := by
      have := hA.2
      rw [← this, hbe]
      exact val_append _ _ _ hA.1
    have e2 : (vals (compile env (compile env gs a).1 b).1 x).getD
        (compile env (compile env gs a).1 b).2 0 = b.eval σ x := hB.2
    rw [e1, e2]
  | isZero a iha =>
    intro gs
    obtain ⟨⟨ha, hae⟩, hal, has⟩ := iha gs
    refine ⟨by simp only [compile]; rw [hae]; exact ⟨_, List.append_assoc _ _ _⟩,
      by simp only [compile]; simp [hal, Expr.size]; omega, fun x σ h => ?_⟩
    have hA := has x σ h
    refine ⟨by simp [compile], ?_⟩
    simp only [compile]
    rw [val_last]
    simp only [Gate.eval, Expr.eval]
    have e1 : (vals (compile env gs a).1 x).getD (compile env gs a).2 0 = a.eval σ x := hA.2
    rw [e1]

/-! ## Simultaneous register updates -/

/-- A step updates some registers simultaneously from the old register state. -/
abbrev Step (R ι : Type) := R → Option (Expr R ι)

def optSize : Option (Expr R ι) → ℕ
  | none => 0
  | some e => e.size

def stepSem (x : ι → F) (σ : R → F) (s : Step R ι) (r : R) : F :=
  match s r with
  | none => σ r
  | some e => e.eval σ x

variable [DecidableEq R]

def stepAcc (env : R → ℕ) (s : Step R ι) (acc : List (Gate F ι) × (R → ℕ)) (r : R) :
    List (Gate F ι) × (R → ℕ) :=
  match s r with
  | none => acc
  | some e =>
    let p := compile env acc.1 e
    (p.1, Function.update acc.2 r p.2)

/-- Compile one step, processing the registers in the list `rs`. -/
def compileStep (env : R → ℕ) (gs : List (Gate F ι)) (s : Step R ι) (rs : List R) :
    List (Gate F ι) × (R → ℕ) :=
  rs.foldl (stepAcc env s) (gs, env)

def StepInv (gs : List (Gate F ι)) (env : R → ℕ) (s : Step R ι) (p : List R)
    (acc : List (Gate F ι) × (R → ℕ)) : Prop :=
  (∃ hs, acc.1 = gs ++ hs) ∧ acc.1.length = gs.length + (p.map fun r => optSize (s r)).sum ∧
    ∀ x σ, Rep gs x env σ →
      Rep acc.1 x acc.2 (fun r => if r ∈ p then stepSem x σ s r else σ r)

lemma stepInv_foldl (gs : List (Gate F ι)) (env : R → ℕ) (s : Step R ι) :
    ∀ (l p : List R) (acc : List (Gate F ι) × (R → ℕ)), StepInv gs env s p acc →
      StepInv gs env s (p ++ l) (l.foldl (stepAcc env s) acc) := by
  intro l
  induction l with
  | nil => intro p acc h; simpa using h
  | cons r l ih =>
    intro p acc h
    rw [List.foldl_cons, show p ++ r :: l = (p ++ [r]) ++ l by simp]
    apply ih
    obtain ⟨⟨hs, hhs⟩, hlen, hrep⟩ := h
    unfold stepAcc
    rcases hsr : s r with _ | e
    · refine ⟨⟨hs, hhs⟩, by simp [hlen, hsr, optSize], fun x σ hσ => ?_⟩
      have := hrep x σ hσ
      intro r'
      obtain ⟨h1, h2⟩ := this r'
      refine ⟨h1, ?_⟩
      rw [h2]
      by_cases hr' : r' ∈ p
      · simp [hr']
      · by_cases hrr : r' = r
        · subst hrr; simp [hr', stepSem, hsr]
        · simp [hr', hrr]
    · obtain ⟨⟨hs2, hhs2⟩, hlen2, hsem⟩ := compile_spec env e acc.1
      refine ⟨⟨hs ++ hs2, by simp only; rw [hhs2, hhs, List.append_assoc]⟩,
        by simp only; rw [hlen2, hlen]; simp [hsr, optSize]; ring, fun x σ hσ => ?_⟩
      have hacc : Rep acc.1 x env σ := by rw [hhs]; exact hσ.mono hs
      obtain ⟨hroot, hval⟩ := hsem x σ hacc
      have hold := hrep x σ hσ
      intro r'
      by_cases hrr : r' = r
      · subst hrr
        simp only [Function.update_self]
        refine ⟨hroot, ?_⟩
        rw [hval]; simp [stepSem, hsr]
      · simp only [Function.update_of_ne hrr]
        obtain ⟨h1, h2⟩ := hold r'
        refine ⟨by rw [hhs2]; simp; omega, ?_⟩
        rw [hhs2, val_append _ _ _ h1, h2]
        simp [hrr]

lemma compileStep_spec [Fintype R] (env : R → ℕ) (gs : List (Gate F ι)) (s : Step R ι) :
    let res := compileStep env gs s Finset.univ.toList
    (∃ hs, res.1 = gs ++ hs) ∧ res.1.length = gs.length + ∑ r, optSize (s r) ∧
      ∀ x σ, Rep gs x env σ → Rep res.1 x res.2 (stepSem x σ s) := by
  have h0 : StepInv gs env s [] (gs, env) :=
    ⟨⟨[], by simp⟩, by simp, fun x σ hσ => by simpa using hσ⟩
  obtain ⟨hpre, hlen, hrep⟩ := stepInv_foldl gs env s Finset.univ.toList [] (gs, env) h0
  refine ⟨hpre, ?_, fun x σ hσ => ?_⟩
  · rw [compileStep, hlen]; simp only [List.nil_append]
    congr 1
    exact Finset.sum_map_toList _ _
  · have := hrep x σ hσ
    simp only [List.nil_append, Finset.mem_toList, Finset.mem_univ, if_true] at this
    exact this

/-- Compile a list of steps. -/
noncomputable def compileProg [Fintype R] (gs : List (Gate F ι)) (env : R → ℕ) :
    List (Step R ι) → List (Gate F ι) × (R → ℕ)
  | [] => (gs, env)
  | s :: ss =>
    let p := compileStep env gs s Finset.univ.toList
    compileProg p.1 p.2 ss

def progSem (x : ι → F) (σ : R → F) : List (Step R ι) → (R → F)
  | [] => σ
  | s :: ss => progSem x (stepSem x σ s) ss

def stepSize [Fintype R] (s : Step R ι) : ℕ := ∑ r, optSize (s r)

lemma compileProg_spec [Fintype R] :
    ∀ (ss : List (Step R ι)) (gs : List (Gate F ι)) (env : R → ℕ),
      (∃ hs, (compileProg gs env ss).1 = gs ++ hs) ∧
      (compileProg gs env ss).1.length = gs.length + (ss.map stepSize).sum ∧
      ∀ x σ, Rep gs x env σ →
        Rep (compileProg gs env ss).1 x (compileProg gs env ss).2 (progSem x σ ss) := by
  intro ss
  induction ss with
  | nil => intro gs env; exact ⟨⟨[], by simp [compileProg]⟩, by simp [compileProg],
      fun x σ h => h⟩
  | cons s ss ih =>
    intro gs env
    obtain ⟨⟨hs1, h1⟩, hl1, hr1⟩ := compileStep_spec env gs s
    obtain ⟨⟨hs2, h2⟩, hl2, hr2⟩ := ih (compileStep env gs s Finset.univ.toList).1
      (compileStep env gs s Finset.univ.toList).2
    refine ⟨⟨hs1 ++ hs2, ?_⟩, ?_, fun x σ hσ => ?_⟩
    · simp only [compileProg]; rw [h2, h1, List.append_assoc]
    · simp only [compileProg]; rw [hl2, hl1]; simp [stepSize]; ring
    · simp only [compileProg, progSem]
      exact hr2 x _ (hr1 x σ hσ)

end CityToy

/-! Oblivious division-free Gaussian elimination as register steps, and its semantics. -/

namespace CityToy

namespace Gauss

variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {m n : ℕ}

/-- Registers: matrix rows, the accumulator row `P`, and a one-hot counter. -/
abbrev Reg (m n : ℕ) := (Fin m × Fin n) ⊕ (Fin n ⊕ Fin (n + 1))

abbrev rowR (i : Fin m) (j : Fin n) : Reg m n := Sum.inl (i, j)
abbrev pR (j : Fin n) : Reg m n := Sum.inr (Sum.inl j)
abbrev hR (k : Fin (n + 1)) : Reg m n := Sum.inr (Sum.inr k)

open CityToy.Expr

def tz (c : Fin n) : Expr (Reg m n) ι := isZero (reg (pR c))
def tu (c : Fin n) : Expr (Reg m n) ι := sub one (isZero (reg (pR c)))

def pExpr (c : Fin n) (i : Fin m) (j : Fin n) : Expr (Reg m n) ι :=
  add (mul (tz c) (reg (rowR i j))) (mul (tu c) (reg (pR j)))

def rowExpr (c : Fin n) (i : Fin m) (j : Fin n) : Expr (Reg m n) ι :=
  add (mul (tz c) (reg (pR j)))
    (mul (tu c) (sub (mul (reg (pR c)) (reg (rowR i j))) (mul (reg (rowR i c)) (reg (pR j)))))

/-- Pair step `(c, i)`: combine row `i` with the accumulator at column `c`. -/
def pairStep (c : Fin n) (i : Fin m) : Step (Reg m n) ι
  | Sum.inl (i', j) => if i' = i then some (rowExpr c i j) else none
  | Sum.inr (Sum.inl j) => some (pExpr c i j)
  | Sum.inr (Sum.inr _) => none

def hExpr (c : Fin n) (k : Fin (n + 1)) : Expr (Reg m n) ι :=
  if hk : (k : ℕ) = 0 then mul (tz c) (reg (hR k))
  else add (mul (tz c) (reg (hR k))) (mul (tu c) (reg (hR ⟨k - 1, by omega⟩)))

/-- Finish step for column `c`: drop the accumulator if its `c`-entry is nonzero, and
advance the counter. -/
def finishStep (c : Fin n) : Step (Reg m n) ι
  | Sum.inl _ => none
  | Sum.inr (Sum.inl j) => some (mul (tz c) (reg (pR j)))
  | Sum.inr (Sum.inr k) => some (hExpr c k)

/-- Load step: rows from the input matrix (columns reindexed by `e`). -/
def loadStep {κ : Type} (e : κ ≃ Fin n) : Step (Reg m n) (Fin m × κ)
  | Sum.inl (i, j) => some (inp (i, e.symm j))
  | Sum.inr _ => none

def colSteps (c : Fin n) : List (Step (Reg m n) ι) :=
  (List.finRange m).map (pairStep c) ++ [finishStep c]

def allSteps {κ : Type} (e : κ ≃ Fin n) : List (Step (Reg m n) (Fin m × κ)) :=
  loadStep e :: (List.finRange n).flatMap colSteps

/-! ## Semantics -/

variable (σ : Reg m n → F)

def rowsOf (σ : Reg m n → F) (i : Fin m) : Fin n → F := fun j => σ (rowR i j)
def accOf (σ : Reg m n → F) : Fin n → F := fun j => σ (pR j)

/-- All stored vectors: the accumulator (`none`) and the rows. -/
def vecs (σ : Reg m n → F) : Option (Fin m) → Fin n → F
  | none => accOf σ
  | some i => rowsOf σ i

def S (σ : Reg m n → F) : Submodule F (Fin n → F) := Submodule.span F (Set.range (vecs σ))

lemma tz_eval (c : Fin n) (x : ι → F) :
    (tz c : Expr (Reg m n) ι).eval σ x = if σ (pR c) = 0 then 1 else 0 := rfl
lemma tu_eval (c : Fin n) (x : ι → F) :
    (tu c : Expr (Reg m n) ι).eval σ x = 1 - (if σ (pR c) = 0 then 1 else 0) := rfl

lemma pair_acc (c : Fin n) (i : Fin m) (x : ι → F) :
    accOf (stepSem x σ (pairStep c i)) =
      if σ (pR c) = 0 then rowsOf σ i else accOf σ := by
  funext j
  by_cases h : σ (pR c) = 0 <;>
    simp [accOf, stepSem, pairStep, pExpr, Expr.eval, tz_eval, tu_eval, h, rowsOf]

lemma pair_row_self (c : Fin n) (i : Fin m) (x : ι → F) :
    rowsOf (stepSem x σ (pairStep c i)) i =
      if σ (pR c) = 0 then accOf σ else σ (pR c) • rowsOf σ i - σ (rowR i c) • accOf σ := by
  funext j
  by_cases h : σ (pR c) = 0 <;>
    simp [accOf, stepSem, pairStep, rowExpr, Expr.eval, tz_eval, tu_eval, h, rowsOf]

lemma pair_row_ne (c : Fin n) (i i' : Fin m) (hi : i' ≠ i) (x : ι → F) :
    rowsOf (stepSem x σ (pairStep c i)) i' = rowsOf σ i' := by
  funext j
  simp [stepSem, pairStep, hi, rowsOf]

lemma pair_h (c : Fin n) (i : Fin m) (x : ι → F) (k : Fin (n + 1)) :
    stepSem x σ (pairStep c i) (hR k) = σ (hR k) := by
  simp [stepSem, pairStep]

lemma finish_row (c : Fin n) (x : ι → F) (i : Fin m) :
    rowsOf (stepSem x σ (finishStep c)) i = rowsOf σ i := by
  funext j; simp [stepSem, finishStep, rowsOf]

lemma finish_acc (c : Fin n) (x : ι → F) :
    accOf (stepSem x σ (finishStep c)) = if σ (pR c) = 0 then accOf σ else 0 := by
  funext j
  by_cases h : σ (pR c) = 0 <;> simp [accOf, stepSem, finishStep, Expr.eval, tz_eval, h]

lemma finish_h (c : Fin n) (x : ι → F) (k : Fin (n + 1)) :
    stepSem x σ (finishStep c) (hR k) =
      if σ (pR c) = 0 then σ (hR k)
      else if hk : (k : ℕ) = 0 then 0 else σ (hR ⟨k - 1, by omega⟩) := by
  by_cases h : σ (pR c) = 0 <;> by_cases hk : (k : ℕ) = 0 <;>
    simp [stepSem, finishStep, hExpr, hk, Expr.eval, tz_eval, tu_eval, h]

/-- The pair step preserves the span. -/
lemma pair_S (c : Fin n) (i : Fin m) (x : ι → F) :
    S (stepSem x σ (pairStep c i)) = S σ := by
  set σ' := stepSem x σ (pairStep c i)
  have hrow := pair_row_self σ c i x
  have hacc := pair_acc σ c i x
  apply le_antisymm
  · rw [S, Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    have hA : accOf σ ∈ S σ := Submodule.subset_span ⟨none, rfl⟩
    have hR' : ∀ i', rowsOf σ i' ∈ S σ := fun i' => Submodule.subset_span ⟨some i', rfl⟩
    rcases o with _ | i'
    · show accOf σ' ∈ S σ
      rw [hacc]; split_ifs
      · exact hR' i
      · exact hA
    · show rowsOf σ' i' ∈ S σ
      by_cases hi : i' = i
      · subst hi; rw [hrow]; split_ifs
        · exact hA
        · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hR' _))
            (Submodule.smul_mem _ _ hA)
      · rw [pair_row_ne σ c i i' hi x]; exact hR' i'
  · rw [S, Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    have hA : accOf σ' ∈ S σ' := Submodule.subset_span ⟨none, rfl⟩
    have hR' : ∀ i', rowsOf σ' i' ∈ S σ' := fun i' => Submodule.subset_span ⟨some i', rfl⟩
    by_cases h : σ (pR c) = 0
    · rcases o with _ | i'
      · show accOf σ ∈ S σ'
        have := hR' i; rw [hrow, if_pos h] at this; exact this
      · show rowsOf σ i' ∈ S σ'
        by_cases hi : i' = i
        · subst hi; have := hA; rw [hacc, if_pos h] at this; exact this
        · rw [← pair_row_ne σ c i i' hi x]; exact hR' i'
    · rcases o with _ | i'
      · show accOf σ ∈ S σ'
        have := hA; rw [hacc, if_neg h] at this; exact this
      · show rowsOf σ i' ∈ S σ'
        by_cases hi : i' = i
        · subst hi
          have h1 := hR' i'
          rw [hrow, if_neg h] at h1
          have h2 : accOf σ ∈ S σ' := by have := hA; rw [hacc, if_neg h] at this; exact this
          have : rowsOf σ i' = (σ (pR c))⁻¹ •
              ((σ (pR c) • rowsOf σ i' - σ (rowR i' c) • accOf σ) + σ (rowR i' c) • accOf σ) := by
            rw [sub_add_cancel, smul_smul, inv_mul_cancel₀ h, one_smul]
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2))
        · rw [← pair_row_ne σ c i i' hi x]; exact hR' i'

lemma pair_row_c (c : Fin n) (i : Fin m) (x : ι → F) :
    rowsOf (stepSem x σ (pairStep c i)) i c = 0 := by
  rw [pair_row_self]
  by_cases h : σ (pR c) = 0
  · simp [h, accOf]
  · simp [h, rowsOf, accOf]; ring

def zeroCol (σ : Reg m n → F) (c : Fin n) : Prop := accOf σ c = 0 ∧ ∀ i, rowsOf σ i c = 0

lemma pair_zeroCol (c c' : Fin n) (i : Fin m) (x : ι → F) (h : zeroCol σ c') :
    zeroCol (stepSem x σ (pairStep c i)) c' := by
  obtain ⟨hA, hR'⟩ := h
  refine ⟨?_, fun i' => ?_⟩
  · rw [pair_acc]; split_ifs
    · exact hR' i
    · exact hA
  · by_cases hi : i' = i
    · subst hi; rw [pair_row_self]; split_ifs
      · exact hA
      · simp [hA, hR' i']
    · rw [pair_row_ne σ c i i' hi]; exact hR' i'

lemma progSem_append (x : ι → F) (σ : Reg m n → F) (l1 l2 : List (Step (Reg m n) ι)) :
    progSem x σ (l1 ++ l2) = progSem x (progSem x σ l1) l2 := by
  induction l1 generalizing σ with
  | nil => rfl
  | cons s l ih => exact ih _

/-- Effect of sweeping a list of rows at column `c`. -/
lemma sweep (c : Fin n) (x : ι → F) :
    ∀ (l : List (Fin m)) (σ : Reg m n → F),
      let σ' := progSem x σ (l.map (pairStep c))
      S σ' = S σ ∧ (∀ k, σ' (hR k) = σ (hR k)) ∧ (∀ c', zeroCol σ c' → zeroCol σ' c') ∧
        ∀ i, (i ∈ l ∨ rowsOf σ i c = 0) → rowsOf σ' i c = 0 := by
  intro l
  induction l with
  | nil =>
    intro σ
    refine ⟨rfl, fun _ => rfl, fun _ h => h, fun i h => ?_⟩
    rcases h with h | h
    · simp at h
    · exact h
  | cons i0 l ih =>
    intro σ
    simp only [List.map_cons, progSem]
    obtain ⟨h1, h2, h3, h4⟩ := ih (stepSem x σ (pairStep c i0))
    refine ⟨h1.trans (pair_S σ c i0 x), fun k => (h2 k).trans (pair_h σ c i0 x k),
      fun c' hc' => h3 c' (pair_zeroCol σ c c' i0 x hc'), fun i hi => h4 i ?_⟩
    by_cases hii : i = i0
    · subst hii; right; exact pair_row_c σ c i x
    · rcases hi with hi | hi
      · rcases List.mem_cons.mp hi with h | h
        · exact absurd h hii
        · left; exact h
      · right; rw [pair_row_ne σ c i0 i hii]; exact hi

lemma range_vecs (σ : Reg m n → F) :
    Set.range (vecs σ) = insert (accOf σ) (Set.range (rowsOf σ)) := by
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨o, rfl⟩
    rcases o with _ | i
    · left; rfl
    · right; exact ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩

lemma S_eq (σ : Reg m n → F) :
    S σ = Submodule.span F {accOf σ} ⊔ Submodule.span F (Set.range (rowsOf σ)) := by
  rw [S, range_vecs, Submodule.span_insert]

/-- One-hot counter at `K`. -/
def Hot (σ : Reg m n → F) (K : ℕ) : Prop := ∀ k : Fin (n + 1), σ (hR k) = if (k : ℕ) = K then 1 else 0

lemma finish_found (c : Fin n) (x : ι → F) (hrows : ∀ i, rowsOf σ i c = 0)
    (hP : σ (pR c) ≠ 0) :
    Module.finrank F (S σ) = Module.finrank F (S (stepSem x σ (finishStep c))) + 1 := by
  set σ' := stepSem x σ (finishStep c)
  have hS' : S σ' = Submodule.span F (Set.range (rowsOf σ)) := by
    rw [S_eq, finish_acc, if_neg hP]
    simp only [Submodule.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
    rw [show rowsOf σ' = rowsOf σ from funext fun i => finish_row σ c x i]
  have hnot : ∀ v ∈ Submodule.span F (Set.range (rowsOf σ)), v c = 0 := by
    intro v hv
    have hle : Submodule.span F (Set.range (rowsOf σ)) ≤ LinearMap.ker (LinearMap.proj c) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; simp [hrows i]
    have := hle hv
    simpa using this
  have hinf : Submodule.span F (Set.range (rowsOf σ)) ⊓ Submodule.span F {accOf σ} = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv2
    have := hnot _ hv1
    simp only [Pi.smul_apply, smul_eq_mul, accOf] at this
    rcases mul_eq_zero.mp this with ha | ha
    · simp [ha]
    · exact absurd ha hP
  have hP0 : accOf σ ≠ 0 := fun h => hP (congrFun h c)
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F (Set.range (rowsOf σ))) (Submodule.span F {accOf σ})
  rw [hinf, finrank_bot, finrank_span_singleton hP0, add_zero] at h
  rw [S_eq, sup_comm, h, hS']

variable (rk : ℕ)

/-- Invariant after processing the columns in `D`. -/
def Inv (D : Finset (Fin n)) (σ : Reg m n → F) : Prop :=
  (∀ c ∈ D, zeroCol σ c) ∧ ∃ K, K ≤ D.card ∧ Hot σ K ∧ K + Module.finrank F (S σ) = rk

lemma col_step (x : ι → F) (D : Finset (Fin n)) (c : Fin n) (hc : c ∉ D) (σ : Reg m n → F)
    (h : Inv rk D σ) : Inv rk (insert c D) (progSem x σ (colSteps c)) := by
  obtain ⟨hz, K, hK, hhot, hrk⟩ := h
  rw [colSteps, progSem_append]
  obtain ⟨hS1, hh1, hz1, hrow1⟩ := sweep c x (List.finRange m) σ
  set σ1 := progSem x σ ((List.finRange m).map (pairStep c))
  have hrows : ∀ i, rowsOf σ1 i c = 0 := fun i => hrow1 i (Or.inl (List.mem_finRange i))
  simp only [progSem]
  set σ2 := stepSem x σ1 (finishStep c)
  have hDc : D.card < n := by
    have : D ⊆ Finset.univ.erase c := fun d hd => Finset.mem_erase.mpr ⟨fun h => hc (h ▸ hd),
      Finset.mem_univ _⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have : 0 < n := Fin.pos c
    omega
  have hzc : ∀ c', zeroCol σ1 c' → zeroCol σ2 c' := by
    intro c' ⟨hA, hR'⟩
    refine ⟨?_, fun i => by rw [finish_row]; exact hR' i⟩
    rw [finish_acc]; split_ifs
    · exact hA
    · rfl
  refine ⟨?_, ?_⟩
  · intro c' hc'
    rcases Finset.mem_insert.mp hc' with rfl | hc'
    · refine ⟨?_, fun i => by rw [finish_row]; exact hrows i⟩
      rw [finish_acc]; split_ifs with hp
      · exact hp
      · rfl
    · exact hzc c' (hz1 c' (hz c' hc'))
  · by_cases hp : σ1 (pR c) = 0
    · refine ⟨K, le_trans hK (Finset.card_le_card (Finset.subset_insert _ _)), ?_, ?_⟩
      · intro k
        show stepSem x σ1 (finishStep c) (hR k) = _
        rw [finish_h, if_pos hp, hh1]; exact hhot k
      · have : S σ2 = S σ1 := by
          rw [S_eq, S_eq, finish_acc, if_pos hp,
            show rowsOf σ2 = rowsOf σ1 from funext fun i => finish_row σ1 c x i]
        rw [this, hS1]; exact hrk
    · refine ⟨K + 1, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hc]; omega
      · intro k
        show stepSem x σ1 (finishStep c) (hR k) = _
        rw [finish_h, if_neg hp]
        split_ifs with h0 h1 h1
        · omega
        · rfl
        · rw [hh1, hhot]; simp only [Fin.val_mk]; rw [if_pos (by omega)]
        · rw [hh1, hhot]; simp only [Fin.val_mk]; rw [if_neg (by omega)]
      · have := finish_found σ1 c x hrows hp
        rw [hS1] at this
        show K + 1 + Module.finrank F (S (stepSem x σ1 (finishStep c))) = rk
        omega

lemma cols (x : ι → F) : ∀ (l : List (Fin n)) (D : Finset (Fin n)) (σ : Reg m n → F),
    l.Nodup → (∀ c ∈ l, c ∉ D) → Inv rk D σ →
      Inv rk (D ∪ l.toFinset) (progSem x σ (l.flatMap colSteps)) := by
  intro l
  induction l with
  | nil => intro D σ _ _ h; show Inv rk (D ∪ ∅) σ; simpa using h
  | cons c l ih =>
    intro D σ hnd hdisj h
    rw [List.flatMap_cons, progSem_append]
    have h1 := col_step rk x D c (hdisj c (List.mem_cons_self ..)) σ h
    have h2 := ih (insert c D) _ (List.nodup_cons.mp hnd).2 (fun c' hc' => by
      rw [Finset.mem_insert]; rintro (rfl | h')
      · exact (List.nodup_cons.mp hnd).1 hc'
      · exact hdisj c' (List.mem_cons_of_mem _ hc') h') h1
    have : insert c D ∪ l.toFinset = D ∪ (c :: l).toFinset := by
      ext; simp [or_left_comm]
    rw [← this]; exact h2

end Gauss

end CityToy

namespace CityToy

namespace Gauss

open CityToy.Expr

variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {m n : ℕ}

lemma size_pair (c : Fin n) (i : Fin m) : stepSize (pairStep (ι := ι) c i) = 17 * n := by
  simp only [stepSize, Fintype.sum_sum_type, Fintype.sum_prod_type, pairStep]
  have h1 : ∀ (i' : Fin m) (j : Fin n), optSize (if i' = i then some (rowExpr (ι := ι) c i j)
      else none) = if i' = i then 10 else 0 := by
    intro i' j; split_ifs <;> rfl
  have h2 : ∀ j : Fin n, optSize (some (pExpr (ι := ι) c i j)) = 7 := fun j => rfl
  simp only [h1, h2]
  simp [optSize]
  ring

lemma size_finish (c : Fin n) : stepSize (finishStep (ι := ι) (m := m) c) = 9 * n + 2 := by
  simp only [stepSize, Fintype.sum_sum_type, finishStep]
  have h2 : ∀ j : Fin n, optSize (some (mul (tz (ι := ι) (m := m) c) (reg (pR j)))) = 2 :=
    fun j => rfl
  have h3 : ∀ k : Fin (n + 1), optSize (some (hExpr (ι := ι) (m := m) c k)) =
      if (k : ℕ) = 0 then 2 else 7 := by
    intro k; unfold hExpr; split_ifs <;> rfl
  simp only [h2, h3]
  simp [optSize, Fin.sum_univ_succ]
  ring

lemma size_load {κ : Type} (e : κ ≃ Fin n) :
    stepSize (loadStep (m := m) e) = m * n := by
  simp [stepSize, Fintype.sum_sum_type, Fintype.sum_prod_type, loadStep, optSize, Expr.size]

lemma size_col (c : Fin n) :
    ((colSteps (ι := ι) (m := m) c).map stepSize).sum = m * (17 * n) + (9 * n + 2) := by
  have : (List.finRange m).map (fun i => stepSize (pairStep (ι := ι) c i)) =
      List.replicate m (17 * n) := by
    rw [List.eq_replicate_iff]; simp [size_pair]
  simp only [colSteps, List.map_append, List.map_map, List.sum_append, Function.comp_def, this,
    List.sum_replicate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, size_finish,
    smul_eq_mul, add_zero]

lemma size_cols : ∀ l : List (Fin n),
    ((l.flatMap (colSteps (ι := ι) (m := m))).map stepSize).sum =
      l.length * (m * (17 * n) + (9 * n + 2)) := by
  intro l
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, size_col]
    simp; ring

lemma size_all {κ : Type} (e : κ ≃ Fin n) :
    ((allSteps (m := m) e).map stepSize).sum = m * n + n * (m * (17 * n) + (9 * n + 2)) := by
  simp only [allSteps, List.map_cons, List.sum_cons, size_load, size_cols, List.length_finRange]

/-- The counter sum `∑_{k < min(N, r)} h_k`, ending in a zero leaf. -/
def sumN (r : ℕ) : ℕ → Expr (Reg m n) ι
  | 0 => zero
  | k + 1 => if h : k < r ∧ k < n + 1 then add (reg (hR ⟨k, h.2⟩)) (sumN r k) else sumN r k

lemma sumN_size (r : ℕ) : ∀ N, (sumN (m := m) (n := n) (ι := ι) r N).size ≤ N + 1 := by
  intro N; induction N with
  | zero => simp [sumN, Expr.size]
  | succ k ih =>
    simp only [sumN]; split_ifs
    · simp [Expr.size]; omega
    · omega

lemma sumN_eval (r : ℕ) (σ : Reg m n → F) (x : ι → F) (K : ℕ) (hK : K ≤ n) (hot : Hot σ K) :
    ∀ N, N ≤ n + 1 →
      (sumN (m := m) (ι := ι) r N).eval σ x = if K < N ∧ K < r then 1 else 0 := by
  intro N; induction N with
  | zero => intro _; simp [sumN, Expr.eval]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have step : (sumN (m := m) (ι := ι) r (k + 1)).eval σ x =
        (if k < r then (if k = K then 1 else 0) else 0) +
          (if K < k ∧ K < r then 1 else 0) := by
      simp only [sumN]
      by_cases h : k < r ∧ k < n + 1
      · rw [dif_pos h]
        show σ (hR ⟨k, h.2⟩) + (sumN (m := m) (ι := ι) r k).eval σ x = _
        rw [ih', hot, if_pos h.1]
      · rw [dif_neg h, ih', if_neg (fun h' => h ⟨h', by omega⟩), zero_add]
    rw [step]
    by_cases a : k < r <;> by_cases b : k = K <;> by_cases c : K < k
    all_goals first
      | omega
      | (simp only [a, b, c, if_true, if_false]; split_ifs <;> first | rfl | (exfalso; omega) | simp_all <;> omega)

end Gauss

open Gauss CityToy.Expr

theorem rank_circuit'' (F : Type) [Field F] [DecidableEq F] (m : ℕ) (κ : Type) [Fintype κ]
    [DecidableEq κ] (r : ℕ) :
    ∃ C : Circuit F (Fin m × κ), C.size ≤ 50 * (m + Fintype.card κ + 1) ^ 3 ∧
      ∀ X : Matrix (Fin m) κ F, C.accepts (fun p => X p.1 p.2) = decide (X.rank < r) := by
  classical
  set n := Fintype.card κ
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let gs0 : List (Gate F (Fin m × κ)) := [Gate.const 0, Gate.const 1]
  let env0 : Reg m n → ℕ := fun q => if q = hR 0 then 1 else 0
  let σ0 : Reg m n → F := fun q => if q = hR 0 then 1 else 0
  let P := compileProg gs0 env0 (allSteps (m := m) e)
  let fin : Expr (Reg m n) (Fin m × κ) := add zero (sumN r (n + 1))
  let res := compile P.2 P.1 fin
  refine ⟨⟨res.1⟩, ?_, ?_⟩
  · obtain ⟨_, hlenP, _⟩ := compileProg_spec (allSteps (m := m) e) gs0 env0
    obtain ⟨_, hlenF, _⟩ := compile_spec P.2 fin P.1
    show res.1.length ≤ _
    have hfs : fin.size ≤ n + 4 := by
      have := sumN_size (m := m) (n := n) (ι := Fin m × κ) r (n + 1)
      simp only [fin, Expr.size] at this ⊢; omega
    have : res.1.length ≤ 2 + (m * n + n * (m * (17 * n) + (9 * n + 2))) + (n + 4) := by
      rw [hlenF, hlenP, size_all]; simp [gs0]; omega
    refine le_trans this ?_
    nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (n ^ 3), Nat.zero_le (m ^ 2 * n),
      Nat.zero_le (m * n ^ 2), Nat.zero_le (m ^ 2), Nat.zero_le (n ^ 2), Nat.zero_le (m * n),
      Nat.zero_le m, Nat.zero_le n]
  · intro X
    set x : Fin m × κ → F := fun p => X p.1 p.2
    -- initial representation
    have hv0 : vals gs0 x = [0, 1] := by simp [gs0, vals, Gate.eval]
    have hRep0 : Rep gs0 x env0 σ0 := by
      intro q
      by_cases hq : q = hR 0
      · simp [env0, σ0, hq, val, hv0, gs0]
      · simp [env0, σ0, hq, val, hv0, gs0]
    obtain ⟨_, _, hP⟩ := compileProg_spec (allSteps (m := m) e) gs0 env0
    have hRepP := hP x σ0 hRep0
    set σL := stepSem x σ0 (loadStep (m := m) e)
    have hσF : progSem x σ0 (allSteps (m := m) e) =
        progSem x σL ((List.finRange n).flatMap colSteps) := rfl
    -- invariant after loading
    have hInv0 : Inv X.rank (∅ : Finset (Fin n)) σL := by
      refine ⟨by simp, 0, by simp, ?_, ?_⟩
      · intro k
        show σ0 (hR k) = _
        simp only [σ0]
        by_cases hk : (k : ℕ) = 0
        · have : k = 0 := Fin.ext hk
          subst this; simp
        · rw [if_neg (fun h => hk (by simp only [Sum.inr.injEq] at h; rw [h]; rfl)), if_neg hk]
      · have hacc : accOf σL = 0 := by
          funext j; simp [accOf, σL, stepSem, loadStep, σ0]
        have hrows : rowsOf σL = (X.submatrix id e.symm).row := by
          funext i j; simp [rowsOf, σL, stepSem, loadStep, Expr.eval, x, Matrix.row]
        rw [S_eq, hacc, Submodule.span_singleton_eq_bot.mpr rfl, bot_sup_eq, hrows,
          ← Matrix.rank_eq_finrank_span_row, zero_add]
        exact Matrix.rank_submatrix X (Equiv.refl _) e.symm
    have hInvF := cols X.rank x (List.finRange n) ∅ σL (List.nodup_finRange n)
      (fun _ _ => Finset.notMem_empty _) hInv0
    rw [← hσF] at hInvF
    set σF := progSem x σ0 (allSteps (m := m) e)
    obtain ⟨hz, K, hK, hhot, hrk⟩ := hInvF
    have hD : (∅ : Finset (Fin n)) ∪ (List.finRange n).toFinset = Finset.univ := by
      ext c; simp
    rw [hD] at hz hK
    have hS0 : S σF = ⊥ := by
      rw [S, Submodule.span_eq_bot]
      rintro _ ⟨o, rfl⟩
      funext c
      obtain ⟨hA, hR'⟩ := hz c (Finset.mem_univ c)
      rcases o with _ | i
      · exact hA
      · exact hR' i
    rw [hS0, finrank_bot, add_zero] at hrk
    subst hrk
    have hKn : X.rank ≤ n := by simpa using hK
    -- the output
    have hout : (Circuit.mk res.1).output x = fin.eval σF x := by
      obtain ⟨_, _, hF⟩ := compile_spec P.2 fin P.1
      have hv := (hF x σF hRepP).2
      have : (Circuit.mk res.1).output x = val res.1 x res.2 := by
        show (Circuit.mk (compile P.2 P.1 fin).1).output x = _
        simp only [fin, compile]
        exact output_eq _ _ _
      rw [this, hv]
    have hval : fin.eval σF x = if X.rank < r then 1 else 0 := by
      simp only [fin, Expr.eval, zero_add]
      rw [sumN_eval r σF x X.rank hKn hhot (n + 1) le_rfl]
      by_cases h : X.rank < r
      · rw [if_pos ⟨by omega, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2), if_neg h]
    simp only [Circuit.accepts, hout, hval]
    by_cases h : X.rank < r <;> simp [h]

end CityToy

namespace CityToy

theorem rank_circuit' (F : Type) [Field F] [DecidableEq F] (m : ℕ) (κ : Type) [Fintype κ]
    [DecidableEq κ] (r : ℕ) :
    ∃ C : Circuit F (Fin m × κ), C.size ≤ 50 * (m + Fintype.card κ + 1) ^ 3 ∧
      ∀ X : Matrix (Fin m) κ F, C.accepts (fun p => X p.1 p.2) = decide (X.rank < r) :=
  rank_circuit'' F m κ r

end CityToy

open CityToy in
theorem solution (F : Type) [Field F] [DecidableEq F] (m : ℕ) (κ : Type) [Fintype κ]
    [DecidableEq κ] (r : ℕ) :
    ∃ C : Circuit F (Fin m × κ), C.size ≤ 50 * (m + Fintype.card κ + 1) ^ 3 ∧
      ∀ X : Matrix (Fin m) κ F, C.accepts (fun p => X p.1 p.2) = decide (X.rank < r) :=
  rank_circuit' F m κ r
