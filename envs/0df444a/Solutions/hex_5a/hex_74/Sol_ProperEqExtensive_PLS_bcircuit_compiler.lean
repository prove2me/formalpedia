-- Prove2me | solution 1 for ProperEqExtensive.PLS.bcircuit_compiler
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:44:26.47126+00:00
-- url     : https://prove2.me/submissions/2ac4f2c3-c66c-4c6e-9c71-dcd0c53d2b9d

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol
import Mathlib.Computability.TuringMachine.Computable
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace AMRangeAvoid.Characterization.Aux.COMP

open AMRangeAvoid.Characterization

structure LM where
  nq : ℕ
  K : ℕ
  A : ℕ
  D : ℕ
  q0 : Fin nq
  k0 : Fin K
  k1 : Fin K
  step : Fin nq → (Fin K → Fin D → Option (Fin A)) → Fin nq × (Fin K → ℕ) × (Fin K → List (Fin A))
  inSym : Bool → Fin A
  outBit : Fin A → Bool

namespace LM

variable (M : LM)

abbrev Cfg := Fin M.nq × (Fin M.K → List (Fin M.A))

abbrev View := Fin M.nq × (Fin M.K → Fin M.D → Option (Fin M.A))

def view (c : M.Cfg) : Fin M.K → Fin M.D → Option (Fin M.A) := fun k d => (c.2 k)[d.val]?

def next (c : M.Cfg) : M.Cfg :=
  let o := M.step c.1 (M.view c)
  (o.1, fun k => o.2.2 k ++ (c.2 k).drop (o.2.1 k))

def run (t : ℕ) (c : M.Cfg) : M.Cfg := M.next^[t] c

def init (b : Bits) : M.Cfg := (M.q0, fun k => if k = M.k0 then b.map M.inSym else [])

def outBits (ol : ℕ) (c : M.Cfg) : Bits :=
  List.ofFn fun i : Fin ol => (((c.2 M.k1)[i.val]?).map M.outBit).getD false

noncomputable def views : List M.View := Finset.univ.toList

end LM

def inst (tmpl : List (Bool ⊕ ℕ)) (x : Bits) : Bits :=
  tmpl.map fun s => match s with
    | .inl c => c
    | .inr j => x.getD j false

def tmplOf (s : Bits) (n : ℕ) : List (Bool ⊕ ℕ) :=
  (frame s ++ List.replicate n true ++ [false]).map Sum.inl ++ (List.range n).map Sum.inr

def symIdx {A : ℕ} : Option (Fin A) → ℕ
  | none => A
  | some a => a.val

def syms (A : ℕ) : List (Option (Fin A)) := (List.finRange A).map some ++ [none]

inductive CW (M : LM) where
  | ctrl (q : Fin M.nq)
  | cell (k : Fin M.K) (i : ℕ) (s : Option (Fin M.A))

variable (M : LM)

def cfgSize (H : ℕ) : ℕ := M.nq + M.K * H * (M.A + 1)

def cellOff (H : ℕ) (k : Fin M.K) (i : ℕ) (s : Option (Fin M.A)) : ℕ :=
  M.nq + (k.val * H + i) * (M.A + 1) + symIdx s

def cfgWires (H : ℕ) : List (CW M) :=
  (List.finRange M.nq).map CW.ctrl ++
    (List.finRange M.K).flatMap fun k =>
      (List.range H).flatMap fun i => (syms M.A).map (CW.cell k i)

inductive Src where
  | const (b : Bool)
  | old (o : ℕ)

def Src.res (n P : ℕ) : Src → ℕ
  | .const false => n
  | .const true => n + 1
  | .old o => P + o

def initGate (n : ℕ) (tmpl : List (Bool ⊕ ℕ)) : CW M → Gate
  | .ctrl q => .const (decide (q = M.q0))
  | .cell k i s =>
    if k = M.k0 then
      match tmpl[i]? with
      | none => .const (decide (s = none))
      | some (.inl c) => .const (decide (s = some (M.inSym c)))
      | some (.inr j) =>
        if j < n then
          (if s = some (M.inSym true) then
            (if s = some (M.inSym false) then .const true else .input j)
           else if s = some (M.inSym false) then .neg j else .const false)
        else .const (decide (s = some (M.inSym false)))
    else .const (decide (s = none))

def lits (H : ℕ) (v : M.View) : List Src :=
  Src.old v.1.val :: (List.finRange M.K).flatMap fun k => (List.finRange M.D).map fun d =>
    if d.val < H then Src.old (cellOff M H k d.val (v.2 k d)) else Src.const (decide (v.2 k d = none))

def lam : ℕ := 1 + M.K * M.D

def xsrc (H : ℕ) (v : M.View) : CW M → Src
  | .ctrl q => Src.const (decide ((M.step v.1 v.2).1 = q))
  | .cell k i s =>
    let o := M.step v.1 v.2
    let pu := o.2.2 k
    if h : i < pu.length then Src.const (decide (s = some pu[i]))
    else
      let j := i - pu.length + o.2.1 k
      if j < H then Src.old (cellOff M H k j s) else Src.const (decide (s = none))

noncomputable def blockSize (H : ℕ) : ℕ :=
  M.views.length * lam M + cfgSize M H * M.views.length * 2 + cfgSize M H

noncomputable def blockGates (n H t : ℕ) : List Gate :=
  let nv := M.views.length
  let C := cfgSize M H
  let S := blockSize M H
  let B := n + 2 + C + t * S
  let P := n + 2 + t * S
  let b2 := nv * lam M
  let ind := fun vi : ℕ => B + vi * lam M + lam M - 1
  let chainEnd := fun wi : ℕ => B + b2 + (wi * nv + nv - 1) * 2 + 1
  let part1 := M.views.zipIdx.flatMap fun ⟨v, vi⟩ =>
    (lits M H v).zipIdx.map fun ⟨l, r⟩ =>
      Gate.conj (if r = 0 then n + 1 else B + vi * lam M + r - 1) (l.res n P)
  let part2 := (cfgWires M H).zipIdx.flatMap fun ⟨w, wi⟩ =>
    M.views.zipIdx.flatMap fun ⟨v, vi⟩ =>
      [Gate.conj (ind vi) ((xsrc M H v w).res n P),
       Gate.disj (if vi = 0 then n else B + b2 + (wi * nv + vi - 1) * 2 + 1)
         (B + b2 + (wi * nv + vi) * 2)]
  let part3 := (List.range C).map fun wi => Gate.disj (chainEnd wi) (chainEnd wi)
  part1 ++ part2 ++ part3

noncomputable def outStart (n H T : ℕ) : ℕ := n + 2 + cfgSize M H + T * blockSize M H

noncomputable def outGates (n H T i : ℕ) : List Gate :=
  let O := outStart M n H T
  let P := n + 2 + T * blockSize M H
  (List.finRange M.A).flatMap fun a =>
    [Gate.conj (if i < H then P + cellOff M H M.k1 i (some a) else n) (if M.outBit a then n + 1 else n),
     Gate.disj (if a.val = 0 then n else O + (i * M.A + a.val - 1) * 2 + 1) (O + (i * M.A + a.val) * 2)]

noncomputable def gen (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) : Circuit where
  inputs := n
  gates := (List.range n).map Gate.input ++ [Gate.const false, Gate.const true] ++
    (cfgWires M H).map (initGate M n tmpl) ++
    (List.range T).flatMap (blockGates M n H) ++
    (List.range ol).flatMap (outGates M n H T)
  outputs := (List.range ol).map fun i => outStart M n H T + (i * M.A + M.A - 1) * 2 + 1

noncomputable def genBits (p : Polynomial ℕ) (c : ℕ) (b : Bits) : Bits :=
  match readFrames 3 b with
  | some ([s, u, v], []) =>
    let n := u.length
    let L := 2 * s.length + 2 * n + 2
    let T := p.eval L
    (gen M (L + c * T) T n v.length (tmplOf s n)).code
  | _ => []

end AMRangeAvoid.Characterization.Aux.COMP

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPF

open Turing

section Generic

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

inductive Pushes : TM2.Stmt Γ Λ σ → (k : K) → Γ k → Prop
  | here (k : K) (f : σ → Γ k) (q : TM2.Stmt Γ Λ σ) (v : σ) : Pushes (TM2.Stmt.push k f q) k (f v)
  | push (k : K) (f : σ → Γ k) (q : TM2.Stmt Γ Λ σ) (k' : K) (x : Γ k') :
      Pushes q k' x → Pushes (TM2.Stmt.push k f q) k' x
  | peek (k : K) (f : σ → Option (Γ k) → σ) (q : TM2.Stmt Γ Λ σ) (k' : K) (x : Γ k') :
      Pushes q k' x → Pushes (TM2.Stmt.peek k f q) k' x
  | pop (k : K) (f : σ → Option (Γ k) → σ) (q : TM2.Stmt Γ Λ σ) (k' : K) (x : Γ k') :
      Pushes q k' x → Pushes (TM2.Stmt.pop k f q) k' x
  | load (a : σ → σ) (q : TM2.Stmt Γ Λ σ) (k' : K) (x : Γ k') :
      Pushes q k' x → Pushes (TM2.Stmt.load a q) k' x
  | branchL (p : σ → Bool) (q₁ q₂ : TM2.Stmt Γ Λ σ) (k' : K) (x : Γ k') :
      Pushes q₁ k' x → Pushes (TM2.Stmt.branch p q₁ q₂) k' x
  | branchR (p : σ → Bool) (q₁ q₂ : TM2.Stmt Γ Λ σ) (k' : K) (x : Γ k') :
      Pushes q₂ k' x → Pushes (TM2.Stmt.branch p q₁ q₂) k' x

def ssize : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => ssize q + 1
  | .peek _ _ q => ssize q + 1
  | .pop _ _ q => ssize q + 1
  | .load _ q => ssize q + 1
  | .branch _ q₁ q₂ => ssize q₁ + ssize q₂ + 1
  | .goto _ => 1
  | .halt => 1

omit [DecidableEq K] in
theorem ssize_pos (q : TM2.Stmt Γ Λ σ) : 1 ≤ ssize q := by
  cases q <;> simp [ssize]

omit [DecidableEq K] in
theorem pushes_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) (k : K) : Set.Finite {x : Γ k | Pushes q k x} := by
  induction q with
  | push k0 f q ih =>
    by_cases h : k0 = k
    · subst h
      refine ((Set.finite_range f).union ih).subset ?_
      intro x hx
      cases hx with
      | here => exact Or.inl ⟨_, rfl⟩
      | push _ _ _ _ _ h => exact Or.inr h
    · refine ih.subset ?_
      intro x hx
      cases hx with
      | here => exact absurd rfl h
      | push _ _ _ _ _ h => exact h
  | peek k0 f q ih =>
    refine ih.subset ?_
    intro x hx; cases hx with | peek _ _ _ _ _ h => exact h
  | pop k0 f q ih =>
    refine ih.subset ?_
    intro x hx; cases hx with | pop _ _ _ _ _ h => exact h
  | load a q ih =>
    refine ih.subset ?_
    intro x hx; cases hx with | load _ _ _ _ h => exact h
  | branch p q₁ q₂ ih₁ ih₂ =>
    refine (ih₁.union ih₂).subset ?_
    intro x hx
    cases hx with
    | branchL _ _ _ _ _ h => exact Or.inl h
    | branchR _ _ _ _ _ h => exact Or.inr h
  | goto l => exact (Set.finite_empty).subset (fun x hx => by cases hx)
  | halt => exact (Set.finite_empty).subset (fun x hx => by cases hx)

theorem update_append (S T : ∀ k, List (Γ k)) (k : K) (a : List (Γ k)) :
    Function.update (fun k => S k ++ T k) k (a ++ T k) =
      fun k' => Function.update S k a k' ++ T k' := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem stepAux_append (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S T : ∀ k, List (Γ k)),
    (∀ k, ssize q ≤ (S k).length ∨ T k = []) →
    TM2.stepAux q v (fun k => S k ++ T k) =
      ⟨(TM2.stepAux q v S).l, (TM2.stepAux q v S).var,
        fun k => (TM2.stepAux q v S).stk k ++ T k⟩ := by
  induction q with
  | push k0 f q ih =>
    intro v S T hST
    simp only [TM2.stepAux]
    have e := update_append S T k0 (f v :: S k0)
    simp only [List.cons_append] at e
    rw [e]
    apply ih
    intro k
    rcases hST k with h | h
    · left
      by_cases hk : k = k0
      · subst hk; simp [ssize] at h ⊢; omega
      · simp [Function.update_of_ne hk]; simp [ssize] at h; omega
    · right; exact h
  | peek k0 f q ih =>
    intro v S T hST
    simp only [TM2.stepAux]
    have hh : (S k0 ++ T k0).head? = (S k0).head? := by
      rcases hST k0 with h | h
      · have : 0 < (S k0).length := by simp [ssize] at h; omega
        obtain ⟨a, l, hl⟩ := List.exists_cons_of_length_pos this
        rw [hl]; rfl
      · rw [h]; simp
    rw [hh]
    apply ih
    intro k
    rcases hST k with h | h
    · left; simp [ssize] at h; omega
    · right; exact h
  | pop k0 f q ih =>
    intro v S T hST
    simp only [TM2.stepAux]
    have hh : (S k0 ++ T k0).head? = (S k0).head? ∧
        (S k0 ++ T k0).tail = (S k0).tail ++ T k0 := by
      rcases hST k0 with h | h
      · have : 0 < (S k0).length := by simp [ssize] at h; omega
        obtain ⟨a, l, hl⟩ := List.exists_cons_of_length_pos this
        rw [hl]; simp
      · rw [h]; simp
    rw [hh.1, hh.2, update_append S T k0 (S k0).tail]
    apply ih
    intro k
    rcases hST k with h | h
    · left
      by_cases hk : k = k0
      · subst hk; simp [ssize] at h ⊢; omega
      · simp [Function.update_of_ne hk]; simp [ssize] at h; omega
    · right; exact h
  | load a q ih =>
    intro v S T hST
    simp only [TM2.stepAux]
    apply ih
    intro k
    rcases hST k with h | h
    · left; simp [ssize] at h; omega
    · right; exact h
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S T hST
    simp only [TM2.stepAux]
    cases p v
    · simp only [cond_false]
      apply ih₂
      intro k
      rcases hST k with h | h
      · left; simp [ssize] at h; omega
      · right; exact h
    · simp only [cond_true]
      apply ih₁
      intro k
      rcases hST k with h | h
      · left; simp [ssize] at h; omega
      · right; exact h
  | goto l => intro v S T _; rfl
  | halt => intro v S T _; rfl

theorem stepAux_syms (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)) (k : K) (x : Γ k),
    x ∈ (TM2.stepAux q v S).stk k → x ∈ S k ∨ Pushes q k x := by
  induction q with
  | push k0 f q ih =>
    intro v S k x hx
    simp only [TM2.stepAux] at hx
    rcases ih _ _ k x hx with h | h
    · by_cases hk : k = k0
      · subst hk
        simp at h
        rcases h with h | h
        · subst h; exact Or.inr (Pushes.here _ _ _ _)
        · exact Or.inl h
      · simp [Function.update_of_ne hk] at h; exact Or.inl h
    · exact Or.inr (Pushes.push _ _ _ _ _ h)
  | peek k0 f q ih =>
    intro v S k x hx
    simp only [TM2.stepAux] at hx
    rcases ih _ _ k x hx with h | h
    · exact Or.inl h
    · exact Or.inr (Pushes.peek _ _ _ _ _ h)
  | pop k0 f q ih =>
    intro v S k x hx
    simp only [TM2.stepAux] at hx
    rcases ih _ _ k x hx with h | h
    · by_cases hk : k = k0
      · subst hk
        simp at h
        exact Or.inl (List.mem_of_mem_tail h)
      · simp [Function.update_of_ne hk] at h; exact Or.inl h
    · exact Or.inr (Pushes.pop _ _ _ _ _ h)
  | load a q ih =>
    intro v S k x hx
    simp only [TM2.stepAux] at hx
    rcases ih _ _ k x hx with h | h
    · exact Or.inl h
    · exact Or.inr (Pushes.load _ _ _ _ h)
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S k x hx
    simp only [TM2.stepAux] at hx
    cases hp : p v <;> rw [hp] at hx
    · rcases ih₂ _ _ k x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Pushes.branchR _ _ _ _ _ h)
    · rcases ih₁ _ _ k x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Pushes.branchL _ _ _ _ _ h)
  | goto l => intro v S k x hx; exact Or.inl hx
  | halt => intro v S k x hx; exact Or.inl hx

theorem stepAux_length (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)) (k : K),
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + ssize q := by
  induction q with
  | push k0 f q ih =>
    intro v S k
    simp only [TM2.stepAux, ssize]
    refine (ih _ _ k).trans ?_
    by_cases hk : k = k0
    · subst hk; simp; omega
    · simp [Function.update_of_ne hk]
  | peek k0 f q ih =>
    intro v S k; simp only [TM2.stepAux, ssize]; have := ih (f v (S k0).head?) S k; omega
  | pop k0 f q ih =>
    intro v S k
    simp only [TM2.stepAux, ssize]
    refine (ih _ _ k).trans ?_
    by_cases hk : k = k0
    · subst hk; simp; omega
    · simp [Function.update_of_ne hk]
  | load a q ih =>
    intro v S k; simp only [TM2.stepAux, ssize]; have := ih (a v) S k; omega
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [TM2.stepAux, ssize]
    cases p v
    · have := ih₂ v S k; simp only [cond_false]; omega
    · have := ih₁ v S k; simp only [cond_true]; omega
  | goto l => intro v S k; simp [TM2.stepAux, ssize]
  | halt => intro v S k; simp [TM2.stepAux, ssize]

end Generic

theorem filterMap_range_getElem? {α : Type} (l : List α) (D : ℕ) :
    (List.range D).filterMap (fun d => l[d]?) = l.take D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_add_one]
    cases h : l[D]? <;> simp [h]

theorem filterMap_finRange_getElem? {α β : Type} (l : List α) (D : ℕ) (g : α → Option β)
    :
    (List.finRange D).filterMap (fun d => (l[d.val]?).bind g) = (l.take D).filterMap g := by
  have : (List.finRange D).filterMap (fun d => (l[d.val]?).bind g) =
      (List.range D).filterMap (fun d => (l[d]?).bind g) := by
    have hm : (List.finRange D).map Fin.val = List.range D :=
      List.ext_getElem (by simp) (by intro i h1 h2; simp)
    rw [← hm, List.filterMap_map]; rfl
  rw [this]
  have h2 : (List.range D).filterMap (fun d => (l[d]?).bind g) =
      ((List.range D).filterMap (fun d => l[d]?)).filterMap g := by
    rw [List.filterMap_filterMap]
  rw [h2, filterMap_range_getElem?]

end AMRangeAvoid.Characterization.Aux.COMP.COMPF

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPF

open Turing AMRangeAvoid.Characterization

attribute [local instance] Turing.FinTM2.kFin Turing.FinTM2.ΛFin Turing.FinTM2.σFin
  Turing.FinTM2.Γk₀Fin

section Constr

variable (tm : FinTM2)

def R (k : tm.K) : Set (tm.Γ k) := {x | tm.k₀ = k ∨ ∃ l, Pushes (tm.m l) k x}

theorem R_finite (k : tm.K) : (R tm k).Finite := by
  by_cases h : tm.k₀ = k
  · subst h; exact Set.toFinite _
  · refine (Set.finite_iUnion (fun l => pushes_finite (tm.m l) k)).subset ?_
    intro x hx
    rcases hx with hx | ⟨l, hl⟩
    · exact absurd hx h
    · exact Set.mem_iUnion.2 ⟨l, hl⟩

noncomputable def nA : ℕ := (∑ k, Nat.card (R tm k)) + 1

theorem card_le (k : tm.K) : Nat.card (R tm k) ≤ nA tm := by
  unfold nA
  have := Finset.single_le_sum (f := fun k => Nat.card (R tm k)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)
  omega

noncomputable def iota (k : tm.K) (x : R tm k) : Fin (nA tm) :=
  haveI := (R_finite tm k).to_subtype
  Fin.castLE (card_le tm k) (Finite.equivFin (R tm k) x)

theorem iota_injective (k : tm.K) : Function.Injective (iota tm k) := by
  intro x y h
  have := (R_finite tm k).to_subtype
  unfold iota at h
  exact (Finite.equivFin (R tm k)).injective (Fin.castLE_injective _ h)

theorem nA_pos : 0 < nA tm := by unfold nA; omega

open Classical in
noncomputable def enc (k : tm.K) (x : tm.Γ k) : Fin (nA tm) :=
  if h : x ∈ R tm k then iota tm k ⟨x, h⟩ else ⟨0, nA_pos tm⟩

open Classical in
noncomputable def dec (k : tm.K) (a : Fin (nA tm)) : Option (tm.Γ k) :=
  if h : ∃ x : R tm k, iota tm k x = a then some (Classical.choose h).1 else none

theorem dec_enc (k : tm.K) (x : tm.Γ k) (hx : x ∈ R tm k) : dec tm k (enc tm k x) = some x := by
  have he : enc tm k x = iota tm k ⟨x, hx⟩ := by unfold enc; rw [dif_pos hx]
  have hex : ∃ y : R tm k, iota tm k y = enc tm k x := ⟨⟨x, hx⟩, he.symm⟩
  unfold dec
  rw [dif_pos hex]
  have h1 := Classical.choose_spec hex
  have h2 := iota_injective tm k (h1.trans he)
  rw [h2]

noncomputable def eQ : Option tm.Λ × tm.σ ≃ Fin (Fintype.card (Option tm.Λ × tm.σ)) :=
  Fintype.equivFin _

noncomputable def eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin _

noncomputable def nD : ℕ := Finset.univ.sup (fun l => ssize (tm.m l))

theorem ssize_le (l : tm.Λ) : ssize (tm.m l) ≤ nD tm :=
  Finset.le_sup (f := fun l => ssize (tm.m l)) (Finset.mem_univ l)

noncomputable def decS (V : Fin (Fintype.card tm.K) → Fin (nD tm) → Option (Fin (nA tm))) :
    ∀ k : tm.K, List (tm.Γ k) :=
  fun k => (List.finRange (nD tm)).filterMap (fun d => (V (eK tm k) d).bind (dec tm k))

noncomputable def lstep (q : Fin (Fintype.card (Option tm.Λ × tm.σ)))
    (V : Fin (Fintype.card tm.K) → Fin (nD tm) → Option (Fin (nA tm))) :
    Fin (Fintype.card (Option tm.Λ × tm.σ)) × (Fin (Fintype.card tm.K) → ℕ) ×
      (Fin (Fintype.card tm.K) → List (Fin (nA tm))) :=
  match (eQ tm).symm q with
  | (none, _) => (q, fun _ => 0, fun _ => [])
  | (some lab, v) =>
    let r := TM2.stepAux (tm.m lab) v (decS tm V)
    ((eQ tm) (r.l, r.var), fun i => ((List.finRange (nD tm)).filterMap (V i)).length,
      fun i => (r.stk ((eK tm).symm i)).map (enc tm ((eK tm).symm i)))

variable (ia : tm.Γ tm.k₀ ≃ Bool) (oa : tm.Γ tm.k₁ ≃ Bool)

noncomputable def theLM : LM where
  nq := Fintype.card (Option tm.Λ × tm.σ)
  K := Fintype.card tm.K
  A := nA tm
  D := nD tm
  q0 := eQ tm (some tm.main, tm.initialState)
  k0 := eK tm tm.k₀
  k1 := eK tm tm.k₁
  step := lstep tm
  inSym := fun b => enc tm tm.k₀ (ia.symm b)
  outBit := fun a => match dec tm tm.k₁ a with
    | some x => oa x
    | none => false

noncomputable def encC (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : (theLM tm ia oa).Cfg :=
  (eQ tm (c.l, c.var), fun i => (c.stk ((eK tm).symm i)).map (enc tm ((eK tm).symm i)))

def Inv (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : Prop := ∀ k x, x ∈ c.stk k → x ∈ R tm k

noncomputable def stepF (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : TM2.Cfg tm.Γ tm.Λ tm.σ :=
  (TM2.step tm.m c).getD c

theorem inv_stepF (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (hc : Inv tm c) : Inv tm (stepF tm c) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simpa [stepF] using hc
  | some lab =>
    intro k x hx
    simp only [stepF, TM2.step, Option.getD_some] at hx
    rcases stepAux_syms (tm.m lab) v S k x hx with h | h
    · exact hc k x h
    · exact Or.inr ⟨lab, h⟩

theorem filterMap_finRange' {α : Type} (l : List α) (D : ℕ) :
    (List.finRange D).filterMap (fun d => l[d.val]?) = l.take D := by
  have := filterMap_finRange_getElem? l D some
  simpa using this

theorem drop_take_length {α : Type} (l : List α) (D : ℕ) : l.drop (l.take D).length = l.drop D := by
  rw [List.length_take]
  rcases le_total D l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le le_rfl]

theorem decS_eq (S : ∀ k, List (tm.Γ k)) (hc : ∀ k x, x ∈ S k → x ∈ R tm k) :
    decS tm (fun i d => ((S ((eK tm).symm i)).map (enc tm ((eK tm).symm i)))[d.val]?) =
      fun k => (S k).take (nD tm) := by
  funext k
  simp only [decS]
  suffices h : ∀ j (hj : j = k), (List.finRange (nD tm)).filterMap
      (fun d => (((S j).map (enc tm j))[d.val]?).bind (dec tm k)) = (S k).take (nD tm) from
    h _ (by simp)
  intro j hj; subst hj
  rw [filterMap_finRange_getElem?, ← List.map_take, List.filterMap_map]
  have : ∀ x ∈ (S j).take (nD tm), (dec tm j ∘ enc tm j) x = some x := by
    intro x hx
    exact dec_enc tm j x (hc j x (List.mem_of_mem_take hx))
  rw [List.filterMap_congr this, List.filterMap_some]

theorem map_app_drop {α β : Type} (f : α → β) (a b : List α) (n : ℕ) :
    a.map f ++ (b.map f).drop n = (a ++ b.drop n).map f := by
  rw [List.map_append, List.map_drop]

theorem lstep_some (lab : tm.Λ) (v : tm.σ)
    (V : Fin (Fintype.card tm.K) → Fin (nD tm) → Option (Fin (nA tm))) :
    lstep tm (eQ tm (some lab, v)) V =
      ((eQ tm) ((TM2.stepAux (tm.m lab) v (decS tm V)).l, (TM2.stepAux (tm.m lab) v (decS tm V)).var),
        fun i => ((List.finRange (nD tm)).filterMap (V i)).length,
        fun i => ((TM2.stepAux (tm.m lab) v (decS tm V)).stk ((eK tm).symm i)).map
          (enc tm ((eK tm).symm i))) := by
  simp only [lstep, Equiv.symm_apply_apply]

theorem next_encC (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (hc : Inv tm c) :
    (theLM tm ia oa).next (encC tm ia oa c) = encC tm ia oa (stepF tm c) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none =>
    simp only [LM.next, encC, theLM, lstep, stepF, TM2.step, Option.getD_none,
      Equiv.symm_apply_apply]
    rfl
  | some lab =>
    have hloc := stepAux_append (tm.m lab) v (fun k => (S k).take (nD tm))
      (fun k => (S k).drop (nD tm)) (by
        intro k
        rcases le_total (nD tm) (S k).length with h | h
        · left; rw [List.length_take, min_eq_left h]; exact ssize_le tm lab
        · right; exact List.drop_eq_nil_of_le h)
    simp only [List.take_append_drop] at hloc
    have e1 : (theLM tm ia oa).next (encC tm ia oa ⟨some lab, v, S⟩) =
        (let o := lstep tm (eQ tm (some lab, v))
            (fun i d => ((S ((eK tm).symm i)).map (enc tm ((eK tm).symm i)))[d.val]?)
         (o.1, fun i => o.2.2 i ++ ((S ((eK tm).symm i)).map (enc tm ((eK tm).symm i))).drop (o.2.1 i))) :=
      rfl
    rw [e1, lstep_some, decS_eq tm S hc]
    simp only [stepF, TM2.step, Option.getD_some, encC]
    rw [hloc]
    refine Prod.ext rfl ?_
    funext i
    simp only [filterMap_finRange', drop_take_length]
    exact map_app_drop _ _ _ _

theorem run_encC (t : ℕ) : ∀ c, Inv tm c →
    Inv tm ((stepF tm)^[t] c) ∧
      (theLM tm ia oa).run t (encC tm ia oa c) = encC tm ia oa ((stepF tm)^[t] c) := by
  induction t with
  | zero => intro c hc; exact ⟨hc, rfl⟩
  | succ t ih =>
    intro c hc
    obtain ⟨h1, h2⟩ := ih (stepF tm c) (inv_stepF tm c hc)
    refine ⟨by rw [Function.iterate_succ_apply]; exact h1, ?_⟩
    simp only [LM.run, Function.iterate_succ_apply] at h2 ⊢
    rw [next_encC tm ia oa c hc]
    exact h2

theorem length_stepF (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (k : tm.K) :
    ((stepF tm c).stk k).length ≤ (c.stk k).length + nD tm := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => simp [stepF]
  | some lab =>
    simp only [stepF, TM2.step, Option.getD_some]
    exact (stepAux_length _ v S k).trans (by have := ssize_le tm lab; simp; omega)

theorem iter_some : ∀ (n : ℕ) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ),
    (flip bind (TM2.step tm.m))^[n] (some c) = some c' → (stepF tm)^[n] c = c' := by
  intro n
  induction n with
  | zero => intro c c' h; simpa using h
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply] at h
    rw [Function.iterate_succ_apply]
    have hb : flip bind (TM2.step tm.m) (some c) = TM2.step tm.m c := rfl
    rw [hb] at h
    cases hs : TM2.step tm.m c with
    | none =>
      rw [hs] at h
      have : ∀ m : ℕ, (flip bind (TM2.step tm.m))^[m] (none : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) =
          none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [this] at h; cases h
    | some c1 =>
      rw [hs] at h
      have : stepF tm c = c1 := by simp [stepF, hs]
      rw [this]; exact ih c1 c' h

theorem init_stk (b : Bits) (i : Fin (Fintype.card tm.K)) :
    ((initList tm (b.map ia.invFun)).stk ((eK tm).symm i)).map (enc tm ((eK tm).symm i)) =
      if i = eK tm tm.k₀ then b.map (fun x => enc tm tm.k₀ (ia.symm x)) else [] := by
  have key : ∀ k : tm.K, (k = tm.k₀ → ((initList tm (b.map ia.invFun)).stk k).map (enc tm k) =
      b.map (fun x => enc tm tm.k₀ (ia.symm x))) ∧
      (k ≠ tm.k₀ → (initList tm (b.map ia.invFun)).stk k = []) := by
    intro k
    constructor
    · rintro rfl; simp [initList]
    · intro h; simp [initList, h]
  by_cases h : i = eK tm tm.k₀
  · rw [if_pos h]
    subst h
    exact (key _).1 (by simp)
  · rw [if_neg h, (key _).2 (by intro h'; apply h; rw [← h']; simp)]
    simp

theorem init_eq (b : Bits) :
    encC tm ia oa (initList tm (b.map ia.invFun)) = (theLM tm ia oa).init b := by
  refine Prod.ext rfl ?_
  funext i
  exact init_stk tm ia b i

theorem inv_init (b : Bits) : Inv tm (initList tm (b.map ia.invFun)) := by
  intro k x hx
  by_cases h : k = tm.k₀
  · exact Or.inl h.symm
  · simp [initList, h] at hx

theorem halt_stk (l : List (tm.Γ tm.k₁)) :
    ((haltList tm l).stk ((eK tm).symm (eK tm tm.k₁))).map (enc tm ((eK tm).symm (eK tm tm.k₁))) =
      l.map (enc tm tm.k₁) := by
  suffices h : ∀ j, j = tm.k₁ → ((haltList tm l).stk j).map (enc tm j) = l.map (enc tm tm.k₁) from
    h _ (by simp)
  rintro j rfl
  simp [haltList]

theorem getD_map_aux {β : Type} (out : Bits) (f : Bool → β) (g : β → Bool)
    (hfg : ∀ x ∈ out, g (f x) = x) (i : ℕ) :
    ((((out.map f))[i]?).map g).getD false = out.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hb : out[i]? with
  | none => simp
  | some x => simpa using hfg x (List.mem_of_getElem? hb)

theorem outBits_halt (out : Bits) (hI : Inv tm (haltList tm (out.map oa.invFun))) (ol : ℕ) :
    (theLM tm ia oa).outBits ol (encC tm ia oa (haltList tm (out.map oa.invFun))) =
      List.ofFn (fun i : Fin ol => out.getD i false) := by
  have hmem : ∀ x ∈ out, oa.symm x ∈ R tm tm.k₁ := by
    intro x hx
    apply hI tm.k₁
    simpa [haltList] using hx
  unfold LM.outBits
  congr 1
  funext i
  have e : (encC tm ia oa (haltList tm (out.map oa.invFun))).2 (theLM tm ia oa).k1 =
      out.map (enc tm tm.k₁ ∘ oa.invFun) := (halt_stk tm _).trans List.map_map
  rw [e]
  refine getD_map_aux out (enc tm tm.k₁ ∘ oa.invFun) (theLM tm ia oa).outBit ?_ i.val
  intro x hx
  show (match dec tm tm.k₁ (enc tm tm.k₁ (oa.invFun x)) with
      | some y => oa y
      | none => false) = x
  rw [show oa.invFun x = oa.symm x from rfl, dec_enc tm _ _ (hmem x hx)]
  simp

theorem length_iter (b : Bits) (t : ℕ) (k : tm.K) :
    (((stepF tm)^[t] (initList tm (b.map ia.invFun))).stk k).length ≤ b.length + nD tm * t := by
  induction t with
  | zero =>
    by_cases h : k = tm.k₀
    · subst h; simp [initList]
    · simp [initList, h]
  | succ t ih =>
    rw [show (stepF tm)^[t+1] (initList tm (b.map ia.invFun)) =
      stepF tm ((stepF tm)^[t] (initList tm (b.map ia.invFun))) from
      Function.iterate_succ_apply' _ _ _]
    have := length_stepF tm ((stepF tm)^[t] (initList tm (b.map ia.invFun))) k
    rw [Nat.mul_succ]; omega

theorem stepF_halt (l : List (tm.Γ tm.k₁)) : stepF tm (haltList tm l) = haltList tm l := by
  simp [stepF, haltList]

end Constr

end AMRangeAvoid.Characterization.Aux.COMP.COMPF

namespace AMRangeAvoid.Characterization.Aux.COMP

open AMRangeAvoid.Characterization

theorem fin_local (tm : Turing.FinTM2) (ia : tm.Γ tm.k₀ ≃ Bool) (oa : tm.Γ tm.k₁ ≃ Bool) :
    ∃ (M : LM) (c : ℕ), ∀ (b out : Bits) (m : ℕ),
      Turing.TM2OutputsInTime tm (b.map ia.invFun) (some (out.map oa.invFun)) m →
        (∀ t k, ((M.run t (M.init b)).2 k).length ≤ b.length + c * t) ∧
        (∀ t, m ≤ t → ∀ ol,
          M.outBits ol (M.run t (M.init b)) = List.ofFn (fun i : Fin ol => out.getD i false)) := by
  refine ⟨COMPF.theLM tm ia oa, COMPF.nD tm, ?_⟩
  intro b out m h
  have hrun : ∀ t, COMPF.Inv tm ((COMPF.stepF tm)^[t] (Turing.initList tm (b.map ia.invFun))) ∧
      (COMPF.theLM tm ia oa).run t ((COMPF.theLM tm ia oa).init b) =
        COMPF.encC tm ia oa ((COMPF.stepF tm)^[t] (Turing.initList tm (b.map ia.invFun))) := by
    intro t
    rw [← COMPF.init_eq tm ia oa b]
    exact COMPF.run_encC tm ia oa t _ (COMPF.inv_init tm ia b)
  constructor
  · intro t k
    rw [(hrun t).2]
    exact (List.length_map _).trans_le (COMPF.length_iter tm ia b t _)
  · intro t ht ol
    obtain ⟨⟨steps, hev⟩, hle⟩ := h
    have hs := COMPF.iter_some tm steps _ _ hev
    have hfix : ∀ j, (COMPF.stepF tm)^[j] (Turing.haltList tm (out.map oa.invFun)) =
        Turing.haltList tm (out.map oa.invFun) :=
      fun j => Function.iterate_fixed (COMPF.stepF_halt tm _) j
    have ht' : (COMPF.stepF tm)^[t] (Turing.initList tm (b.map ia.invFun)) =
        Turing.haltList tm (out.map oa.invFun) := by
      have hle' : steps ≤ m := hle
      have : t = (t - steps) + steps := by omega
      rw [this]
      exact (Function.iterate_add_apply (COMPF.stepF tm) (t - steps) steps _).trans
        ((congrArg _ hs).trans (hfix _))
    have hI := (hrun t).1
    rw [ht'] at hI
    rw [(hrun t).2, ht']
    exact COMPF.outBits_halt tm ia oa out hI ol

end AMRangeAvoid.Characterization.Aux.COMP

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPS

open AMRangeAvoid.Characterization

theorem fm_len {α β : Type} (l : List α) (f : α → List β) (S : ℕ)
    (h : ∀ a ∈ l, (f a).length = S) : (l.flatMap f).length = l.length * S := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]
    ring

theorem fm_bound {i r S L : ℕ} (hi : i < L) (hr : r < S) : i * S + r < L * S := by
  have : (i + 1) * S ≤ L * S := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul] at this; omega

theorem fm_get {α β : Type} (l : List α) (f : α → List β) (S : ℕ)
    (h : ∀ a ∈ l, (f a).length = S) (i r : ℕ) (hi : i < l.length) (hr : r < S) :
    (l.flatMap f)[i * S + r]'(by rw [fm_len l f S h]; exact fm_bound hi hr) =
      (f l[i])[r]'(by rw [h _ (List.getElem_mem _)]; exact hr) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha : (f a).length = S := h a (by simp)
    have hl : ∀ b ∈ l, (f b).length = S := fun b hb => h b (by simp [hb])
    simp only [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [ha]; exact hr)]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have e : (i + 1) * S + r = (f a).length + (i * S + r) := by rw [ha]; ring
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [e]; omega)]
      have : (i + 1) * S + r - (f a).length = i * S + r := by rw [e]; omega
      simp only [this]
      exact ih hl i hi'

theorem fm_forall {α β : Type} (l : List α) (f : α → List β) (S : ℕ)
    (h : ∀ a ∈ l, (f a).length = S) (Q : ℕ → β → Prop)
    (hQ : ∀ i (hi : i < l.length) r (hr : r < S),
      Q (i * S + r) ((f l[i])[r]'(by rw [h _ (List.getElem_mem _)]; exact hr))) :
    ∀ p (hp : p < (l.flatMap f).length), Q p ((l.flatMap f)[p]) := by
  intro p hp
  have hS : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · rw [fm_len l f S h, h0] at hp; simp at hp
    · exact h0
  have hlen := fm_len l f S h
  have hp' : p < l.length * S := hlen ▸ hp
  have hi : p / S < l.length := by
    rw [Nat.div_lt_iff_lt_mul hS]; exact hp'
  have hr : p % S < S := Nat.mod_lt _ hS
  have e : p = p / S * S + p % S := by rw [Nat.mul_comm]; exact (Nat.div_add_mod p S).symm
  have := hQ (p / S) hi (p % S) hr
  rw [← fm_get l f S h (p / S) (p % S) hi hr] at this
  convert this using 2

theorem get_app_r {α : Type} (l1 l2 : List α) (j : ℕ) (h : l1.length + j < (l1 ++ l2).length) :
    (l1 ++ l2)[l1.length + j]'h = l2[j]'(by simp at h; omega) := by
  rw [List.getElem_append_right (by omega)]
  simp

def vals (x : Bits) (gs : List Gate) : Bits := gs.foldl (fun vs g => vs ++ [g.eval x vs]) []

theorem vals_snoc (x : Bits) (gs : List Gate) (g : Gate) :
    vals x (gs ++ [g]) = vals x gs ++ [g.eval x (vals x gs)] := by
  simp [vals, List.foldl_append]

theorem vals_length (x : Bits) (gs : List Gate) : (vals x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => rw [vals_snoc]; simp [ih]

theorem vals_get (x : Bits) (gs : List Gate) (p : ℕ) (hp : p < gs.length) :
    (vals x gs).getD p false = gs[p].eval x ((vals x gs).take p) := by
  induction gs using List.reverseRecOn generalizing p with
  | nil => simp at hp
  | append_singleton gs g ih =>
    rw [vals_snoc]
    have hl := vals_length x gs
    simp only [List.length_append, List.length_singleton] at hp
    rcases Nat.lt_or_ge p gs.length with h1 | h1
    · rw [List.getD_append _ _ _ _ (by rw [hl]; exact h1), ih p h1,
        List.getElem_append_left h1, List.take_append_of_le_length (by rw [hl]; omega)]
    · have hpe : p = gs.length := by omega
      subst hpe
      rw [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self]
      simp only [List.getD_cons_zero]
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hl]), ← hl, List.take_length]

theorem getD_take_lt (V : Bits) (p j : ℕ) (h : j < p) : (V.take p).getD j false = V.getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, if_true]

theorem eval_take (x V : Bits) (g : Gate) (inp p : ℕ) (hv : g.valid inp p = true) :
    g.eval x (V.take p) = g.eval x V := by
  cases g with
  | const b => rfl
  | input i => rfl
  | neg i =>
    simp only [Gate.valid, decide_eq_true_eq] at hv
    simp only [Gate.eval, getD_take_lt V p i hv]
  | conj i j =>
    simp only [Gate.valid, decide_eq_true_eq] at hv
    simp only [Gate.eval, getD_take_lt V p i hv.1, getD_take_lt V p j hv.2]
  | disj i j =>
    simp only [Gate.valid, decide_eq_true_eq] at hv
    simp only [Gate.eval, getD_take_lt V p i hv.1, getD_take_lt V p j hv.2]

theorem vals_char (x : Bits) (gs : List Gate) (inp p : ℕ) (hp : p < gs.length)
    (hv : gs[p].valid inp p = true) :
    (vals x gs).getD p false = gs[p].eval x (vals x gs) := by
  rw [vals_get x gs p hp, eval_take x _ _ inp p hv]

theorem eval_eq (C : Circuit) (x : Bits) :
    C.eval x = C.outputs.map (fun j => (vals x C.gates).getD j false) := rfl

theorem zipIdx_all_iff {α : Type} (l : List α) (P : α → ℕ → Bool) :
    (l.zipIdx.all fun gi => P gi.1 gi.2) = true ↔ ∀ p (hp : p < l.length), P l[p] p = true := by
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    have := h (l[p], p) (by
      rw [List.mem_iff_getElem]
      exact ⟨p, by simpa using hp, by simp⟩)
    simpa using this
  · intro h gi hgi
    rw [List.mem_iff_getElem] at hgi
    obtain ⟨p, hp, rfl⟩ := hgi
    simp only [List.length_zipIdx] at hp
    simpa using h p hp

def AllAt {β : Type} (b : ℕ) (l : List β) (Q : ℕ → β → Prop) : Prop :=
  ∀ j g, l[j]? = some g → Q (b + j) g

theorem allAt_append {β : Type} (b : ℕ) (l1 l2 : List β) (Q : ℕ → β → Prop)
    (h1 : AllAt b l1 Q) (h2 : AllAt (b + l1.length) l2 Q) : AllAt b (l1 ++ l2) Q := by
  intro j g hj
  rcases Nat.lt_or_ge j l1.length with h | h
  · rw [List.getElem?_append_left h] at hj; exact h1 j g hj
  · rw [List.getElem?_append_right h] at hj
    have := h2 (j - l1.length) g hj
    rwa [show b + l1.length + (j - l1.length) = b + j by omega] at this

theorem allAt_map {α β : Type} (b : ℕ) (l : List α) (f : α → β) (Q : ℕ → β → Prop)
    (h : ∀ i (hi : i < l.length), Q (b + i) (f l[i])) : AllAt b (l.map f) Q := by
  intro j g hj
  rw [List.getElem?_map] at hj
  rcases hl : l[j]? with _ | a
  · rw [hl] at hj; simp at hj
  · rw [hl] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    subst hj
    rw [List.getElem?_eq_some_iff] at hl
    obtain ⟨hlt, rfl⟩ := hl
    exact h j hlt

theorem fm_get? {α β : Type} (l : List α) (f : α → List β) (S : ℕ)
    (h : ∀ a ∈ l, (f a).length = S) (i r : ℕ) (hi : i < l.length) (hr : r < S) :
    (l.flatMap f)[i * S + r]? = (f l[i])[r]? := by
  rw [List.getElem?_eq_getElem (by rw [fm_len l f S h]; exact fm_bound hi hr),
    List.getElem?_eq_getElem (by rw [h _ (List.getElem_mem _)]; exact hr), fm_get l f S h i r hi hr]

theorem allAt_flatMap {α β : Type} (b : ℕ) (l : List α) (f : α → List β) (S : ℕ)
    (hS : ∀ a ∈ l, (f a).length = S) (Q : ℕ → β → Prop)
    (h : ∀ i (hi : i < l.length), AllAt (b + i * S) (f l[i]) Q) : AllAt b (l.flatMap f) Q := by
  intro j g hj
  have hjl : j < (l.flatMap f).length := by
    rcases Nat.lt_or_ge j (l.flatMap f).length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hj; simp at hj
  have hS0 : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · rw [fm_len l f S hS, h0] at hjl; simp at hjl
    · exact h0
  have hp' : j < l.length * S := fm_len l f S hS ▸ hjl
  have hi : j / S < l.length := by rw [Nat.div_lt_iff_lt_mul hS0]; exact hp'
  have hr : j % S < S := Nat.mod_lt _ hS0
  have e : j = j / S * S + j % S := by rw [Nat.mul_comm]; exact (Nat.div_add_mod j S).symm
  rw [e, fm_get? l f S hS _ _ hi hr] at hj
  have := h _ hi _ g hj
  rwa [Nat.add_assoc, ← e] at this

theorem allAt_pair {β : Type} (b : ℕ) (g1 g2 : β) (Q : ℕ → β → Prop)
    (h1 : Q b g1) (h2 : Q (b + 1) g2) : AllAt b [g1, g2] Q := by
  intro j g hj
  match j, hj with
  | 0, hj => simp at hj; subst hj; simpa using h1
  | 1, hj => simp at hj; subst hj; exact h2
  | k + 2, hj => simp at hj

theorem getElem?_zipIdx' {α : Type} (l : List α) (i : ℕ) (hi : i < l.zipIdx.length) :
    l.zipIdx[i] = (l[i]'(by simpa using hi), i) := by
  simp [List.getElem_zipIdx]

end AMRangeAvoid.Characterization.Aux.COMP.COMPS

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPS

open AMRangeAvoid.Characterization

theorem allAt_left {β : Type} {b : ℕ} {l1 l2 : List β} {Q : ℕ → β → Prop}
    (h : AllAt b (l1 ++ l2) Q) : AllAt b l1 Q := by
  intro j g hj
  have hj' : j < l1.length := by
    rcases Nat.lt_or_ge j l1.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hj; simp at hj
  exact h j g (by rw [List.getElem?_append_left hj']; exact hj)

theorem allAt_right {β : Type} {b : ℕ} {l1 l2 : List β} {Q : ℕ → β → Prop} {L : ℕ}
    (hL : l1.length = L) (h : AllAt b (l1 ++ l2) Q) : AllAt (b + L) l2 Q := by
  intro j g hj
  have := h (L + j) g (by rw [List.getElem?_append_right (by omega)]; subst hL; simpa using hj)
  rwa [← Nat.add_assoc] at this

theorem allAt_append' {β : Type} {b : ℕ} {l1 l2 : List β} {Q : ℕ → β → Prop} {L : ℕ}
    (hL : l1.length = L) (h1 : AllAt b l1 Q) (h2 : AllAt (b + L) l2 Q) : AllAt b (l1 ++ l2) Q :=
  allAt_append b l1 l2 Q h1 (hL ▸ h2)

theorem allAt_fm {α β : Type} {b : ℕ} {l : List α} {f : α → List β} {S : ℕ}
    (hS : ∀ a ∈ l, (f a).length = S) {Q : ℕ → β → Prop}
    (h : AllAt b (l.flatMap f) Q) (i : ℕ) (hi : i < l.length) : AllAt (b + i * S) (f l[i]) Q := by
  intro r g hr
  have hrS : r < S := by
    rcases Nat.lt_or_ge r S with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none (by rw [hS _ (List.getElem_mem _)]; exact h')] at hr; simp at hr
  have := h (i * S + r) g (by rw [fm_get? l f S hS i r hi hrS]; exact hr)
  rwa [← Nat.add_assoc] at this

theorem allAt_mapGet {α β : Type} {b : ℕ} {l : List α} {f : α → β} {Q : ℕ → β → Prop}
    (h : AllAt b (l.map f) Q) (i : ℕ) (hi : i < l.length) : Q (b + i) (f l[i]) :=
  h i _ (by rw [List.getElem?_map, List.getElem?_eq_getElem hi]; rfl)

theorem allAt_pairGet {β : Type} {b : ℕ} {g1 g2 : β} {Q : ℕ → β → Prop}
    (h : AllAt b [g1, g2] Q) : Q b g1 ∧ Q (b + 1) g2 :=
  ⟨by simpa using h 0 g1 rfl, h 1 g2 rfl⟩

theorem allAt_shift {β : Type} {b b' : ℕ} {l : List β} {Q : ℕ → β → Prop} (e : b = b')
    (h : AllAt b l Q) : AllAt b' l Q := e ▸ h

variable (M : LM)

theorem syms_length (A : ℕ) : (syms A).length = A + 1 := by simp [syms]

theorem syms_get (A : ℕ) (s : Option (Fin A)) : (syms A)[symIdx s]? = some s := by
  cases s with
  | none =>
    simp only [syms, symIdx]
    rw [List.getElem?_append_right (by simp)]
    simp
  | some a =>
    simp only [syms, symIdx]
    rw [List.getElem?_append_left (by simp)]
    simp

theorem cfgWires_length (H : ℕ) : (cfgWires M H).length = cfgSize M H := by
  unfold cfgWires cfgSize
  rw [List.length_append, List.length_map, List.length_finRange,
    fm_len _ _ (H * (M.A + 1))]
  · simp; ring
  · intro k _
    rw [fm_len _ _ (M.A + 1)]
    · simp
    · intro i _; simp [syms_length]

theorem cfgWires_ctrl (H : ℕ) (q : Fin M.nq) : (cfgWires M H)[q.val]? = some (CW.ctrl q) := by
  unfold cfgWires
  rw [List.getElem?_append_left (by simp)]
  simp

theorem cfgWires_cell (H : ℕ) (k : Fin M.K) (i : ℕ) (hi : i < H) (s : Option (Fin M.A)) :
    (cfgWires M H)[cellOff M H k i s]? = some (CW.cell k i s) := by
  unfold cfgWires cellOff
  have hs : symIdx s < M.A + 1 := by cases s <;> simp [symIdx]
  have e : M.nq + (k.val * H + i) * (M.A + 1) + symIdx s =
      ((List.finRange M.nq).map CW.ctrl).length +
        (k.val * (H * (M.A + 1)) + (i * (M.A + 1) + symIdx s)) := by simp; ring
  rw [e, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left]
  have hr : i * (M.A + 1) + symIdx s < H * (M.A + 1) := by
    have : (i + 1) * (M.A + 1) ≤ H * (M.A + 1) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul] at this; omega
  rw [fm_get? _ _ (H * (M.A + 1)) _ k.val _ (by simp) hr]
  · simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
    rw [fm_get? _ _ (M.A + 1) _ i _ (by simp; exact hi) hs]
    · simp only [List.getElem_range]
      rw [List.getElem?_map, syms_get]; rfl
    · intro j _; simp [syms_length]
  · intro k' _
    rw [fm_len _ _ (M.A + 1)]
    · simp
    · intro j _; simp [syms_length]

theorem mem_cfgWires (H : ℕ) (w : CW M) (hw : w ∈ cfgWires M H) :
    (∃ q, w = CW.ctrl q) ∨ (∃ k i s, w = CW.cell k i s ∧ i < H) := by
  unfold cfgWires at hw
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hw
  rcases hw with ⟨q, _, rfl⟩ | ⟨k, _, i, hi, s, _, rfl⟩
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr ⟨k, i, s, rfl, hi⟩

theorem cellOff_lt (H : ℕ) (k : Fin M.K) (i : ℕ) (hi : i < H) (s : Option (Fin M.A)) :
    cellOff M H k i s < cfgSize M H := by
  unfold cellOff cfgSize
  have hs : symIdx s ≤ M.A := by cases s <;> simp [symIdx]
  have h1 : k.val * H + i + 1 ≤ M.K * H := by
    have : (k.val + 1) * H ≤ M.K * H := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.add_mul] at this; omega
  have h2 : (k.val * H + i + 1) * (M.A + 1) ≤ M.K * H * (M.A + 1) := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul] at h2; omega

theorem lits_length (H : ℕ) (v : M.View) : (lits M H v).length = lam M := by
  unfold lits lam
  rw [List.length_cons, fm_len _ _ M.D]
  · simp; ring
  · intro k _; simp

theorem views_pos : 0 < M.views.length := by
  unfold LM.views
  rw [Finset.length_toList, Finset.card_univ]
  exact Fintype.card_pos_iff.mpr ⟨(M.q0, fun _ _ => none)⟩

theorem mem_views (v : M.View) : v ∈ M.views := by
  unfold LM.views; simp

theorem A_pos : 0 < M.A := Fin.pos (M.inSym true)

theorem lam_pos : 0 < lam M := by unfold lam; omega

noncomputable def part1 (n H t : ℕ) : List Gate :=
  M.views.zipIdx.flatMap fun ⟨v, vi⟩ =>
    (lits M H v).zipIdx.map fun ⟨l, r⟩ =>
      Gate.conj (if r = 0 then n + 1 else (n + 2 + cfgSize M H + t * blockSize M H) + vi * lam M + r - 1)
        (l.res n (n + 2 + t * blockSize M H))

noncomputable def part2 (n H t : ℕ) : List Gate :=
  (cfgWires M H).zipIdx.flatMap fun ⟨w, wi⟩ =>
    M.views.zipIdx.flatMap fun ⟨v, vi⟩ =>
      [Gate.conj ((n + 2 + cfgSize M H + t * blockSize M H) + vi * lam M + lam M - 1)
          ((xsrc M H v w).res n (n + 2 + t * blockSize M H)),
       Gate.disj (if vi = 0 then n else (n + 2 + cfgSize M H + t * blockSize M H) +
            M.views.length * lam M + (wi * M.views.length + vi - 1) * 2 + 1)
         ((n + 2 + cfgSize M H + t * blockSize M H) + M.views.length * lam M +
            (wi * M.views.length + vi) * 2)]

noncomputable def chainEnd (n H t wi : ℕ) : ℕ :=
  (n + 2 + cfgSize M H + t * blockSize M H) + M.views.length * lam M +
    (wi * M.views.length + M.views.length - 1) * 2 + 1

noncomputable def part3 (n H t : ℕ) : List Gate :=
  (List.range (cfgSize M H)).map fun wi => Gate.disj (chainEnd M n H t wi) (chainEnd M n H t wi)

theorem blockGates_eq (n H t : ℕ) : blockGates M n H t = part1 M n H t ++ part2 M n H t ++ part3 M n H t :=
  rfl

theorem part1_length (n H t : ℕ) : (part1 M n H t).length = M.views.length * lam M := by
  unfold part1
  rw [fm_len _ _ (lam M), List.length_zipIdx]
  rintro ⟨v, vi⟩ _
  simp [lits_length]

theorem part2_length (n H t : ℕ) : (part2 M n H t).length = cfgSize M H * (M.views.length * 2) := by
  unfold part2
  rw [fm_len _ _ (M.views.length * 2), List.length_zipIdx, cfgWires_length]
  rintro ⟨w, wi⟩ _
  simp only
  rw [fm_len _ _ 2]
  · simp
  · rintro ⟨v, vi⟩ _; simp

theorem blockGates_length (n H t : ℕ) : (blockGates M n H t).length = blockSize M H := by
  rw [blockGates_eq, List.length_append, List.length_append, part1_length, part2_length]
  simp [part3, blockSize]; ring

theorem outGates_length (n H T i : ℕ) : (outGates M n H T i).length = M.A * 2 := by
  unfold outGates
  rw [fm_len _ _ 2]
  · simp
  · intro a _; simp

theorem gen_gates (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) :
    (gen M H T n ol tmpl).gates = (List.range n).map Gate.input ++ [Gate.const false, Gate.const true] ++
      (cfgWires M H).map (initGate M n tmpl) ++
      (List.range T).flatMap (blockGates M n H) ++
      (List.range ol).flatMap (outGates M n H T) := rfl

structure GenDesc (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) (Q : ℕ → Gate → Prop) : Prop where
  inp : ∀ i < n, Q i (Gate.input i)
  cf : Q n (Gate.const false)
  ct : Q (n + 1) (Gate.const true)
  init : ∀ wi (h : wi < (cfgWires M H).length), Q (n + 2 + wi) (initGate M n tmpl (cfgWires M H)[wi])
  p1 : ∀ t < T, ∀ vi (hvi : vi < M.views.length), ∀ r (hr : r < (lits M H M.views[vi]).length),
    Q (n + 2 + cfgSize M H + t * blockSize M H + vi * lam M + r)
      (Gate.conj (if r = 0 then n + 1 else (n + 2 + cfgSize M H + t * blockSize M H) + vi * lam M + r - 1)
        ((lits M H M.views[vi])[r].res n (n + 2 + t * blockSize M H)))
  p2a : ∀ t < T, ∀ wi (hwi : wi < (cfgWires M H).length), ∀ vi (hvi : vi < M.views.length),
    Q (n + 2 + cfgSize M H + t * blockSize M H + M.views.length * lam M + (wi * M.views.length + vi) * 2)
      (Gate.conj ((n + 2 + cfgSize M H + t * blockSize M H) + vi * lam M + lam M - 1)
          ((xsrc M H M.views[vi] (cfgWires M H)[wi]).res n (n + 2 + t * blockSize M H)))
  p2b : ∀ t < T, ∀ wi < (cfgWires M H).length, ∀ vi < M.views.length,
    Q (n + 2 + cfgSize M H + t * blockSize M H + M.views.length * lam M + (wi * M.views.length + vi) * 2 + 1)
      (Gate.disj (if vi = 0 then n else (n + 2 + cfgSize M H + t * blockSize M H) +
            M.views.length * lam M + (wi * M.views.length + vi - 1) * 2 + 1)
         ((n + 2 + cfgSize M H + t * blockSize M H) + M.views.length * lam M +
            (wi * M.views.length + vi) * 2))
  p3 : ∀ t < T, ∀ wi < cfgSize M H,
    Q (n + 2 + (t + 1) * blockSize M H + wi) (Gate.disj (chainEnd M n H t wi) (chainEnd M n H t wi))
  outA : ∀ i < ol, ∀ a : Fin M.A,
    Q (outStart M n H T + (i * M.A + a.val) * 2)
      (Gate.conj (if i < H then n + 2 + T * blockSize M H + cellOff M H M.k1 i (some a) else n)
        (if M.outBit a then n + 1 else n))
  outB : ∀ i < ol, ∀ a : Fin M.A,
    Q (outStart M n H T + (i * M.A + a.val) * 2 + 1)
      (Gate.disj (if a.val = 0 then n else outStart M n H T + (i * M.A + a.val - 1) * 2 + 1)
        (outStart M n H T + (i * M.A + a.val) * 2))

end AMRangeAvoid.Characterization.Aux.COMP.COMPS

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPS

open AMRangeAvoid.Characterization

variable (M : LM)

theorem desc_of_allAt (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) (Q : ℕ → Gate → Prop)
    (h : AllAt 0 (gen M H T n ol tmpl).gates Q) : GenDesc M H T n ol tmpl Q := by
  rw [gen_gates] at h
  have hA4 := allAt_right (L := n + 2 + cfgSize M H + T * blockSize M H)
    (by simp [cfgWires_length, fm_len _ _ (blockSize M H) (fun t _ => blockGates_length M n H t)]; ring) h
  have hX4 := allAt_left h
  have hA3 := allAt_right (L := n + 2 + cfgSize M H) (by simp [cfgWires_length]; ring) hX4
  have hX3 := allAt_left hX4
  have hA2 := allAt_right (L := n + 2) (by simp) hX3
  have hX2 := allAt_left hX3
  have hA1 := allAt_right (L := n) (by simp) hX2
  have hA0 := allAt_left hX2
  simp only [Nat.zero_add] at hA4 hA3 hA2 hA1 hA0
  have hblk : ∀ t < T, AllAt (n + 2 + cfgSize M H + t * blockSize M H) (blockGates M n H t) Q := by
    intro t ht
    have := allAt_fm (S := blockSize M H) (fun t _ => blockGates_length M n H t) hA3 t (by simpa using ht)
    simpa using this
  have hp1 : ∀ t < T, AllAt (n + 2 + cfgSize M H + t * blockSize M H) (part1 M n H t) Q := fun t ht => by
    have := hblk t ht; rw [blockGates_eq] at this; exact allAt_left (allAt_left this)
  have hp2 : ∀ t < T, AllAt (n + 2 + cfgSize M H + t * blockSize M H + M.views.length * lam M)
      (part2 M n H t) Q := fun t ht => by
    have := hblk t ht; rw [blockGates_eq] at this
    exact allAt_right (part1_length M n H t) (allAt_left this)
  have hp3 : ∀ t < T, AllAt (n + 2 + cfgSize M H + t * blockSize M H + M.views.length * lam M +
      cfgSize M H * (M.views.length * 2)) (part3 M n H t) Q := fun t ht => by
    have := hblk t ht; rw [blockGates_eq] at this
    exact allAt_shift (by ring) (allAt_right (L := M.views.length * lam M + cfgSize M H * (M.views.length * 2))
      (by rw [List.length_append, part1_length, part2_length]) this)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := allAt_mapGet hA0 i (by simpa using hi)
    simpa using this
  · have := (allAt_pairGet hA1).1; exact this
  · exact (allAt_pairGet hA1).2
  · intro wi hwi
    exact allAt_mapGet hA2 wi (by simpa using hwi)
  · intro t ht vi hvi r hr
    have h1 := allAt_fm (S := lam M) (by rintro ⟨v, vi⟩ _; simp [lits_length]) (hp1 t ht) vi
      (by simpa using hvi)
    simp only [List.getElem_zipIdx, Nat.zero_add] at h1
    have h2 := allAt_mapGet h1 r (by simpa using hr)
    simp only [List.getElem_zipIdx, Nat.zero_add] at h2
    exact h2
  · intro t ht wi hwi vi hvi
    have h1 := allAt_fm (S := M.views.length * 2)
      (by rintro ⟨w, wi⟩ _; simp only; rw [fm_len _ _ 2]; · simp
          · rintro ⟨v, vi⟩ _; simp) (hp2 t ht) wi (by simpa using hwi)
    simp only [List.getElem_zipIdx, Nat.zero_add] at h1
    have h2 := allAt_fm (S := 2) (by rintro ⟨v, vi⟩ _; simp) h1 vi (by simpa using hvi)
    simp only [List.getElem_zipIdx, Nat.zero_add] at h2
    have h3 := (allAt_pairGet h2).1
    convert h3 using 1; ring
  · intro t ht wi hwi vi hvi
    have h1 := allAt_fm (S := M.views.length * 2)
      (by rintro ⟨w, wi⟩ _; simp only; rw [fm_len _ _ 2]; · simp
          · rintro ⟨v, vi⟩ _; simp) (hp2 t ht) wi (by simpa using hwi)
    simp only [List.getElem_zipIdx, Nat.zero_add] at h1
    have h2 := allAt_fm (S := 2) (by rintro ⟨v, vi⟩ _; simp) h1 vi (by simpa using hvi)
    simp only [List.getElem_zipIdx, Nat.zero_add] at h2
    have h3 := (allAt_pairGet h2).2
    convert h3 using 1; ring
  · intro t ht wi hwi
    have h1 := allAt_mapGet (hp3 t ht) wi (by simpa using hwi)
    simp only [List.getElem_range] at h1
    convert h1 using 2
    simp only [blockSize]; ring
  · intro i hi a
    have h1 := allAt_fm (S := M.A * 2) (fun i _ => outGates_length M n H T i) hA4 i (by simpa using hi)
    simp only [List.getElem_range] at h1
    unfold outGates at h1
    have h2 := allAt_fm (S := 2) (by intro a _; simp) h1 a.val (by simp)
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h2
    have h3 := (allAt_pairGet h2).1
    convert h3 using 1
    simp only [outStart]; ring
  · intro i hi a
    have h1 := allAt_fm (S := M.A * 2) (fun i _ => outGates_length M n H T i) hA4 i (by simpa using hi)
    simp only [List.getElem_range] at h1
    unfold outGates at h1
    have h2 := allAt_fm (S := 2) (by intro a _; simp) h1 a.val (by simp)
    simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h2
    have h3 := (allAt_pairGet h2).2
    convert h3 using 1
    simp only [outStart]; ring

theorem allAt_of_desc (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) (Q : ℕ → Gate → Prop)
    (d : GenDesc M H T n ol tmpl Q) : AllAt 0 (gen M H T n ol tmpl).gates Q := by
  rw [gen_gates]
  refine allAt_append' (L := n + 2 + cfgSize M H + T * blockSize M H)
    (by simp [cfgWires_length, fm_len _ _ (blockSize M H) (fun t _ => blockGates_length M n H t)]; ring) ?_ ?_
  · refine allAt_append' (L := n + 2 + cfgSize M H) (by simp [cfgWires_length]; ring) ?_ ?_
    · refine allAt_append' (L := n + 2) (by simp) ?_ ?_
      · refine allAt_append' (L := n) (by simp) ?_ ?_
        · refine allAt_map _ _ _ _ (fun i hi => ?_)
          simpa using d.inp i (by simpa using hi)
        · refine allAt_pair _ _ _ _ ?_ ?_
          · simpa using d.cf
          · simpa using d.ct
      · refine allAt_map _ _ _ _ (fun i hi => ?_)
        simpa [Nat.add_comm] using d.init i hi
    · refine allAt_flatMap _ _ _ (blockSize M H) (fun t _ => blockGates_length M n H t) _ (fun t ht => ?_)
      simp only [List.getElem_range, Nat.zero_add]
      have ht' : t < T := by simpa using ht
      rw [blockGates_eq]
      refine allAt_append' (L := M.views.length * lam M + cfgSize M H * (M.views.length * 2))
        (by rw [List.length_append, part1_length, part2_length]) ?_ ?_
      · refine allAt_append' (part1_length M n H t) ?_ ?_
        · refine allAt_flatMap _ _ _ (lam M) (by rintro ⟨v, vi⟩ _; simp [lits_length]) _ (fun vi hvi => ?_)
          simp only [List.getElem_zipIdx, Nat.zero_add]
          refine allAt_map _ _ _ _ (fun r hr => ?_)
          simp only [List.getElem_zipIdx, Nat.zero_add]
          exact d.p1 t ht' vi (by simpa using hvi) r (by simpa using hr)
        · refine allAt_flatMap _ _ _ (M.views.length * 2)
            (by rintro ⟨w, wi⟩ _; simp only; rw [fm_len _ _ 2]; · simp
                · rintro ⟨v, vi⟩ _; simp) _ (fun wi hwi => ?_)
          simp only [List.getElem_zipIdx, Nat.zero_add]
          refine allAt_flatMap _ _ _ 2 (by rintro ⟨v, vi⟩ _; simp) _ (fun vi hvi => ?_)
          simp only [List.getElem_zipIdx, Nat.zero_add]
          refine allAt_pair _ _ _ _ ?_ ?_
          · convert d.p2a t ht' wi (by simpa using hwi) vi (by simpa using hvi) using 1; ring
          · convert d.p2b t ht' wi (by simpa using hwi) vi (by simpa using hvi) using 1; ring
      · refine allAt_map _ _ _ _ (fun wi hwi => ?_)
        simp only [List.getElem_range]
        convert d.p3 t ht' wi (by simpa using hwi) using 1
        simp only [blockSize]; ring
  · refine allAt_flatMap _ _ _ (M.A * 2) (fun i _ => outGates_length M n H T i) _ (fun i hi => ?_)
    simp only [List.getElem_range, Nat.zero_add]
    have hi' : i < ol := by simpa using hi
    unfold outGates
    refine allAt_flatMap _ _ _ 2 (by intro a _; simp) _ (fun a ha => ?_)
    simp only [List.getElem_finRange, Fin.cast_mk]
    refine allAt_pair _ _ _ _ ?_ ?_
    · convert d.outA i hi' ⟨a, by simpa using ha⟩ using 1
      simp only [outStart]; ring
    · convert d.outB i hi' ⟨a, by simpa using ha⟩ using 1
      simp only [outStart]; ring

end AMRangeAvoid.Characterization.Aux.COMP.COMPS

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPS

open AMRangeAvoid.Characterization

variable (M : LM)

def SrcOK (C : ℕ) : Src → Prop
  | .const _ => True
  | .old o => o < C

theorem res_lt (C n P : ℕ) (src : Src) (h : SrcOK C src) (hP : n + 2 ≤ P) : src.res n P < P + C := by
  cases src with
  | const b => cases b <;> simp [Src.res] <;> omega
  | old o => simp only [SrcOK] at h; simp [Src.res]; omega

theorem lits_ok (H : ℕ) (v : M.View) : ∀ l ∈ lits M H v, SrcOK (cfgSize M H) l := by
  intro l hl
  unfold lits at hl
  simp only [List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hl
  rcases hl with rfl | ⟨k, d, rfl⟩
  · simp only [SrcOK]; unfold cfgSize; have := v.1.isLt; omega
  · split
    · exact cellOff_lt M H k _ (by assumption) _
    · trivial

theorem xsrc_ok (H : ℕ) (v : M.View) (w : CW M) : SrcOK (cfgSize M H) (xsrc M H v w) := by
  cases w with
  | ctrl q => trivial
  | cell k i s =>
    simp only [xsrc]
    split
    · trivial
    · split
      · exact cellOff_lt M H k _ (by assumption) _
      · trivial

theorem initGate_valid (n : ℕ) (tmpl : List (Bool ⊕ ℕ)) (w : CW M) (p : ℕ) (hp : n + 2 ≤ p) :
    (initGate M n tmpl w).valid n p = true := by
  cases w with
  | ctrl q => rfl
  | cell k i s =>
    simp only [initGate]
    split
    · split
      · rfl
      · rfl
      · split
        · split
          · split
            · rfl
            · simp [Gate.valid]; assumption
          · split
            · simp [Gate.valid]; omega
            · rfl
        · rfl
    · rfl

theorem gen_valid (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) :
    AllAt 0 (gen M H T n ol tmpl).gates (fun p g => g.valid n p = true) := by
  have hnv := views_pos M
  have hlam := lam_pos M
  apply allAt_of_desc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; simp [Gate.valid, hi]
  · rfl
  · rfl
  · intro wi _; exact initGate_valid M n tmpl _ _ (by omega)
  · intro t _ vi hvi r hr
    have h1 := res_lt (cfgSize M H) n (n + 2 + t * blockSize M H) _
      (lits_ok M H _ _ (List.getElem_mem hr)) (by omega)
    simp only [Gate.valid]; try refine decide_eq_true ?_
    constructor
    · split <;> omega
    · omega
  · intro t _ wi hwi vi hvi
    have h1 := res_lt (cfgSize M H) n (n + 2 + t * blockSize M H) (xsrc M H M.views[vi] (cfgWires M H)[wi])
      (xsrc_ok M H _ _) (by omega)
    have h2 : (vi + 1) * lam M ≤ M.views.length * lam M := Nat.mul_le_mul_right _ hvi
    rw [Nat.add_mul] at h2
    simp only [Gate.valid]; try refine decide_eq_true ?_
    constructor <;> omega
  · intro t _ wi _ vi _
    simp only [Gate.valid]; try refine decide_eq_true ?_
    constructor
    · split
      · omega
      · rename_i h; have : 1 ≤ vi := Nat.pos_of_ne_zero h
        have : wi * M.views.length + vi - 1 < wi * M.views.length + vi := by omega
        omega
    · omega
  · intro t _ wi hwi
    have h2 : (wi + 1) * M.views.length ≤ cfgSize M H * M.views.length :=
      Nat.mul_le_mul_right _ hwi
    rw [Nat.add_mul] at h2
    have e : (t + 1) * blockSize M H = t * blockSize M H + blockSize M H := Nat.succ_mul _ _
    have hS : blockSize M H = M.views.length * lam M + cfgSize M H * M.views.length * 2 + cfgSize M H := rfl
    simp only [Gate.valid, chainEnd]; try refine decide_eq_true ?_
    rw [e]
    constructor <;> omega
  · intro i _ a
    simp only [Gate.valid, outStart]; try refine decide_eq_true ?_
    constructor
    · split
      · have := cellOff_lt M H M.k1 i (by assumption) (some a); omega
      · omega
    · split <;> omega
  · intro i _ a
    simp only [Gate.valid]; try refine decide_eq_true ?_
    constructor
    · split
      · simp only [outStart]; omega
      · rename_i h
        have : 1 ≤ a.val := Nat.pos_of_ne_zero h
        have : i * M.A + a.val - 1 < i * M.A + a.val := by omega
        omega
    · omega

theorem gen_length (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) :
    (gen M H T n ol tmpl).gates.length = outStart M n H T + ol * (M.A * 2) := by
  rw [gen_gates]
  simp [cfgWires_length, fm_len _ _ (blockSize M H) (fun t _ => blockGates_length M n H t),
    fm_len _ _ (M.A * 2) (fun i _ => outGates_length M n H T i), outStart]
  ring

theorem gen_isValid (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) : (gen M H T n ol tmpl).valid = true := by
  unfold Circuit.valid
  rw [Bool.and_eq_true]
  constructor
  · rw [zipIdx_all_iff (gen M H T n ol tmpl).gates (fun g i => g.valid (gen M H T n ol tmpl).inputs i)]
    intro p hp
    have := gen_valid M H T n ol tmpl p _ (List.getElem?_eq_getElem hp)
    simp only [Nat.zero_add] at this; exact this
  · rw [List.all_eq_true]
    intro j hj
    simp only [gen, List.mem_map, List.mem_range] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    have hA := A_pos M
    rw [decide_eq_true_eq, gen_length]
    have h2 : (i + 1) * M.A ≤ ol * M.A := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul] at h2
    have : (i * M.A + M.A - 1) * 2 + 1 < ol * (M.A * 2) := by
      rw [← Nat.mul_assoc]; omega
    omega

end AMRangeAvoid.Characterization.Aux.COMP.COMPS

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPS

open AMRangeAvoid.Characterization

variable (M : LM)

def holds (c : M.Cfg) : CW M → Bool
  | .ctrl q => decide (c.1 = q)
  | .cell k i s => decide ((c.2 k)[i]? = s)

def srcB (H : ℕ) (c : M.Cfg) : Src → Bool
  | .const b => b
  | .old o => (((cfgWires M H)[o]?).map (holds M c)).getD false

def Enc (H : ℕ) (V : Bits) (P : ℕ) (c : M.Cfg) : Prop :=
  ∀ wi (h : wi < (cfgWires M H).length), V.getD (P + wi) false = holds M c (cfgWires M H)[wi]

def EvQ (z V : Bits) (p : ℕ) (g : Gate) : Prop := V.getD p false = g.eval z V

theorem evq {z V : Bits} {p : ℕ} {g : Gate} (h : EvQ z V p g) : V.getD p false = g.eval z V := h

def ochain {A : ℕ} (o : Option (Fin A)) (a : ℕ) (f : Fin A → Bool) : Bool :=
  match o with
  | none => false
  | some a0 => decide (a0.val ≤ a) && f a0

theorem res_eval (H n P : ℕ) (V : Bits) (c : M.Cfg) (hn : V.getD n false = false)
    (hn1 : V.getD (n + 1) false = true) (he : Enc M H V P c) (src : Src)
    (h : SrcOK (cfgSize M H) src) : V.getD (src.res n P) false = srcB M H c src := by
  cases src with
  | const b => cases b <;> [exact hn; exact hn1]
  | old o =>
    simp only [SrcOK] at h
    have ho : o < (cfgWires M H).length := by rw [cfgWires_length]; exact h
    simp only [Src.res, srcB, List.getElem?_eq_getElem ho, Option.map_some, Option.getD_some]
    exact he o ho

theorem enc_cell (H : ℕ) (V : Bits) (P : ℕ) (c : M.Cfg) (he : Enc M H V P c) (k : Fin M.K) (i : ℕ)
    (hi : i < H) (s : Option (Fin M.A)) :
    V.getD (P + cellOff M H k i s) false = decide ((c.2 k)[i]? = s) := by
  have hlt : cellOff M H k i s < (cfgWires M H).length := by
    rw [cfgWires_length]; exact cellOff_lt M H k i hi s
  rw [he _ hlt]
  have := cfgWires_cell M H k i hi s
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at this
  rw [this]; rfl

theorem lit_val (H : ℕ) (c : M.Cfg) (hL : ∀ k, (c.2 k).length ≤ H) (v : M.View) (k : Fin M.K)
    (d : Fin M.D) :
    srcB M H c (if d.val < H then Src.old (cellOff M H k d.val (v.2 k d))
      else Src.const (decide (v.2 k d = none))) = decide (M.view c k d = v.2 k d) := by
  split
  · rename_i hd
    simp only [srcB, cfgWires_cell M H k d.val hd, Option.map_some, Option.getD_some, holds, LM.view]
    exact decide_eq_decide.mpr Iff.rfl
  · rename_i hd
    have : (c.2 k)[d.val]? = none := List.getElem?_eq_none (by have := hL k; omega)
    simp only [srcB, LM.view, this]
    exact decide_eq_decide.mpr eq_comm

theorem lits_all (H : ℕ) (c : M.Cfg) (hL : ∀ k, (c.2 k).length ≤ H) (v : M.View) :
    (lits M H v).all (srcB M H c) = decide (v = (c.1, M.view c)) := by
  have h0 : srcB M H c (Src.old v.1.val) = decide (c.1 = v.1) := by
    simp only [srcB, cfgWires_ctrl, Option.map_some, Option.getD_some, holds]
  rw [Bool.eq_iff_iff]
  simp only [lits, List.all_cons, List.all_flatMap, List.all_map, Bool.and_eq_true, List.all_eq_true,
    List.mem_finRange, true_implies, Function.comp_apply, lit_val M H c hL, h0, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1.symm (funext fun k => funext fun d => (h2 k d).symm)
  · rintro rfl
    exact ⟨rfl, fun k d => rfl⟩

theorem next_holds (H : ℕ) (c : M.Cfg) (hL : ∀ k, (c.2 k).length ≤ H) (w : CW M)
    (hw : w ∈ cfgWires M H) :
    holds M (M.next c) w = srcB M H c (xsrc M H (c.1, M.view c) w) := by
  rcases mem_cfgWires M H w hw with ⟨q, rfl⟩ | ⟨k, i, s, rfl, hi⟩
  · simp only [holds, xsrc, srcB, LM.next]
    exact decide_eq_decide.mpr Iff.rfl
  · simp only [holds, xsrc, LM.next]
    split
    · rename_i h
      simp only [List.getElem?_append_left h, List.getElem?_eq_getElem h, srcB]
      exact decide_eq_decide.mpr eq_comm
    · rename_i h
      simp only [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_drop]
      split
      · rename_i hj
        simp only [srcB, cfgWires_cell M H k _ hj, Option.map_some, Option.getD_some, holds]
        rw [decide_eq_decide, Nat.add_comm]
      · rename_i hj
        simp only [srcB]
        rw [decide_eq_decide, List.getElem?_eq_none (by have := hL k; omega)]
        exact eq_comm

section
variable {M} {H T n ol : ℕ} {tmpl : List (Bool ⊕ ℕ)} {z V : Bits}

theorem chain1 (D : GenDesc M H T n ol tmpl (EvQ z V)) (t : ℕ) (ht : t < T) (c : M.Cfg)
    (he : Enc M H V (n + 2 + t * blockSize M H) c) (vi : ℕ) (hvi : vi < M.views.length) :
    ∀ r (hr : r < (lits M H M.views[vi]).length),
      V.getD (n + 2 + cfgSize M H + t * blockSize M H + vi * lam M + r) false =
        ((lits M H M.views[vi]).take (r + 1)).all (srcB M H c) := by
  have hn : V.getD n false = false := D.cf
  have hn1 : V.getD (n + 1) false = true := D.ct
  intro r
  induction r with
  | zero =>
    intro hr
    rw [evq (D.p1 t ht vi hvi 0 hr), if_pos rfl]
    simp only [Gate.eval, hn1, Bool.true_and]
    rw [res_eval M H n _ V c hn hn1 he _ (lits_ok M H _ _ (List.getElem_mem hr)),
      List.take_succ_eq_append_getElem hr]
    simp
  | succ r ih =>
    intro hr
    rw [evq (D.p1 t ht vi hvi (r + 1) hr), if_neg (Nat.succ_ne_zero r)]
    simp only [Gate.eval]
    rw [show n + 2 + cfgSize M H + t * blockSize M H + vi * lam M + (r + 1) - 1 =
        n + 2 + cfgSize M H + t * blockSize M H + vi * lam M + r by omega,
      ih (by omega), res_eval M H n _ V c hn hn1 he _ (lits_ok M H _ _ (List.getElem_mem hr)),
      List.take_succ_eq_append_getElem hr, List.all_append]
    simp

theorem ind_val (D : GenDesc M H T n ol tmpl (EvQ z V)) (t : ℕ) (ht : t < T) (c : M.Cfg)
    (he : Enc M H V (n + 2 + t * blockSize M H) c) (hL : ∀ k, (c.2 k).length ≤ H)
    (vi : ℕ) (hvi : vi < M.views.length) :
    V.getD (n + 2 + cfgSize M H + t * blockSize M H + vi * lam M + lam M - 1) false =
      decide (M.views[vi] = (c.1, M.view c)) := by
  have hl := lits_length M H M.views[vi]
  have hlam := lam_pos M
  have := chain1 D t ht c he vi hvi (lam M - 1) (by rw [hl]; omega)
  rw [show n + 2 + cfgSize M H + t * blockSize M H + vi * lam M + lam M - 1 =
      n + 2 + cfgSize M H + t * blockSize M H + vi * lam M + (lam M - 1) by omega, this,
    show lam M - 1 + 1 = (lits M H M.views[vi]).length by rw [hl]; omega, List.take_length,
    lits_all M H c hL]

theorem chain2 (D : GenDesc M H T n ol tmpl (EvQ z V)) (t : ℕ) (ht : t < T) (c : M.Cfg)
    (he : Enc M H V (n + 2 + t * blockSize M H) c) (hL : ∀ k, (c.2 k).length ≤ H)
    (u0 : ℕ) (hu0 : u0 < M.views.length) (hvu : M.views[u0] = (c.1, M.view c))
    (wi : ℕ) (hwi : wi < (cfgWires M H).length) :
    ∀ vi (hvi : vi < M.views.length),
      V.getD (n + 2 + cfgSize M H + t * blockSize M H + M.views.length * lam M +
        (wi * M.views.length + vi) * 2 + 1) false =
        (decide (u0 ≤ vi) && srcB M H c (xsrc M H (c.1, M.view c) (cfgWires M H)[wi])) := by
  have hn : V.getD n false = false := D.cf
  have hn1 : V.getD (n + 1) false = true := D.ct
  have hnd : M.views.Nodup := Finset.nodup_toList _
  have hdec : ∀ vi (h : vi < M.views.length),
      decide (M.views[vi] = (c.1, M.view c)) = decide (vi = u0) := by
    intro vi h
    rw [← hvu, decide_eq_decide]; exact hnd.getElem_inj_iff
  intro vi
  induction vi with
  | zero =>
    intro hvi
    rw [evq (D.p2b t ht wi hwi 0 hvi), if_pos rfl]
    simp only [Gate.eval, hn, Bool.false_or]
    rw [evq (D.p2a t ht wi hwi 0 hvi)]
    simp only [Gate.eval]
    rw [ind_val D t ht c he hL 0 hvi, res_eval M H n _ V c hn hn1 he _ (xsrc_ok M H _ _), hdec 0 hvi]
    by_cases h : 0 = u0
    · subst h; rw [hvu]; simp
    · have : ¬ u0 ≤ 0 := by omega
      simp [h, this]
  | succ vi ih =>
    intro hvi
    rw [evq (D.p2b t ht wi hwi (vi + 1) hvi), if_neg (Nat.succ_ne_zero vi)]
    simp only [Gate.eval]
    rw [show n + 2 + cfgSize M H + t * blockSize M H + M.views.length * lam M +
        (wi * M.views.length + (vi + 1) - 1) * 2 + 1 = n + 2 + cfgSize M H + t * blockSize M H +
        M.views.length * lam M + (wi * M.views.length + vi) * 2 + 1 by omega, ih (by omega)]
    rw [evq (D.p2a t ht wi hwi (vi + 1) hvi)]
    simp only [Gate.eval]
    rw [ind_val D t ht c he hL (vi + 1) hvi, res_eval M H n _ V c hn hn1 he _ (xsrc_ok M H _ _),
      hdec (vi + 1) hvi]
    by_cases h : vi + 1 = u0
    · subst h; rw [hvu]
      have : ¬ vi + 1 ≤ vi := by omega
      simp [this]
    · have : (u0 ≤ vi + 1 ↔ u0 ≤ vi) := by omega
      simp [h, this]

theorem block_enc (D : GenDesc M H T n ol tmpl (EvQ z V)) (t : ℕ) (ht : t < T) (c : M.Cfg)
    (he : Enc M H V (n + 2 + t * blockSize M H) c) (hL : ∀ k, (c.2 k).length ≤ H) :
    Enc M H V (n + 2 + (t + 1) * blockSize M H) (M.next c) := by
  intro wi hwi
  obtain ⟨u0, hu0, hvu⟩ := List.mem_iff_getElem.1 (mem_views M (c.1, M.view c))
  have hC : wi < cfgSize M H := by rwa [cfgWires_length] at hwi
  rw [evq (D.p3 t ht wi hC)]
  simp only [Gate.eval, Bool.or_self]
  have hnv := views_pos M
  have := chain2 D t ht c he hL u0 hu0 hvu wi hwi (M.views.length - 1) (by omega)
  rw [show chainEnd M n H t wi = n + 2 + cfgSize M H + t * blockSize M H + M.views.length * lam M +
      (wi * M.views.length + (M.views.length - 1)) * 2 + 1 by unfold chainEnd; omega, this,
    next_holds M H c hL _ (List.getElem_mem hwi)]
  have : u0 ≤ M.views.length - 1 := by omega
  simp [this]

theorem init_enc (D : GenDesc M H T n ol tmpl (EvQ z V)) (hz : z.length = n) :
    Enc M H V (n + 2) (M.init (inst tmpl z)) := by
  intro wi hwi
  rw [evq (D.init wi hwi)]
  generalize (cfgWires M H)[wi] = w
  cases w with
  | ctrl q =>
    simp only [initGate, Gate.eval, holds, LM.init]
    exact decide_eq_decide.mpr eq_comm
  | cell k i s =>
    simp only [initGate, holds, LM.init]
    by_cases hk : k = M.k0
    · simp only [hk, if_true, inst, List.getElem?_map]
      generalize tmpl[i]? = o
      rcases o with _ | (cc | j)
      · simp only [Gate.eval, Option.map_none]
        exact decide_eq_decide.mpr eq_comm
      · simp only [Gate.eval, Option.map_some]
        exact decide_eq_decide.mpr eq_comm
      · simp only [Option.map_some]
        by_cases hj : j < n
        · have hv : V.getD j false = z.getD j false := evq (D.inp j hj)
          rw [if_pos hj]
          apply Bool.eq_iff_iff.2
          rw [decide_eq_true_iff]
          rcases hb : z.getD j false with _ | _ <;>
            split_ifs with h1 h2 h2 <;> simp only [Gate.eval, hv, hb] <;> simp_all <;>
            first | exact fun e => h2 e.symm | exact fun e => h1 e.symm
        · rw [if_neg hj]
          have : z.getD j false = false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : z.length ≤ j)]
          simp only [Gate.eval, this]
          exact decide_eq_decide.mpr eq_comm
    · simp only [hk, if_false, List.getElem?_nil, Gate.eval]
      exact decide_eq_decide.mpr eq_comm

theorem out_chain (D : GenDesc M H T n ol tmpl (EvQ z V)) (c : M.Cfg)
    (he : Enc M H V (n + 2 + T * blockSize M H) c) (hL : ∀ k, (c.2 k).length ≤ H) (i : ℕ) (hi : i < ol) :
    ∀ a (ha : a < M.A), V.getD (outStart M n H T + (i * M.A + a) * 2 + 1) false =
      ochain ((c.2 M.k1)[i]?) a M.outBit := by
  have hn : V.getD n false = false := D.cf
  have hn1 : V.getD (n + 1) false = true := D.ct
  have hcv : ∀ a (ha : a < M.A), V.getD (outStart M n H T + (i * M.A + a) * 2) false =
      (decide ((c.2 M.k1)[i]? = some ⟨a, ha⟩) && M.outBit ⟨a, ha⟩) := by
    intro a ha
    have := evq (D.outA i hi ⟨a, ha⟩)
    simp only at this
    rw [this]
    simp only [Gate.eval]
    have e2 : V.getD (if M.outBit ⟨a, ha⟩ = true then n + 1 else n) false = M.outBit ⟨a, ha⟩ := by
      split <;> simp_all
    rw [e2]
    by_cases hiH : i < H
    · rw [if_pos hiH, enc_cell M H V _ c he M.k1 i hiH]
    · rw [if_neg hiH, hn]
      have : (c.2 M.k1)[i]? = none := List.getElem?_eq_none (by have := hL M.k1; omega)
      simp [this]
  intro a
  induction a with
  | zero =>
    intro ha
    have := evq (D.outB i hi ⟨0, ha⟩)
    rw [this]
    simp only [Gate.eval, ↓reduceIte, hn, Bool.false_or]
    rw [hcv 0 ha]
    rcases hc : (c.2 M.k1)[i]? with _ | a0
    · simp [ochain]
    · simp only [ochain, Option.some.injEq]
      by_cases h : a0 = ⟨0, ha⟩
      · subst h; simp
      · have : ¬ a0.val ≤ 0 := by
          intro h'; apply h; ext; simp; omega
        simp [h, this]
  | succ a ih =>
    intro ha
    have := evq (D.outB i hi ⟨a + 1, ha⟩)
    rw [this]
    simp only [Gate.eval, ↓reduceIte, Nat.add_one_ne_zero]
    rw [show outStart M n H T + (i * M.A + (a + 1) - 1) * 2 + 1 =
      outStart M n H T + (i * M.A + a) * 2 + 1 by omega, ih (by omega), hcv (a + 1) ha]
    rcases hc : (c.2 M.k1)[i]? with _ | a0
    · simp [ochain]
    · simp only [ochain, Option.some.injEq]
      by_cases h : a0 = ⟨a + 1, ha⟩
      · subst h
        have : ¬ a + 1 ≤ a := by omega
        simp [this]
      · have : (a0.val ≤ a + 1 ↔ a0.val ≤ a) := by
          constructor
          · intro h'; rcases Nat.lt_or_ge a0.val (a + 1) with h'' | h''
            · omega
            · exfalso; apply h; ext; simp; omega
          · intro h'; omega
        simp [h, this]

end

theorem ochain_last {A : ℕ} (o : Option (Fin A)) (f : Fin A → Bool) :
    ochain o (A - 1) f = (o.map f).getD false := by
  cases o with
  | none => rfl
  | some a0 =>
    have : a0.val ≤ A - 1 := by have := a0.isLt; omega
    simp [ochain, this]

theorem ev_allAt (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) (z : Bits) :
    AllAt 0 (gen M H T n ol tmpl).gates (EvQ z (vals z (gen M H T n ol tmpl).gates)) := by
  intro j g hj
  have hv := gen_valid M H T n ol tmpl j g hj
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  simp only [Nat.zero_add] at hv ⊢
  exact vals_char z _ n j hlt hv

theorem gen_eval (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) (z : Bits) (hz : z.length = n)
    (hL : ∀ t ≤ T, ∀ k, ((M.run t (M.init (inst tmpl z))).2 k).length ≤ H) :
    (gen M H T n ol tmpl).eval z = M.outBits ol (M.run T (M.init (inst tmpl z))) := by
  have D : GenDesc M H T n ol tmpl (EvQ z (vals z (gen M H T n ol tmpl).gates)) :=
    desc_of_allAt M H T n ol tmpl _ (ev_allAt M H T n ol tmpl z)
  have henc : ∀ t ≤ T, Enc M H (vals z (gen M H T n ol tmpl).gates) (n + 2 + t * blockSize M H)
      (M.run t (M.init (inst tmpl z))) := by
    intro t
    induction t with
    | zero =>
      intro _
      have := init_enc D hz
      simpa [LM.run] using this
    | succ t ih =>
      intro ht
      have e : M.run (t + 1) (M.init (inst tmpl z)) = M.next (M.run t (M.init (inst tmpl z))) :=
        Function.iterate_succ_apply' _ _ _
      rw [e]
      exact block_enc D t (by omega) _ (ih (by omega)) (hL t (by omega))
  rw [eval_eq]
  apply List.ext_getElem
  · simp [gen, LM.outBits]
  · intro i h1 h2
    have hi : i < ol := by simpa [gen] using h1
    have hA := A_pos M
    rw [List.getElem_map]
    have ho : (gen M H T n ol tmpl).outputs[i]'(by simpa using h1) =
        outStart M n H T + (i * M.A + M.A - 1) * 2 + 1 := by simp [gen]
    rw [ho]
    simp only [LM.outBits, List.getElem_ofFn]
    rw [show outStart M n H T + (i * M.A + M.A - 1) * 2 + 1 =
        outStart M n H T + (i * M.A + (M.A - 1)) * 2 + 1 by omega,
      out_chain D _ (henc T le_rfl) (hL T le_rfl) i hi (M.A - 1) (by omega), ochain_last]

end AMRangeAvoid.Characterization.Aux.COMP.COMPS

namespace AMRangeAvoid.Characterization.Aux.COMP

open AMRangeAvoid.Characterization

theorem gen_spec (M : LM) (H T n ol : ℕ) (tmpl : List (Bool ⊕ ℕ)) :
    (gen M H T n ol tmpl).valid = true ∧ (gen M H T n ol tmpl).inputs = n ∧
    (gen M H T n ol tmpl).outputs.length = ol ∧
    ∀ z : Bits, z.length = n →
      (∀ t ≤ T, ∀ k, ((M.run t (M.init (inst tmpl z))).2 k).length ≤ H) →
      (gen M H T n ol tmpl).eval z = M.outBits ol (M.run T (M.init (inst tmpl z))) := by
  refine ⟨COMPS.gen_isValid M H T n ol tmpl, rfl, by simp [gen], fun z hz hL => ?_⟩
  exact COMPS.gen_eval M H T n ol tmpl z hz hL

end AMRangeAvoid.Characterization.Aux.COMP

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM

def gateTriple : Gate → ℕ × ℕ × ℕ
  | .const b => (0, b.toNat, 0)
  | .input i => (1, i, 0)
  | .neg i => (2, i, 0)
  | .conj i j => (3, i, j)
  | .disj i j => (4, i, j)

def gateOfTriple : ℕ × ℕ × ℕ → Gate
  | (0, b, _) => .const (b == 1)
  | (1, i, _) => .input i
  | (2, i, _) => .neg i
  | (3, i, j) => .conj i j
  | (4, i, j) => .disj i j
  | _ => .const false

theorem gateOfTriple_gateTriple (g : Gate) : gateOfTriple (gateTriple g) = g := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem gateTriple_injective : Function.Injective gateTriple :=
  fun a b h => by rw [← gateOfTriple_gateTriple a, h, gateOfTriple_gateTriple]

def encGate : Gate ↪ List Bool :=
  ⟨fun g => encPair encNat (encPair encNat encNat) (gateTriple g),
    fun _ _ h => gateTriple_injective ((encPair encNat (encPair encNat encNat)).injective h)⟩

def circTriple (C : Circuit) : ℕ × List Gate × List ℕ := (C.inputs, C.gates, C.outputs)

theorem circTriple_injective : Function.Injective circTriple := by
  intro a b h
  cases a; cases b
  simp only [circTriple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2; subst h3; rfl

abbrev encCircTriple : ℕ × List Gate × List ℕ ↪ List Bool :=
  encPair encUnary (encPair (encList encGate) (encList encNat))

def encCircuit : Circuit ↪ List Bool :=
  ⟨fun C => encCircTriple (circTriple C),
    fun _ _ h => circTriple_injective (encCircTriple.injective h)⟩

def sslbTuple (I : SSLBInstance) : ℕ × ℕ × ℕ × Circuit × Circuit :=
  (I.n, I.witness, I.threshold, I.membership, I.cover)

theorem sslbTuple_injective : Function.Injective sslbTuple := by
  intro a b h
  cases a; cases b
  simp only [sslbTuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1; subst h2; subst h3; subst h4; subst h5; rfl

abbrev encSSLBTuple : ℕ × ℕ × ℕ × Circuit × Circuit ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encCircuit encCircuit)))

def encSSLB : SSLBInstance ↪ List Bool :=
  ⟨fun I => encSSLBTuple (sslbTuple I),
    fun _ _ h => sslbTuple_injective (encSSLBTuple.injective h)⟩

end AMRangeAvoid.Characterization.Clib

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem polyTime_of_tidy {f : Bits → Bits} (h : ComputableTidilyInPolyTime f encBits encBits) :
    PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)

theorem polyTime_comp {f g : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => g (f x)) :=
  Turing.TM2ComputableInPolyTime.comp_of_polytime hf.some hg.some

theorem polyTime_tee {f : Bits → Bits} (hf : PolyTime f) : PolyTime (fun x => x ++ f x) := by
  obtain ⟨h⟩ := Turing.TM2ComputableInPolyTime.tee hf.some
  exact ⟨{ h with outputsFun := fun a => h.outputsFun a }⟩

def TOOLS_readUnaryImpl (b : Bits) : Option (ℕ × Bits) :=
  if decide (b.idxOf false < b.length) then some (b.idxOf false, b.drop (b.idxOf false + 1)) else none

theorem TOOLS_readUnary_eq (b : Bits) : readUnary b = TOOLS_readUnaryImpl b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a
    · simp [readUnary, TOOLS_readUnaryImpl]
    · simp only [readUnary, ih, TOOLS_readUnaryImpl]
      by_cases h : b.idxOf false < b.length
      · simp [h]
      · simp [h]

theorem readUnary_ptime :
    ComputableTidilyInPolyTime readUnary encBits (encOption (encPair encUnary encBits)) := by
  have : readUnary = TOOLS_readUnaryImpl := funext TOOLS_readUnary_eq
  rw [this]
  unfold TOOLS_readUnaryImpl
  have hl : ComputableTidilyInPolyTime (fun b : Bits => b) encBits (encList encBool) := bitsToList
  have hi : ComputableTidilyInPolyTime (fun b : Bits => b.idxOf false) encBits encUnary :=
    idxOfWithInput hl (const false)
  refine ite' (unary_lt' hi length_bits) ?_ (const none)
  refine (optionSome _).comp (hi.prod ?_)
  refine bitsDropWithInput id' ?_
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hi

theorem frame_ptime : ComputableTidilyInPolyTime frame encBits encBits := by
  unfold frame
  refine bitsAppend (bitsAppend ((bitsReplicate true).comp length_bits) (const [false])) id'

def TOOLS_readFrameImpl (b : Bits) : Option (Bits × Bits) :=
  (readUnary b).elim none (fun p => if decide (p.1 ≤ p.2.length) then some (p.2.take p.1, p.2.drop p.1) else none)

theorem TOOLS_readFrame_eq (b : Bits) : readFrame b = TOOLS_readFrameImpl b := by
  unfold readFrame TOOLS_readFrameImpl
  rcases readUnary b with _ | ⟨n, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : n ≤ rest.length <;> simp [h]

theorem readFrame_ptime :
    ComputableTidilyInPolyTime readFrame encBits (encOption (encPair encBits encBits)) := by
  have : readFrame = TOOLS_readFrameImpl := funext TOOLS_readFrame_eq
  rw [this]
  unfold TOOLS_readFrameImpl
  refine optionElimWithInput readUnary_ptime (const none) ?_
  have hn : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.1)
      (encPair encBits (encPair encUnary encBits)) encUnary := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := (snd _ _).snd'
  refine ite' (unary_le' hn (length_bits.comp hr)) ?_ (const none)
  exact (optionSome _).comp ((bitsTakeWithInput hr hn).prod (bitsDropWithInput hr hn))

def TOOLS_readFramesStep (k : ℕ) (p : Bits × (Bits × Bits)) : Option (List Bits × Bits) :=
  (readFrames k p.2.2).elim none (fun q => some (p.2.1 :: q.1, q.2))

theorem TOOLS_readFrames_succ_eq (k : ℕ) (b : Bits) :
    readFrames (k + 1) b = (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) := by
  simp only [readFrames, TOOLS_readFramesStep]
  rcases readFrame b with _ | ⟨a, rest⟩
  · rfl
  · simp only [Option.elim_some]
    cases h : readFrames k rest <;> simp [h]

theorem readFrames_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (readFrames k) encBits
      (encOption (encPair (encList encBits) encBits)) := by
  induction k with
  | zero =>
    have : readFrames 0 = fun b => some ([], b) := funext fun _ => rfl
    rw [this]
    exact (optionSome _).comp ((const []).prod id')
  | succ k ih =>
    have : readFrames (k + 1) = fun b => (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) :=
      funext (TOOLS_readFrames_succ_eq k)
    rw [this]
    refine optionElimWithInput readFrame_ptime (const none) ?_
    unfold TOOLS_readFramesStep
    have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
        (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
    refine optionElimWithInput (ih.comp hr) (const none) ?_
    have ha : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.1.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (fst _ _).snd'.fst'
    have has : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        (encList encBits) := (snd _ _).fst'
    have ht : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.2)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (snd _ _).snd'
    exact (optionSome _).comp ((cons' ha has).prod ht)

theorem tupleCode_ptime : ComputableTidilyInPolyTime tupleCode (encList encBits) encBits := by
  unfold tupleCode
  exact bitsFlatten (map frame_ptime)

theorem natCode_ptime : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  exact frame_ptime.comp natBits

theorem TOOLS_bitsNat_eq_ofBits (b : Bits) : bitsNat b = ofBits b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    simp only [bitsNat, ofBits, List.foldr_cons] at *
    rw [ih]; cases a <;> simp [Nat.bit] <;> omega

theorem bitsNat_ptime : ComputableTidilyInPolyTime bitsNat encBits encNat := by
  have : bitsNat = ofBits := funext TOOLS_bitsNat_eq_ofBits
  rw [this]; exact bitsToNat

def TOOLS_readNatImpl (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if decide ((bitsNat p.1).bits = p.1) then some (bitsNat p.1, p.2) else none)

theorem TOOLS_readNat_eq (b : Bits) : readNat b = TOOLS_readNatImpl b := by
  unfold readNat TOOLS_readNatImpl
  rcases readFrame b with _ | ⟨pl, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : (bitsNat pl).bits = pl <;> simp [h]

theorem readNat_ptime :
    ComputableTidilyInPolyTime readNat encBits (encOption (encPair encNat encBits)) := by
  have : readNat = TOOLS_readNatImpl := funext TOOLS_readNat_eq
  rw [this]
  unfold TOOLS_readNatImpl
  refine optionElimWithInput readFrame_ptime (const none) ?_
  have hp : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
  have hn := bitsNat_ptime.comp hp
  refine ite' (decide_eq' (natBits.comp hn) hp) ?_ (const none)
  exact (optionSome _).comp (hn.prod hr)

end AMRangeAvoid.Characterization.Clib

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem A_gateTriple_ptime : ComputableTidilyInPolyTime gateTriple encGate encNat3 :=
  of_eq fun _ => rfl

def gateNorm (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.1 = 0 then (0, if t.2.1 = 1 then 1 else 0, 0)
  else if t.1 = 1 then (1, t.2.1, 0)
  else if t.1 = 2 then (2, t.2.1, 0)
  else if t.1 = 3 then (3, t.2.1, t.2.2)
  else if t.1 = 4 then (4, t.2.1, t.2.2)
  else (0, 0, 0)

theorem gateTriple_gateOfTriple (t : ℕ × ℕ × ℕ) : gateTriple (gateOfTriple t) = gateNorm t := by
  obtain ⟨a, b, c⟩ := t
  rcases a with _ | _ | _ | _ | _ | a
  · by_cases hb : b = 1
    · subst hb; rfl
    · simp [gateOfTriple, gateTriple, gateNorm, hb]
  all_goals rfl

theorem gateNorm_ptime : ComputableTidilyInPolyTime gateNorm encNat3 encNat3 := by
  unfold gateNorm
  fun_prop

theorem A_gateOfTriple_ptime : ComputableTidilyInPolyTime gateOfTriple encNat3 encGate :=
  gateNorm_ptime.of_enc_eq fun t => by
    show encNat3 (gateTriple (gateOfTriple t)) = encNat3 (gateNorm t)
    rw [gateTriple_gateOfTriple]

theorem A_circTriple_ptime : ComputableTidilyInPolyTime circTriple encCircuit encCircTriple :=
  of_eq fun _ => rfl
theorem A_circMk_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × List Gate × List ℕ => Circuit.mk p.1 p.2.1 p.2.2)
      encCircTriple encCircuit := of_eq fun _ => rfl
theorem A_sslbTuple_ptime : ComputableTidilyInPolyTime sslbTuple encSSLB encSSLBTuple :=
  of_eq fun _ => rfl
theorem A_sslbMk_ptime :
    ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ × ℕ × Circuit × Circuit => SSLBInstance.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encSSLBTuple encSSLB := of_eq fun _ => rfl

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem B_inputs {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).inputs) encIn encUnary :=
  ((fst _ _).comp A_circTriple_ptime).comp hf
theorem B_gates {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).gates) encIn (encList encGate) :=
  (((fst _ _).comp (snd _ _)).comp A_circTriple_ptime).comp hf
theorem B_outputs {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).outputs) encIn (encList encNat) :=
  (((snd _ _).comp (snd _ _)).comp A_circTriple_ptime).comp hf
theorem B_triple {f : γ → Gate} (hf : ComputableTidilyInPolyTime f encIn encGate) :
    ComputableTidilyInPolyTime (fun x => gateTriple (f x)) encIn encNat3 :=
  A_gateTriple_ptime.comp hf

theorem B_ifTag {β : Type} {encB : β ↪ List Bool} (k : ℕ) {t : γ → ℕ} {yes no : γ → β}
    (ht : ComputableTidilyInPolyTime t encIn encNat)
    (hy : ComputableTidilyInPolyTime yes encIn encB) (hn : ComputableTidilyInPolyTime no encIn encB) :
    ComputableTidilyInPolyTime (fun x => if t x = k then yes x else no x) encIn encB :=
  ite_decide (decide_eq' (encB := encNat) ht (const k)) hy hn

theorem B_lt_bu {left right : γ → ℕ} (hl : ComputableTidilyInPolyTime left encIn encNat)
    (hr : ComputableTidilyInPolyTime right encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => decide (left x < right x)) encIn encBool :=
  binary_lt' hl (unary_to_binary.comp hr)

def gateValidT (inputs earlier : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  if t.1 = 0 then true
  else if t.1 = 1 then decide (t.2.1 < inputs)
  else if t.1 = 2 then decide (t.2.1 < earlier)
  else (decide (t.2.1 < earlier) && decide (t.2.2 < earlier))

theorem gateValidT_eq (inputs earlier : ℕ) (g : Gate) :
    gateValidT inputs earlier (gateTriple g) = g.valid inputs earlier := by
  cases g <;> simp only [gateValidT, gateTriple, Gate.valid] <;> (try simp) <;> rfl

theorem gateValidT_ptime :
    ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => gateValidT p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat3) encBool := by
  have ht : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (fst _ _).comp (snd _ _)
  have ha : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hi : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.1)
      (encPair (encPair encUnary encUnary) encNat3) encUnary := (fst _ _).comp (fst _ _)
  have he : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.2)
      (encPair (encPair encUnary encUnary) encNat3) encUnary := (snd _ _).comp (fst _ _)
  have h1 := B_lt_bu ha hi
  have h2 := B_lt_bu ha he
  have h3 := B_lt_bu hb he
  exact B_ifTag 0 ht (const true) (B_ifTag 1 ht h1 (B_ifTag 2 ht h2 (bool_and' h2 h3)))

theorem B_circuitValid_ptime : ComputableTidilyInPolyTime Circuit.valid encCircuit encBool := by
  have hv : Circuit.valid = fun C =>
      (C.gates.zipIdx.all (fun gi => gateValidT C.inputs gi.2 (gateTriple gi.1))) &&
        C.outputs.all (fun j => decide (j < C.gates.length)) := by
    funext C; simp only [Circuit.valid, gateValidT_eq]
  rw [hv]
  have hz : ComputableTidilyInPolyTime (fun C : Circuit => C.gates.zipIdx) encCircuit
      (encList (encPair encGate encUnary)) := (zipIdx encGate).comp (B_gates id')
  have ht : ComputableTidilyInPolyTime
      (fun p : Circuit × (Gate × ℕ) => gateValidT p.1.inputs p.2.2 (gateTriple p.2.1))
      (encPair encCircuit (encPair encGate encUnary)) encBool :=
    gateValidT_ptime.comp (((B_inputs (fst _ _)).prod ((snd _ _).comp (snd _ _))).prod
      (B_triple ((fst _ _).comp (snd _ _))))
  have ho : ComputableTidilyInPolyTime
      (fun p : Circuit × ℕ => decide (p.2 < p.1.gates.length))
      (encPair encCircuit encNat) encBool :=
    B_lt_bu (snd _ _) ((length_list encGate).comp (B_gates (fst _ _)))
  have := bool_and' (allWithInput (test := fun C gi => gateValidT C.inputs gi.2 (gateTriple gi.1)) hz ht)
    (allWithInput (test := fun C j => decide (j < C.gates.length)) (B_outputs id') ho)
  exact this

def gateEvalT (x vs : Bits) (t : ℕ × ℕ × ℕ) : Bool :=
  if t.1 = 0 then decide (t.2.1 = 1)
  else if t.1 = 1 then x.getD t.2.1 false
  else if t.1 = 2 then !(vs.getD t.2.1 false)
  else if t.1 = 3 then (vs.getD t.2.1 false && vs.getD t.2.2 false)
  else (vs.getD t.2.1 false || vs.getD t.2.2 false)

theorem gateEvalT_eq (x vs : Bits) (g : Gate) : gateEvalT x vs (gateTriple g) = g.eval x vs := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem B_getD {l : γ → Bits} {i : γ → ℕ} (hl : ComputableTidilyInPolyTime l encIn encBits)
    (hi : ComputableTidilyInPolyTime i encIn encNat) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (i x) false) encIn encBool :=
  listGetD_binary (encA := encBool) (encL := encBits) false hl hi

theorem gateEvalT_ptime :
    ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => gateEvalT p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBits) encNat3) encBool := by
  have ht : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair (encPair encBits encBits) encNat3) encNat := (fst _ _).comp (snd _ _)
  have ha : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair (encPair encBits encBits) encNat3) encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair (encPair encBits encBits) encNat3) encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hx : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.1.1)
      (encPair (encPair encBits encBits) encNat3) encBits := (fst _ _).comp (fst _ _)
  have hv : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.1.2)
      (encPair (encPair encBits encBits) encNat3) encBits := (snd _ _).comp (fst _ _)
  have h0 : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => decide (p.2.2.1 = 1))
      (encPair (encPair encBits encBits) encNat3) encBool := decide_eq' (encB := encNat) ha (const 1)
  have a1 := B_getD hx ha
  have a2 := B_getD hv ha
  have a3 := B_getD hv hb
  exact B_ifTag 0 ht h0 (B_ifTag 1 ht a1 (B_ifTag 2 ht (bool_not.comp a2)
    (B_ifTag 3 ht (bool_and' a2 a3) (bool_or.comp (a2.prod a3)))))

theorem foldl_values_length (x : Bits) (gs : List Gate) (acc : Bits) :
    (gs.foldl (fun vs g => vs ++ [g.eval x vs]) acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih => simp [ih]; omega

theorem B_values_ptime : ComputableTidilyInPolyTime
    (fun p : Circuit × Bits => p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) [])
    (encPair encCircuit encBits) encBits := by
  have hstep : ComputableTidilyInPolyTime
      (fun q : (Bits × Bits) × Gate => q.1.2 ++ [gateEvalT q.1.1 q.1.2 (gateTriple q.2)])
      (encPair (encPair encBits encBits) encGate) encBits := by
    have := gateEvalT_ptime.comp ((fst (encPair encBits encBits) encGate).prod
      (B_triple (snd (encPair encBits encBits) encGate)))
    fun_prop
  have h := foldlWith (encA := encGate) (encL := encList encGate) (encB := encBits)
    (par := fun p : Circuit × Bits => p.2) (list := fun p => p.1.gates) (init := fun _ => [])
    (step := fun x vs g => vs ++ [gateEvalT x vs (gateTriple g)])
    (snd _ _) (B_gates (fst _ _)) (const []) hstep (B := fun p => (encPair encCircuit encBits p).length)
    PolyBounded.self ?_
  · simpa only [gateEvalT_eq] using h
  · intro p i hi
    simp only [gateEvalT_eq, encBits_apply]
    rw [foldl_values_length]
    simp only [List.length_nil, List.length_take, zero_add]
    have : p.1.gates.length ≤ (encCircuit p.1).length := by
      have := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) p.1.gates
      simp only [encCircuit, circTriple, Function.Embedding.coeFn_mk, encPair_apply,
        List.length_append, length_frame] at this ⊢
      omega
    simp only [encPair_apply, List.length_append, length_frame]
    omega

theorem B_circuitEval_ptime :
    ComputableTidilyInPolyTime (fun p : Circuit × Bits => p.1.eval p.2)
      (encPair encCircuit encBits) encBits := by
  have hv := B_values_ptime
  have : (fun p : Circuit × Bits => p.1.eval p.2) = fun p =>
      p.1.outputs.map (fun j => (p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) []).getD j false) := by
    funext p; rfl
  rw [this]
  have hb : ComputableTidilyInPolyTime
      (fun q : (Circuit × Bits) × ℕ =>
        (q.1.1.gates.foldl (fun vs g => vs ++ [g.eval q.1.2 vs]) []).getD q.2 false)
      (encPair (encPair encCircuit encBits) encNat) encBool :=
    B_getD (hv.comp (fst _ _)) (snd _ _)
  have := mapWithInput (f := fun (p : Circuit × Bits) j =>
      (p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) []).getD j false)
    (B_outputs (fst encCircuit encBits)) hb
  exact listToBits.comp this

def gateCodeT (t : ℕ × ℕ × ℕ) : Bits :=
  if t.1 = 0 then natCode 0 ++ [decide (t.2.1 = 1)]
  else if t.1 = 1 then natCode 1 ++ natCode t.2.1
  else if t.1 = 2 then natCode 2 ++ natCode t.2.1
  else natCode t.1 ++ natCode t.2.1 ++ natCode t.2.2

theorem gateCodeT_eq (g : Gate) : gateCodeT (gateTriple g) = g.code := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem gateCodeT_ptime : ComputableTidilyInPolyTime gateCodeT encNat3 encBits := by
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encNat3 encNat := fst _ _
  have ha : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encNat3 encNat :=
    (fst _ _).comp (snd _ _)
  have hb : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encNat3 encNat :=
    (snd _ _).comp (snd _ _)
  have na := natCode_ptime.comp ha
  have nb := natCode_ptime.comp hb
  have nt := natCode_ptime.comp ht
  have h0 : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => natCode 0 ++ [decide (p.2.1 = 1)])
      encNat3 encBits :=
    bitsAppend (const _) (bitsCons (decide_eq' (encB := encNat) ha (const 1)) (const []))
  exact B_ifTag 0 ht h0 (B_ifTag 1 ht (bitsAppend (const _) na)
    (B_ifTag 2 ht (bitsAppend (const _) na) (bitsAppend (bitsAppend nt na) nb)))

theorem B_gateCode_ptime : ComputableTidilyInPolyTime Gate.code encGate encBits := by
  have e : (fun g => gateCodeT (gateTriple g)) = Gate.code := funext gateCodeT_eq
  rw [← e]
  exact gateCodeT_ptime.comp A_gateTriple_ptime

theorem B_circuitCode_ptime : ComputableTidilyInPolyTime Circuit.code encCircuit encBits := by
  have h1 : ComputableTidilyInPolyTime (fun C : Circuit => frame (List.replicate C.inputs false))
      encCircuit encBits := frame_ptime.comp ((bitsReplicate false).comp (B_inputs id'))
  have h2 : ComputableTidilyInPolyTime (fun C : Circuit => natCode C.gates.length)
      encCircuit encBits :=
    natCode_ptime.comp (unary_to_binary.comp ((length_list encGate).comp (B_gates id')))
  have h3 : ComputableTidilyInPolyTime (fun C : Circuit => (C.gates.map Gate.code).flatten)
      encCircuit encBits := bitsFlatten ((map B_gateCode_ptime).comp (B_gates id'))
  have h4 : ComputableTidilyInPolyTime (fun C : Circuit => natCode C.outputs.length)
      encCircuit encBits :=
    natCode_ptime.comp (unary_to_binary.comp ((length_list encNat).comp (B_outputs id')))
  have h5 : ComputableTidilyInPolyTime (fun C : Circuit => (C.outputs.map natCode).flatten)
      encCircuit encBits := bitsFlatten ((map natCode_ptime).comp (B_outputs id'))
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend h1 h2) h3) h4) h5

theorem B_encCircuit_length_ge_inputs (C : Circuit) : C.inputs ≤ (encCircuit C).length := by
  simp only [encCircuit, circTriple, Function.Embedding.coeFn_mk, encPair_apply,
    List.length_append, length_frame, encUnary_apply, List.length_replicate]
  omega

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def readManyG {α : Type} (rd : Bits → Option (α × Bits)) : ℕ → Bits → Option (List α × Bits)
  | 0, b => some ([], b)
  | n + 1, b => do
    let (a, rest) ← rd b
    let (as, tail) ← readManyG rd n rest
    pure (a :: as, tail)

def stepRM {α : Type} (rd : Bits → Option (α × Bits)) (o : Option (List α × Bits × ℕ)) :
    Option (List α × Bits × ℕ) :=
  o.elim none (fun s => if s.2.2 = 0 then some s else
    (rd s.2.1).elim none (fun p => some (s.1 ++ [p.1], p.2, s.2.2 - 1)))

theorem stepRM_none {α : Type} (rd : Bits → Option (α × Bits)) (f : ℕ) :
    (stepRM rd)^[f] none = none := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply]; exact ih

theorem stepRM_iter {α : Type} (rd : Bits → Option (α × Bits)) :
    ∀ (m f : ℕ) (acc : List α) (r : Bits), m ≤ f →
      (stepRM rd)^[f] (some (acc, r, m)) =
        (readManyG rd m r).map (fun q => (acc ++ q.1, q.2, 0)) := by
  intro m
  induction m with
  | zero =>
    intro f acc r _
    have : ∀ g : ℕ, (stepRM rd)^[g] (some (acc, r, 0)) = some (acc, r, 0) := by
      intro g
      induction g with
      | zero => rfl
      | succ g ih => rw [Function.iterate_succ_apply]; simpa [stepRM] using ih
    rw [this]; simp [readManyG]
  | succ m ih =>
    intro f acc r hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    simp only [stepRM, Option.elim, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rcases h : rd r with _ | ⟨a, r'⟩
    · simp [stepRM_none, readManyG, h]
    · simp only
      rw [ih f _ _ (by omega)]
      simp only [readManyG, h, Option.bind_eq_bind, Option.bind_some]
      rcases readManyG rd m r' with _ | ⟨as, t⟩ <;> simp

theorem readManyG_consume {α : Type} (rd : Bits → Option (α × Bits))
    (hrd : ∀ b a r, rd b = some (a, r) → r.length < b.length) :
    ∀ n b as t, readManyG rd n b = some (as, t) → n + t.length ≤ b.length := by
  intro n
  induction n with
  | zero => intro b as t h; simp [readManyG] at h; obtain ⟨-, rfl⟩ := h; simp
  | succ n ih =>
    intro b as t h
    simp only [readManyG, Option.bind_eq_bind] at h
    rcases h1 : rd b with _ | ⟨a, r⟩
    · simp [h1] at h
    · simp only [h1, Option.bind_some] at h
      rcases h2 : readManyG rd n r with _ | ⟨as', t'⟩
      · simp [h2] at h
      · simp only [h2, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have := ih r as' t' h2
        have := hrd b a r h1
        omega

def readManyImpl {α : Type} (rd : Bits → Option (α × Bits)) (p : ℕ × Bits) :
    Option (List α × Bits) :=
  if p.1 ≤ p.2.length then
    ((stepRM rd)^[p.2.length] (some ([], p.2, p.1))).map (fun s => (s.1, s.2.1))
  else none

theorem readManyImpl_eq {α : Type} (rd : Bits → Option (α × Bits))
    (hrd : ∀ b a r, rd b = some (a, r) → r.length < b.length) (p : ℕ × Bits) :
    readManyImpl rd p = readManyG rd p.1 p.2 := by
  unfold readManyImpl
  split_ifs with h
  · rw [stepRM_iter rd _ _ _ _ h]
    rcases readManyG rd p.1 p.2 with _ | ⟨as, t⟩ <;> simp
  · rcases h' : readManyG rd p.1 p.2 with _ | ⟨as, t⟩
    · rfl
    · have := readManyG_consume rd hrd _ _ _ _ h'; omega

theorem readManyG_ptime {α : Type} {encA : α ↪ List Bool} (rd : Bits → Option (α × Bits))
    (hrd : ComputableTidilyInPolyTime rd encBits (encOption (encPair encA encBits)))
    (c : ℕ)
    (hsz : ∀ b a r, rd b = some (a, r) → r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encA a)).length + c * r.length ≤ c * b.length) :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readManyG rd p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encA) encBits)) := by
  have hcons : ∀ b a r, rd b = some (a, r) → r.length < b.length := fun b a r h => (hsz b a r h).1
  have heq : (fun p : ℕ × Bits => readManyG rd p.1 p.2) = readManyImpl rd := by
    funext p; rw [readManyImpl_eq rd hcons]
  rw [heq]

  have hstep : ComputableTidilyInPolyTime (stepRM rd)
      (encOption (encPair (encList encA) (encPair encBits encNat)))
      (encOption (encPair (encList encA) (encPair encBits encNat))) := by
    unfold stepRM
    apply optionElimWithInput id' (const none)
    have hrd' : ComputableTidilyInPolyTime
        (fun q : Option (List α × Bits × ℕ) × (List α × Bits × ℕ) => rd q.2.2.1)
        (encPair (encOption (encPair (encList encA) (encPair encBits encNat)))
          (encPair (encList encA) (encPair encBits encNat)))
        (encOption (encPair encA encBits)) := hrd.comp (by fun_prop)
    refine ite_decide (decide_eq' (encB := encNat) (by fun_prop) (const 0)) (by fun_prop) ?_
    apply optionElimWithInput hrd' (const none)
    fun_prop
  unfold readManyImpl
  have hlenB : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2.length)
      (encPair encNat encBits) encUnary := by fun_prop
  have hlenN : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2.length)
      (encPair encNat encBits) encNat := unary_to_binary.comp hlenB
  have hinit : ComputableTidilyInPolyTime (fun p : ℕ × Bits => some (([] : List α), p.2, p.1))
      (encPair encNat encBits) (encOption (encPair (encList encA) (encPair encBits encNat))) := by
    fun_prop
  have hit := (iterate_spec (encIn := encPair encNat encBits) hlenB hinit hstep
    (fun x _ s => s = none ∨ ∃ acc r m, s = some (acc, r, m) ∧ m ≤ x.1 ∧
      (encList encA acc).length + c * r.length ≤ c * x.2.length ∧ r.length ≤ x.2.length)
    (fun x => Or.inr ⟨[], x.2, x.1, rfl, le_rfl, by simp, le_rfl⟩) ?_
    (size := fun x => (2 * c + 4) * ((encPair encNat encBits x).length + 1))
    (PolyBounded.of_forall_le (2 * c + 4) 1 (fun x => by simp)) ?_).1
  · have hmap : ComputableTidilyInPolyTime
        (fun x : ℕ × Bits => ((stepRM rd)^[x.2.length] (some ([], x.2, x.1))).elim none
          (fun s => some (s.1, s.2.1)))
        (encPair encNat encBits) (encOption (encPair (encList encA) encBits)) := by
      apply optionElimWithInput hit (const none)
      fun_prop
    have hcond : ComputableTidilyInPolyTime (fun x : ℕ × Bits => decide (x.1 ≤ x.2.length))
        (encPair encNat encBits) encBool := binary_le' (by fun_prop) hlenN
    have := ite_decide hcond hmap (const none)
    convert this using 2 with x
    split_ifs
    · rcases (stepRM rd)^[x.2.length] (some ([], x.2, x.1)) <;> rfl
    · rfl
  · intro x i s _ hs
    rcases hs with rfl | ⟨acc, r, m, rfl, hm, hlen, hr⟩
    · left; rfl
    · simp only [stepRM, Option.elim]
      split_ifs with h0
      · exact Or.inr ⟨acc, r, m, rfl, hm, hlen, hr⟩
      · rcases h : rd r with _ | ⟨a, r'⟩
        · left; rfl
        · right
          obtain ⟨h1, h2⟩ := hsz r a r' h
          refine ⟨acc ++ [a], r', m - 1, rfl, by omega, ?_, by omega⟩
          rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]
          have : c * r'.length ≤ c * r.length := Nat.mul_le_mul_left c h1.le
          omega
  · intro x i s _ hs
    rcases hs with rfl | ⟨acc, r, m, rfl, hm, hlen, hr⟩
    · simp
    · have hsz' : m.bits.length ≤ x.1.bits.length := by
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size hm
      simp only [encOption_some, encPair_apply, List.length_cons, List.length_append,
        length_frame, encNat_apply, encBits_apply]
      nlinarith

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem readUnary_inv : ∀ (b : Bits) (n : ℕ) (r : Bits), readUnary b = some (n, r) →
    b = List.replicate n true ++ false :: r
  | [], n, r, h => by simp [readUnary] at h
  | false :: bs, n, r, h => by
    simp only [readUnary, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | true :: bs, n, r, h => by
    rcases h1 : readUnary bs with _ | ⟨m, rest⟩
    · simp [readUnary, h1] at h
    · simp only [readUnary, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readUnary_inv bs m rest h1, List.replicate_succ, List.cons_append]

theorem readFrame_inv (b p r : Bits) (h : readFrame b = some (p, r)) :
    b = AMRangeAvoid.Characterization.frame p ++ r := by
  rcases h1 : readUnary b with _ | ⟨n, rest⟩
  · simp [readFrame, h1] at h
  · simp only [readFrame, h1, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hn
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [readUnary_inv b n rest h1]
    simp only [AMRangeAvoid.Characterization.frame, List.length_take, Nat.min_eq_left hn,
      List.append_assoc, List.singleton_append, List.cons_append, List.take_append_drop,
      List.nil_append]

theorem readNat_inv (b : Bits) (n : ℕ) (r : Bits) (h : readNat b = some (n, r)) :
    b = natCode n ++ r := by
  rcases h1 : readFrame b with _ | ⟨p, rest⟩
  · simp [readNat, h1] at h
  · simp only [readNat, h1, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hp
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [readFrame_inv b p rest h1, natCode, hp]

theorem natCode_length (n : ℕ) : (natCode n).length = 2 * n.bits.length + 1 := by
  simp only [natCode, AMRangeAvoid.Characterization.frame, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

theorem readNat_size (b : Bits) (n : ℕ) (r : Bits) (h : readNat b = some (n, r)) :
    r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encNat n)).length + 1 * r.length ≤ 1 * b.length := by
  rw [readNat_inv b n r h, List.length_append, natCode_length, length_frame, encNat_apply]
  omega

def rg0 (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  if rest = [] then none else some ((0, (if rest.getD 0 false then 1 else 0), 0), rest.tail)

def rg1 (k : ℕ) (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat rest).elim none (fun q => some ((k, q.1, 0), q.2))

def rg2 (k : ℕ) (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat rest).elim none (fun q => (readNat q.2).elim none (fun s => some ((k, q.1, s.1), s.2)))

def rgBody (p : ℕ × Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  if p.1 = 0 then rg0 p.2 else if p.1 = 1 then rg1 1 p.2 else if p.1 = 2 then rg1 2 p.2
  else if p.1 = 3 then rg2 3 p.2 else if p.1 = 4 then rg2 4 p.2 else none

def readGateT (b : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) := (readNat b).elim none rgBody

def readGateImpl (b : Bits) : Option (Gate × Bits) :=
  (readGateT b).elim none (fun q => some (gateOfTriple q.1, q.2))

theorem readGate_eq (b : Bits) : readGate b = readGateImpl b := by
  unfold readGate readGateImpl readGateT
  rcases h : readNat b with _ | ⟨tag, rest⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
    rcases tag with _ | _ | _ | _ | _ | tag
    · rcases rest with _ | ⟨v, tail⟩
      · rfl
      · cases v <;> rfl
    · simp only [rgBody, rg1]
      rcases readNat rest with _ | ⟨i, t⟩ <;> rfl
    · simp only [rgBody, rg1]
      rcases readNat rest with _ | ⟨i, t⟩ <;> rfl
    · simp only [rgBody, rg2]
      rcases h2 : readNat rest with _ | ⟨i, t⟩
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
        rcases readNat t with _ | ⟨j, t'⟩ <;> rfl
    · simp only [rgBody, rg2]
      rcases h2 : readNat rest with _ | ⟨i, t⟩
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
        rcases readNat t with _ | ⟨j, t'⟩ <;> rfl
    · simp [rgBody]

theorem readGate_inv (b : Bits) (g : Gate) (r : Bits) (h : readGate b = some (g, r)) :
    b = g.code ++ r := by
  rw [readGate_eq] at h
  unfold readGateImpl readGateT at h
  rcases h1 : readNat b with _ | ⟨tag, rest⟩
  · simp [h1] at h
  rw [readNat_inv b tag rest h1]
  simp only [h1, Option.elim_some] at h
  rcases tag with _ | _ | _ | _ | _ | tag
  · rcases rest with _ | ⟨v, tail⟩
    · simp [rgBody, rg0] at h
    · cases v <;> simp [rgBody, rg0, gateOfTriple] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg1, h2] at h
    · simp [rgBody, rg1, h2, gateOfTriple] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readNat_inv rest i t h2]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg1, h2] at h
    · simp [rgBody, rg1, h2, gateOfTriple] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readNat_inv rest i t h2]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg2, h2] at h
    · rcases h3 : readNat t with _ | ⟨j, t'⟩
      · simp [rgBody, rg2, h2, h3] at h
      · simp [rgBody, rg2, h2, h3, gateOfTriple] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [readNat_inv rest i t h2, readNat_inv t j t' h3]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg2, h2] at h
    · rcases h3 : readNat t with _ | ⟨j, t'⟩
      · simp [rgBody, rg2, h2, h3] at h
      · simp [rgBody, rg2, h2, h3, gateOfTriple] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [readNat_inv rest i t h2, readNat_inv t j t' h3]; simp [Gate.code]
  · simp [rgBody] at h

theorem bits_len_1 : (Nat.bits 1).length = 1 := by rw [Nat.one_bits]; rfl
theorem bits_len_2 : (Nat.bits 2).length = 2 := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, Nat.bit0_bits 1 (by decide), Nat.one_bits]; rfl
theorem bits_len_3 : (Nat.bits 3).length = 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, Nat.bit1_bits, Nat.one_bits]; rfl
theorem bits_len_4 : (Nat.bits 4).length = 3 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.bit0_bits 2 (by decide), List.length_cons, bits_len_2]

theorem gate_size (g : Gate) : 2 * (encGate g).length + 1 ≤ 5 * g.code.length := by
  cases g with
  | const v =>
    cases v <;> simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_1]
  | input i =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_1] <;> omega
  | neg i =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_2] <;> omega
  | conj i j =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_3] <;> omega
  | disj i j =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_4] <;> omega

theorem gate_code_pos (g : Gate) : 0 < g.code.length := by
  cases g <;> simp [Gate.code, natCode_length]

theorem readGate_size (b : Bits) (g : Gate) (r : Bits) (h : readGate b = some (g, r)) :
    r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encGate g)).length + 5 * r.length ≤ 5 * b.length := by
  rw [readGate_inv b g r h, List.length_append, length_frame]
  have := gate_size g
  have := gate_code_pos g
  constructor <;> omega

theorem rg0_ptime : ComputableTidilyInPolyTime rg0 encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg0
  have hv : ComputableTidilyInPolyTime (fun rest : Bits => if rest.getD 0 false then 1 else 0)
      encBits encNat :=
    ComputableTidilyInPolyTime.cond (bitsGetDWithInput id' (const 0) false) (const 1) (const 0)
  have ht : ComputableTidilyInPolyTime
      (fun rest : Bits => ((0, (if rest.getD 0 false then 1 else 0), 0), rest.tail))
      encBits (encPair encNat3 encBits) :=
    ((const 0).prod (hv.prod (const 0))).prod bitsTail
  exact ite_decide (decide_eq' (encB := encBits) id' (const [])) (const none)
    ((optionSome _).comp ht)

theorem rg1_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (rg1 k) encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg1
  have hb : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => some ((k, p.2.1, 0), p.2.2))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((const k).prod (((fst _ _).comp (snd _ _)).prod (const 0))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readNat_ptime (const none) hb

theorem rg2_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (rg2 k) encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg2
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (Bits × (ℕ × Bits)) × (ℕ × Bits) => some ((k, p.1.2.1, p.2.1), p.2.2))
      (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
      (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((const k).prod
      (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))).prod
      ((snd _ _).comp (snd _ _)))
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun s => some ((k, p.2.1, s.1), s.2)))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb2
  exact optionElimWithInput readNat_ptime (const none) hb

theorem rgBody_ptime :
    ComputableTidilyInPolyTime rgBody (encPair encNat encBits) (encOption (encPair encNat3 encBits)) := by
  unfold rgBody
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.1) (encPair encNat encBits) encNat :=
    fst _ _
  have hr : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2) (encPair encNat encBits) encBits :=
    snd _ _
  exact B_ifTag 0 ht (rg0_ptime.comp hr) (B_ifTag 1 ht ((rg1_ptime 1).comp hr)
    (B_ifTag 2 ht ((rg1_ptime 2).comp hr) (B_ifTag 3 ht ((rg2_ptime 3).comp hr)
      (B_ifTag 4 ht ((rg2_ptime 4).comp hr) (const none)))))

theorem readGateT_ptime :
    ComputableTidilyInPolyTime readGateT encBits (encOption (encPair encNat3 encBits)) := by
  unfold readGateT
  exact optionElimWithInput (body := fun _ p => rgBody p) readNat_ptime (const none)
    (rgBody_ptime.comp (snd _ _))

theorem readGate_ptime :
    ComputableTidilyInPolyTime readGate encBits (encOption (encPair encGate encBits)) := by
  have e : readGate = readGateImpl := funext readGate_eq
  rw [e]; unfold readGateImpl
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × ((ℕ × ℕ × ℕ) × Bits) => some (gateOfTriple p.2.1, p.2.2))
      (encPair encBits (encPair encNat3 encBits)) (encOption (encPair encGate encBits)) :=
    (optionSome _).comp ((A_gateOfTriple_ptime.comp ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readGateT_ptime (const none) hb

theorem readGates_eq (n : ℕ) (b : Bits) : readGates n b = readManyG readGate n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [readGates, readManyG, ih]

theorem readNats_eq (n : ℕ) (b : Bits) : readNats n b = readManyG readNat n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [readNats, readManyG, ih]

theorem readGates_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readGates p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encGate) encBits)) := by
  simp only [readGates_eq]
  exact readManyG_ptime readGate readGate_ptime 5 readGate_size

theorem readNats_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readNats p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encNat) encBits)) := by
  simp only [readNats_eq]
  exact readManyG_ptime readNat readNat_ptime 1 readNat_size

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def cs1 (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if p.1.any id then none else some (p.1.length, p.2))

def cs2 (x : ℕ × Bits) : Option ((ℕ × List Gate) × Bits) :=
  (readNat x.2).elim none (fun q => (readGates q.1 q.2).elim none (fun r => some ((x.1, r.1), r.2)))

def cs3 (y : (ℕ × List Gate) × Bits) : Option (Circuit × Bits) :=
  (readNat y.2).elim none (fun q => (readNats q.1 q.2).elim none (fun r =>
    if (Circuit.mk y.1.1 y.1.2 r.1).valid then some (Circuit.mk y.1.1 y.1.2 r.1, r.2) else none))

def readCircuitImpl (b : Bits) : Option (Circuit × Bits) :=
  ((cs1 b).elim none cs2).elim none cs3

theorem readCircuit_eq (b : Bits) : readCircuit b = readCircuitImpl b := by
  unfold readCircuit readCircuitImpl cs1 cs2 cs3
  rcases h1 : readFrame b with _ | ⟨slots, rest⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
  by_cases ha : slots.any id = true
  · simp [ha]
  simp only [ha, Bool.false_eq_true, if_false, Option.elim_some, Option.bind_eq_bind]
  rcases h2 : readNat rest with _ | ⟨ng, rest2⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h3 : readGates ng rest2 with _ | ⟨gs, rest3⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h4 : readNat rest3 with _ | ⟨no, rest4⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h5 : readNats no rest4 with _ | ⟨os, rest5⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  split <;> rfl

theorem cs1_ptime : ComputableTidilyInPolyTime cs1 encBits (encOption (encPair encUnary encBits)) := by
  unfold cs1
  have hany : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1.any id)
      (encPair encBits (encPair encBits encBits)) encBool :=
    bitsAnyWithInput (test := fun _ v => v) ((fst _ _).comp (snd _ _)) (snd _ _)
  have hs : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => some (p.2.1.length, p.2.2))
      (encPair encBits (encPair encBits encBits)) (encOption (encPair encUnary encBits)) :=
    (optionSome _).comp ((length_bits.comp ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readFrame_ptime (const none)
    (ComputableTidilyInPolyTime.cond hany (const none) hs)

theorem cs2_ptime : ComputableTidilyInPolyTime cs2 (encPair encUnary encBits)
    (encOption (encPair (encPair encUnary (encList encGate)) encBits)) := by
  unfold cs2
  have hb2 : ComputableTidilyInPolyTime
      (fun p : ((ℕ × Bits) × (ℕ × Bits)) × (List Gate × Bits) => some ((p.1.1.1, p.2.1), p.2.2))
      (encPair (encPair (encPair encUnary encBits) (encPair encNat encBits))
        (encPair (encList encGate) encBits))
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    (optionSome _).comp ((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod
      ((fst _ _).comp (snd _ _))).prod ((snd _ _).comp (snd _ _)))
  have hb : ComputableTidilyInPolyTime
      (fun p : (ℕ × Bits) × (ℕ × Bits) =>
        (readGates p.2.1 p.2.2).elim none (fun r => some ((p.1.1, r.1), r.2)))
      (encPair (encPair encUnary encBits) (encPair encNat encBits))
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    optionElimWithInput (readGates_ptime.comp (snd _ _)) (const none) hb2
  exact optionElimWithInput (readNat_ptime.comp (snd _ _)) (const none) hb

theorem cs3_ptime : ComputableTidilyInPolyTime cs3 (encPair (encPair encUnary (encList encGate)) encBits)
    (encOption (encPair encCircuit encBits)) := by
  unfold cs3
  have hC : ComputableTidilyInPolyTime
      (fun p : (((ℕ × List Gate) × Bits) × (ℕ × Bits)) × (List ℕ × Bits) =>
        Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1)
      (encPair (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
        (encPair (encList encNat) encBits)) encCircuit :=
    A_circMk_ptime.comp ((((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))).prod
      (((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod ((fst _ _).comp (snd _ _))))
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (((ℕ × List Gate) × Bits) × (ℕ × Bits)) × (List ℕ × Bits) =>
        if (Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1).valid then
          some (Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1, p.2.2) else none)
      (encPair (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
        (encPair (encList encNat) encBits)) (encOption (encPair encCircuit encBits)) :=
    ComputableTidilyInPolyTime.cond (B_circuitValid_ptime.comp hC)
      ((optionSome _).comp (hC.prod ((snd _ _).comp (snd _ _)))) (const none)
  have hb : ComputableTidilyInPolyTime
      (fun p : ((ℕ × List Gate) × Bits) × (ℕ × Bits) =>
        (readNats p.2.1 p.2.2).elim none (fun r =>
          if (Circuit.mk p.1.1.1 p.1.1.2 r.1).valid then
            some (Circuit.mk p.1.1.1 p.1.1.2 r.1, r.2) else none))
      (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
      (encOption (encPair encCircuit encBits)) :=
    optionElimWithInput (readNats_ptime.comp (snd _ _)) (const none) hb2
  exact optionElimWithInput (readNat_ptime.comp (snd _ _)) (const none) hb

theorem B_readCircuit_ptime :
    ComputableTidilyInPolyTime readCircuit encBits (encOption (encPair encCircuit encBits)) := by
  have e : readCircuit = readCircuitImpl := funext readCircuit_eq
  rw [e]; unfold readCircuitImpl
  have h12 : ComputableTidilyInPolyTime (fun b => (cs1 b).elim none cs2) encBits
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    optionElimWithInput (body := fun _ x => cs2 x) cs1_ptime (const none) (cs2_ptime.comp (snd _ _))
  exact optionElimWithInput (body := fun _ y => cs3 y) h12 (const none) (cs3_ptime.comp (snd _ _))

theorem decodeCircuit_eq (b : Bits) :
    decodeCircuit b = (readCircuit b).elim none (fun p => if p.2 = [] then some p.1 else none) := by
  unfold decodeCircuit
  rcases readCircuit b with _ | ⟨C, rest⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]; rfl

theorem B_decodeCircuit_ptime :
    ComputableTidilyInPolyTime decodeCircuit encBits (encOption encCircuit) := by
  have e : decodeCircuit = fun b =>
      (readCircuit b).elim none (fun p => if p.2 = [] then some p.1 else none) :=
    funext decodeCircuit_eq
  rw [e]
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × (Circuit × Bits) => if p.2.2 = [] then some p.2.1 else none)
      (encPair encBits (encPair encCircuit encBits)) (encOption encCircuit) :=
    ite_decide (decide_eq' (encB := encBits) ((snd _ _).comp (snd _ _)) (const []))
      ((optionSome _).comp ((fst _ _).comp (snd _ _))) (const none)
  exact optionElimWithInput (body := fun _ p => if p.2 = [] then some p.1 else none)
    B_readCircuit_ptime (const none) hb

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem S_n {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).n) encIn encNat :=
  ((fst _ _).comp A_sslbTuple_ptime).comp hf
theorem S_w {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).witness) encIn encNat :=
  (((fst _ _).comp (snd _ _)).comp A_sslbTuple_ptime).comp hf
theorem S_t {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).threshold) encIn encNat :=
  (((fst _ _).comp ((snd _ _).comp (snd _ _))).comp A_sslbTuple_ptime).comp hf
theorem S_P {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).membership) encIn encCircuit :=
  (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).comp A_sslbTuple_ptime).comp hf
theorem S_C {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).cover) encIn encCircuit :=
  (((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).comp A_sslbTuple_ptime).comp hf

theorem B_sslbCode_ptime : ComputableTidilyInPolyTime SSLBInstance.code encSSLB encBits := by
  have h := bitsAppend (bitsAppend (bitsAppend (bitsAppend (natCode_ptime.comp (S_n id'))
    (natCode_ptime.comp (S_w id'))) (natCode_ptime.comp (S_t id')))
    (B_circuitCode_ptime.comp (S_P id'))) (B_circuitCode_ptime.comp (S_C id'))
  exact h

theorem ceilLog2_eq (τ : ℕ) : ceilLog2 τ = if τ ≤ 1 then 0 else Nat.log 2 (τ - 1) + 1 := by
  unfold ceilLog2
  split_ifs with h
  · exact Nat.clog_of_right_le_one h 2
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (τ - 1)
    have h2 := Nat.pow_log_le_self 2 (x := τ - 1) (by omega)
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]
      rw [Nat.succ_eq_add_one] at h1
      omega
    · by_contra hc
      have : Nat.clog 2 τ ≤ Nat.log 2 (τ - 1) := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at this
      omega

theorem ceilLog2_ptime : ComputableTidilyInPolyTime ceilLog2 encNat encNat := by
  have e : ceilLog2 = fun τ => if τ ≤ 1 then 0 else Nat.log 2 (τ - 1) + 1 := funext ceilLog2_eq
  rw [e]
  exact ite_decide (binary_le' id' (const 1)) (const 0)
    (binary_add' (unary_to_binary.comp (binary_log_two.comp (binary_sub' id' (const 1)))) (const 1))

theorem sslbValid_eq (I : SSLBInstance) : I.valid =
    (decide (0 < I.threshold) && decide (I.membership.inputs = I.n + I.witness) &&
      decide (I.membership.outputs.length = 1) && decide (I.cover.inputs = ceilLog2 I.threshold) &&
      decide (I.cover.outputs.length = I.n) && I.membership.valid && I.cover.valid) := by
  unfold SSLBInstance.valid
  simp only [Bool.decide_and, Bool.and_assoc]

theorem B_sslbValid_ptime : ComputableTidilyInPolyTime SSLBInstance.valid encSSLB encBool := by
  have e : SSLBInstance.valid = fun I =>
      (decide (0 < I.threshold) && decide (I.membership.inputs = I.n + I.witness) &&
      decide (I.membership.outputs.length = 1) && decide (I.cover.inputs = ceilLog2 I.threshold) &&
      decide (I.cover.outputs.length = I.n) && I.membership.valid && I.cover.valid) :=
    funext sslbValid_eq
  rw [e]
  have hn := S_n (id' (encIn := encSSLB))
  have hw := S_w (id' (encIn := encSSLB))
  have ht := S_t (id' (encIn := encSSLB))
  have hP := S_P (id' (encIn := encSSLB))
  have hC := S_C (id' (encIn := encSSLB))
  have c1 := binary_lt' (const 0) ht
  have c2 := decide_eq' (encB := encNat) (unary_to_binary.comp (B_inputs hP)) (binary_add' hn hw)
  have c3 := decide_eq' (encB := encNat)
    (unary_to_binary.comp ((length_list encNat).comp (B_outputs hP))) (const 1)
  have c4 := decide_eq' (encB := encNat) (unary_to_binary.comp (B_inputs hC)) (ceilLog2_ptime.comp ht)
  have c5 := decide_eq' (encB := encNat)
    (unary_to_binary.comp ((length_list encNat).comp (B_outputs hC))) hn
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' c1 c2) c3) c4) c5)
    (B_circuitValid_ptime.comp hP)) (B_circuitValid_ptime.comp hC)

def ds1 (b : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat b).elim none (fun p => (readNat p.2).elim none (fun q =>
    (readNat q.2).elim none (fun r => some ((p.1, q.1, r.1), r.2))))

def ds2 (x : (ℕ × ℕ × ℕ) × Bits) : Option (((ℕ × ℕ × ℕ) × Circuit) × Bits) :=
  (readCircuit x.2).elim none (fun p => some ((x.1, p.1), p.2))

def ds3 (y : ((ℕ × ℕ × ℕ) × Circuit) × Bits) : Option SSLBInstance :=
  (readCircuit y.2).elim none (fun p =>
    if (p.2.isEmpty && (SSLBInstance.mk y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.1.2 p.1).valid) then
      some (SSLBInstance.mk y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.1.2 p.1) else none)

def decodeSSLBImpl (b : Bits) : Option SSLBInstance := ((ds1 b).elim none ds2).elim none ds3

theorem decodeSSLB_eq (b : Bits) : decodeSSLB b = decodeSSLBImpl b := by
  unfold decodeSSLB decodeSSLBImpl ds1 ds2 ds3
  rcases h1 : readNat b with _ | ⟨n, r1⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
  rcases h2 : readNat r1 with _ | ⟨w, r2⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h3 : readNat r2 with _ | ⟨τ, r3⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h4 : readCircuit r3 with _ | ⟨P, r4⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h5 : readCircuit r4 with _ | ⟨C, r5⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  by_cases hr : r5 = []
  · subst hr; simp
  · have : r5.isEmpty = false := by simpa using hr
    simp [hr, this]

theorem ds1_ptime : ComputableTidilyInPolyTime ds1 encBits (encOption (encPair encNat3 encBits)) := by
  unfold ds1
  have hb3 : ComputableTidilyInPolyTime
      (fun p : ((Bits × (ℕ × Bits)) × (ℕ × Bits)) × (ℕ × Bits) =>
        some ((p.1.1.2.1, p.1.2.1, p.2.1), p.2.2))
      (encPair (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
        (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))).prod
      (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))).prod
      ((snd _ _).comp (snd _ _)))
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (Bits × (ℕ × Bits)) × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun r => some ((p.1.2.1, p.2.1, r.1), r.2)))
      (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
      (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb3
  have hb1 : ComputableTidilyInPolyTime
      (fun p : Bits × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun q => (readNat q.2).elim none
          (fun r => some ((p.2.1, q.1, r.1), r.2))))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb2
  exact optionElimWithInput readNat_ptime (const none) hb1

theorem ds2_ptime : ComputableTidilyInPolyTime ds2 (encPair encNat3 encBits)
    (encOption (encPair (encPair encNat3 encCircuit) encBits)) := by
  unfold ds2
  have hb : ComputableTidilyInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × Bits) × (Circuit × Bits) => some ((p.1.1, p.2.1), p.2.2))
      (encPair (encPair encNat3 encBits) (encPair encCircuit encBits))
      (encOption (encPair (encPair encNat3 encCircuit) encBits)) :=
    (optionSome _).comp ((((fst _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput (B_readCircuit_ptime.comp (snd _ _)) (const none) hb

theorem ds3_ptime : ComputableTidilyInPolyTime ds3 (encPair (encPair encNat3 encCircuit) encBits)
    (encOption encSSLB) := by
  unfold ds3
  have hI : ComputableTidilyInPolyTime
      (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) =>
        SSLBInstance.mk p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.2.1)
      (encPair (encPair (encPair encNat3 encCircuit) encBits) (encPair encCircuit encBits)) encSSLB := by
    have hx : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits))
        (encPair encNat (encPair encNat encNat)) :=
      (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hn : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (fst encNat (encPair encNat encNat)).comp hx
    have hy : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) (encPair encNat encNat) :=
      (snd encNat (encPair encNat encNat)).comp hx
    have hw : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (fst encNat encNat).comp hy
    have ht : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (snd encNat encNat).comp hy
    have hP : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encCircuit :=
      (snd (encPair encNat (encPair encNat encNat)) encCircuit).comp ((fst _ _).comp (fst _ _))
    have hC : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.2.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encCircuit :=
      (fst encCircuit encBits).comp (snd _ _)
    have h5 := hn.prod (hw.prod (ht.prod (hP.prod hC)))
    exact h5.of_enc_eq (encD := encSSLB) (fun _ => rfl)
  have hc := bool_and' (bitsIsEmpty.comp ((snd _ _).comp (snd _ _))) (B_sslbValid_ptime.comp hI)
  have hb := ComputableTidilyInPolyTime.cond hc ((optionSome _).comp hI) (const none)
  exact optionElimWithInput (B_readCircuit_ptime.comp (snd _ _)) (const none) hb

theorem B_decodeSSLB_ptime : ComputableTidilyInPolyTime decodeSSLB encBits (encOption encSSLB) := by
  have e : decodeSSLB = decodeSSLBImpl := funext decodeSSLB_eq
  rw [e]; unfold decodeSSLBImpl
  have h12 : ComputableTidilyInPolyTime (fun b => (ds1 b).elim none ds2) encBits
      (encOption (encPair (encPair encNat3 encCircuit) encBits)) :=
    optionElimWithInput (body := fun _ x => ds2 x) ds1_ptime (const none) (ds2_ptime.comp (snd _ _))
  exact optionElimWithInput (body := fun _ y => ds3 y) h12 (const none) (ds3_ptime.comp (snd _ _))

end AMRangeAvoid.Characterization.Aux.CODEC

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM

theorem gateTriple_ptime : ComputableTidilyInPolyTime gateTriple encGate encNat3 :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_gateTriple_ptime
theorem gateOfTriple_ptime : ComputableTidilyInPolyTime gateOfTriple encNat3 encGate :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_gateOfTriple_ptime
theorem circTriple_ptime : ComputableTidilyInPolyTime circTriple encCircuit encCircTriple :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_circTriple_ptime
theorem circMk_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × List Gate × List ℕ => Circuit.mk p.1 p.2.1 p.2.2)
      encCircTriple encCircuit :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_circMk_ptime
theorem sslbTuple_ptime : ComputableTidilyInPolyTime sslbTuple encSSLB encSSLBTuple :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_sslbTuple_ptime
theorem sslbMk_ptime :
    ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ × ℕ × Circuit × Circuit => SSLBInstance.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encSSLBTuple encSSLB :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_sslbMk_ptime

theorem gateCode_ptime : ComputableTidilyInPolyTime Gate.code encGate encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_gateCode_ptime
theorem circuitCode_ptime : ComputableTidilyInPolyTime Circuit.code encCircuit encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitCode_ptime
theorem readCircuit_ptime :
    ComputableTidilyInPolyTime readCircuit encBits (encOption (encPair encCircuit encBits)) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_readCircuit_ptime
theorem decodeCircuit_ptime :
    ComputableTidilyInPolyTime decodeCircuit encBits (encOption encCircuit) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_decodeCircuit_ptime
theorem circuitValid_ptime : ComputableTidilyInPolyTime Circuit.valid encCircuit encBool :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitValid_ptime
theorem circuitEval_ptime :
    ComputableTidilyInPolyTime (fun p : Circuit × Bits => p.1.eval p.2)
      (encPair encCircuit encBits) encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitEval_ptime
theorem sslbCode_ptime : ComputableTidilyInPolyTime SSLBInstance.code encSSLB encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_sslbCode_ptime
theorem sslbValid_ptime : ComputableTidilyInPolyTime SSLBInstance.valid encSSLB encBool :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_sslbValid_ptime
theorem decodeSSLB_ptime : ComputableTidilyInPolyTime decodeSSLB encBits (encOption encSSLB) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_decodeSSLB_ptime

theorem encCircuit_length_ge_inputs (C : Circuit) : C.inputs ≤ (encCircuit C).length :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_encCircuit_length_ge_inputs C

end AMRangeAvoid.Characterization.Clib

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPP

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

theorem gconj {γ : Type} {e : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) (hb : ComputableTidilyInPolyTime b e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.conj (a x) (b x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((3 : ℕ), a x, b x)) e encNat3 :=
    (const 3).prod ((unary_to_binary.comp ha).prod (unary_to_binary.comp hb))
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((3 : ℕ), a x, b x)) = fun x => Gate.conj (a x) (b x) := by
    funext x; rfl
  rw [heq] at h2; exact h2

theorem gdisj {γ : Type} {e : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) (hb : ComputableTidilyInPolyTime b e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.disj (a x) (b x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((4 : ℕ), a x, b x)) e encNat3 :=
    (const 4).prod ((unary_to_binary.comp ha).prod (unary_to_binary.comp hb))
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((4 : ℕ), a x, b x)) = fun x => Gate.disj (a x) (b x) := by
    funext x; rfl
  rw [heq] at h2; exact h2

theorem ginput {γ : Type} {e : γ ↪ List Bool} {a : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.input (a x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((1 : ℕ), a x, (0 : ℕ))) e encNat3 :=
    (const 1).prod ((unary_to_binary.comp ha).prod (const 0))
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((1 : ℕ), a x, (0 : ℕ))) = fun x => Gate.input (a x) := by
    funext x; rfl
  rw [heq] at h2; exact h2

theorem gneg {γ : Type} {e : γ ↪ List Bool} {a : γ → ℕ}
    (ha : ComputableTidilyInPolyTime a e encUnary) :
    ComputableTidilyInPolyTime (fun x => Gate.neg (a x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((2 : ℕ), a x, (0 : ℕ))) e encNat3 :=
    (const 2).prod ((unary_to_binary.comp ha).prod (const 0))
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((2 : ℕ), a x, (0 : ℕ))) = fun x => Gate.neg (a x) := by
    funext x; rfl
  rw [heq] at h2; exact h2

theorem gconstb {γ : Type} {e : γ ↪ List Bool} {b : γ → Bool}
    (hb : ComputableTidilyInPolyTime b e encBool) :
    ComputableTidilyInPolyTime (fun x => Gate.const (b x)) e encGate := by
  have h : ComputableTidilyInPolyTime (fun x => ((0 : ℕ), (b x).toNat, (0 : ℕ))) e encNat3 :=
    (const 0).prod ((unary_to_binary.comp (bool_toUnary.comp hb)).prod (const 0))
  have h2 := gateOfTriple_ptime.comp h
  have heq : (gateOfTriple ∘ fun x => ((0 : ℕ), (b x).toNat, (0 : ℕ))) = fun x => Gate.const (b x) := by
    funext x; simp only [Function.comp_apply]; cases b x <;> rfl
  rw [heq] at h2; exact h2

abbrev e3 : ℕ × ℕ × ℕ ↪ List Bool := encPair encUnary (encPair encUnary encUnary)

variable (M : LM)

def litIdx : List (Option (Fin M.K × Fin M.D)) :=
  none :: (List.finRange M.K).flatMap fun k => (List.finRange M.D).map fun d => some (k, d)

def litOf (H : ℕ) (v : M.View) : Option (Fin M.K × Fin M.D) → Src
  | none => Src.old v.1.val
  | some (k, d) => if d.val < H then Src.old (cellOff M H k d.val (v.2 k d))
      else Src.const (decide (v.2 k d = none))

theorem lits_eq (H : ℕ) (v : M.View) : lits M H v = (litIdx M).map (litOf M H v) := by
  simp [lits, litIdx, litOf, List.map_flatMap, Function.comp_def]

theorem res_const (n P : ℕ) (b : Bool) : (Src.const b).res n P = if b then n + 1 else n := by
  cases b <;> rfl

theorem litRes_ptime (v : M.View) (o : Option (Fin M.K × Fin M.D)) :
    ComputableTidilyInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ =>
      (litOf M x.2.1 v o).res x.1 x.2.2.1) (encPair encUnary e3) encUnary := by
  rcases o with _ | ⟨k, d⟩
  · simp only [litOf, Src.res]; fun_prop
  · have : (fun x : ℕ × ℕ × ℕ × ℕ => (litOf M x.2.1 v (some (k, d))).res x.1 x.2.2.1) =
        fun x => if d.val < x.2.1 then x.2.2.1 + cellOff M x.2.1 k d.val (v.2 k d)
          else (if decide (v.2 k d = none) then x.1 + 1 else x.1) := by
      funext x; simp only [litOf]; split_ifs <;> simp_all [Src.res]
    rw [this]; unfold cellOff; fun_prop

end AMRangeAvoid.Characterization.Aux.COMP.COMPP

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPP

open AMRangeAvoid.Characterization

theorem zipIdx_eq_of {α : Type} (l : List α) (l' : List (α × ℕ))
    (h1 : l'.map Prod.fst = l) (h2 : l'.map Prod.snd = List.range l.length) : l.zipIdx = l' := by
  rw [List.zipIdx_eq_zip_range', ← List.range_eq_range', ← h2, ← h1]
  have := List.zip_unzip l'
  simpa [List.unzip_fst, List.unzip_snd] using this

theorem flat2 (a b c : ℕ) :
    (List.range a).flatMap (fun i => (List.range b).map (fun j => c + i * b + j)) =
      (List.range (a * b)).map (c + ·) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append,
      List.map_map]
    simp [Function.comp_def, Nat.add_assoc]

theorem finRange_flatMap {β : Type} (K : ℕ) (g : ℕ → List β) :
    (List.finRange K).flatMap (fun k => g k.val) = (List.range K).flatMap g := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

variable (M : LM)

def cfgWiresIdx (H : ℕ) : List (CW M × ℕ) :=
  (List.finRange M.nq).map (fun q => (CW.ctrl q, q.val)) ++
    (List.finRange M.K).flatMap fun k => (List.range H).flatMap fun i =>
      (syms M.A).map fun s => (CW.cell k i s, cellOff M H k i s)

theorem syms_symIdx (A : ℕ) : (syms A).map symIdx = List.range (A + 1) := by
  simp [syms, List.range_succ, symIdx, Function.comp_def, List.map_coe_finRange_eq_range]

theorem cfgWiresIdx_snd (H : ℕ) :
    (cfgWiresIdx M H).map Prod.snd = List.range (cfgSize M H) := by
  have hin : ∀ (k i : ℕ), (syms M.A).map (fun s => M.nq + (k * H + i) * (M.A + 1) + symIdx s) =
      (List.range (M.A + 1)).map (fun j => (M.nq + k * (H * (M.A + 1))) + i * (M.A + 1) + j) := by
    intro k i
    rw [← syms_symIdx, List.map_map]
    congr 1; funext s; simp only [Function.comp_apply]; ring
  simp only [cfgWiresIdx, List.map_append, List.map_map, List.map_flatMap, Function.comp_def,
    cellOff]
  rw [List.map_coe_finRange_eq_range]
  rw [finRange_flatMap M.K (fun k => (List.range H).flatMap fun i =>
    (syms M.A).map fun s => M.nq + (k * H + i) * (M.A + 1) + symIdx s)]
  simp only [hin]
  rw [show (fun k => (List.range H).flatMap fun i => (List.range (M.A + 1)).map
      (fun j => (M.nq + k * (H * (M.A + 1))) + i * (M.A + 1) + j)) =
      fun k => (List.range (H * (M.A + 1))).map (fun j => M.nq + k * (H * (M.A + 1)) + j) from by
    funext k; rw [flat2]]
  rw [flat2, cfgSize, List.range_add]
  congr 2
  ring_nf

theorem cfgWiresIdx_fst (H : ℕ) : (cfgWiresIdx M H).map Prod.fst = cfgWires M H := by
  simp [cfgWiresIdx, cfgWires, List.map_flatMap, Function.comp_def]

theorem cfgWires_length (H : ℕ) : (cfgWires M H).length = cfgSize M H := by
  rw [← cfgWiresIdx_fst, List.length_map, ← List.length_map (f := Prod.snd), cfgWiresIdx_snd,
    List.length_range]

theorem cfgWires_zipIdx (H : ℕ) : (cfgWires M H).zipIdx = cfgWiresIdx M H :=
  zipIdx_eq_of _ _ (cfgWiresIdx_fst M H) (by rw [cfgWires_length, cfgWiresIdx_snd])

end AMRangeAvoid.Characterization.Aux.COMP.COMPP

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPP

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

attribute [fun_prop] gconj gdisj ginput gneg gconstb

variable (M : LM)

theorem litRes' {γ : Type} {e : γ ↪ List Bool} {n H P : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n e encUnary) (hH : ComputableTidilyInPolyTime H e encUnary)
    (hP : ComputableTidilyInPolyTime P e encUnary) (v : M.View) (o : Option (Fin M.K × Fin M.D)) :
    ComputableTidilyInPolyTime (fun x => (litOf M (H x) v o).res (n x) (P x)) e encUnary := by
  rcases o with _ | ⟨k, d⟩
  · simp only [litOf, Src.res]; fun_prop
  · have : (fun x => (litOf M (H x) v (some (k, d))).res (n x) (P x)) =
        fun x => if d.val < H x then P x + cellOff M (H x) k d.val (v.2 k d)
          else (if decide (v.2 k d = none) then n x + 1 else n x) := by
      funext x; simp only [litOf]; split_ifs <;> simp_all [Src.res]
    rw [this]; unfold cellOff; fun_prop

theorem xsrcCtrl (H n P : ℕ) (v : M.View) (q : Fin M.nq) :
    (xsrc M H v (CW.ctrl q)).res n P =
      if decide ((M.step v.1 v.2).1 = q) then n + 1 else n := by
  simp only [xsrc]; exact res_const n P _

theorem xsrcCell (H n P i : ℕ) (v : M.View) (k : Fin M.K) (s : Option (Fin M.A)) :
    (xsrc M H v (CW.cell k i s)).res n P =
      if i < ((M.step v.1 v.2).2.2 k).length then
        (if ((M.step v.1 v.2).2.2 k).map (fun a => decide (s = some a)) |>.getD i false
          then n + 1 else n)
      else if i - ((M.step v.1 v.2).2.2 k).length + (M.step v.1 v.2).2.1 k < H then
        P + cellOff M H k (i - ((M.step v.1 v.2).2.2 k).length + (M.step v.1 v.2).2.1 k) s
      else (if decide (s = none) then n + 1 else n) := by
  simp only [xsrc]
  split_ifs <;>
    simp_all [Src.res, List.getD_eq_getElem?_getD]

theorem xsrcCell' {γ : Type} {e : γ ↪ List Bool} {n H P i : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n e encUnary) (hH : ComputableTidilyInPolyTime H e encUnary)
    (hP : ComputableTidilyInPolyTime P e encUnary) (hi : ComputableTidilyInPolyTime i e encUnary)
    (v : M.View) (k : Fin M.K) (s : Option (Fin M.A)) :
    ComputableTidilyInPolyTime (fun x => (xsrc M (H x) v (CW.cell k (i x) s)).res (n x) (P x))
      e encUnary := by
  simp only [xsrcCell]; unfold cellOff; fun_prop

theorem block_ptime :
    ComputableTidilyInPolyTime (fun x : ℕ × ℕ × ℕ => blockGates M x.1 x.2.1 x.2.2) e3
      (encList encGate) := by
  simp only [blockGates, lits_eq, List.zipIdx_map, List.map_map, cfgWires_zipIdx, cfgWiresIdx,
    List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
  refine listAppend' (listAppend' ?_ (listAppend' ?_ ?_)) ?_
  · refine flatMapConst _ (fun p _ => ?_)
    rcases p with ⟨v, vi⟩
    refine mapConst _ (fun q _ => ?_)
    rcases q with ⟨o, r⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    refine gconj ?_ (litRes' M (by fun_prop) (by fun_prop) ?_ v o)
    · unfold blockSize cfgSize lam; fun_prop
    · unfold blockSize cfgSize lam; fun_prop
  · refine flatMapConst _ (fun q _ => ?_)
    refine flatMapConst _ (fun p _ => ?_)
    rcases p with ⟨v, vi⟩
    simp only [xsrcCtrl]
    unfold blockSize cfgSize lam; fun_prop
  · refine flatMapConst _ (fun k _ => ?_)
    refine flatMapWithInput (by fun_prop) ?_
    refine flatMapConst _ (fun s _ => ?_)
    refine flatMapConst _ (fun p _ => ?_)
    rcases p with ⟨v, vi⟩
    refine cons' (gconj ?_ (xsrcCell' M (by fun_prop) (by fun_prop) ?_ (by fun_prop) v k s))
      (cons' (gdisj ?_ ?_) (const []))
    all_goals (simp only [blockSize, cfgSize, lam, cellOff]; fun_prop)
  · unfold blockSize cfgSize lam; fun_prop

end AMRangeAvoid.Characterization.Aux.COMP.COMPP

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPP

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

variable (M : LM)

def tF (s : Bits) (n : ℕ) : Bits := AMRangeAvoid.Characterization.frame s ++ List.replicate n true ++ [false]

theorem tmpl_get (s : Bits) (n i : ℕ) :
    (tmplOf s n)[i]? = if i < (tF s n).length then some (Sum.inl ((tF s n).getD i false))
      else if i - (tF s n).length < n then some (Sum.inr (i - (tF s n).length)) else none := by
  unfold tmplOf
  rw [← tF]
  by_cases h1 : i < (tF s n).length
  · rw [if_pos h1, List.getElem?_append_left (by simpa using h1)]
    simp [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  · rw [if_neg h1, List.getElem?_append_right (by simpa using h1)]
    simp only [List.length_map]
    by_cases h2 : i - (tF s n).length < n
    · rw [if_pos h2]; simp [h2]
    · rw [if_neg h2]; simp [List.getElem?_map]; omega

def litGate (sy : Option (Fin M.A)) (j : ℕ) : Gate :=
  if sy = some (M.inSym true) then
    (if sy = some (M.inSym false) then .const true else .input j)
  else if sy = some (M.inSym false) then .neg j else .const false

theorem initCell (s : Bits) (n i : ℕ) (sy : Option (Fin M.A)) :
    initGate M n (tmplOf s n) (CW.cell M.k0 i sy) =
      if i < (tF s n).length then
        .const (if (tF s n).getD i false then decide (sy = some (M.inSym true))
          else decide (sy = some (M.inSym false)))
      else if i - (tF s n).length < n then litGate M sy (i - (tF s n).length)
      else .const (decide (sy = none)) := by
  simp only [initGate, if_true, tmpl_get]
  split_ifs with h1 h2 h3 <;> simp_all [litGate]

theorem litGate' {γ : Type} {e : γ ↪ List Bool} {j : γ → ℕ}
    (hj : ComputableTidilyInPolyTime j e encUnary) (sy : Option (Fin M.A)) :
    ComputableTidilyInPolyTime (fun x => litGate M sy (j x)) e encGate := by
  unfold litGate
  split_ifs <;> fun_prop

attribute [fun_prop] litGate'

theorem tF_ptime {γ : Type} {e : γ ↪ List Bool} {s : γ → Bits} {n : γ → ℕ}
    (hs : ComputableTidilyInPolyTime s e encBits) (hn : ComputableTidilyInPolyTime n e encUnary) :
    ComputableTidilyInPolyTime (fun x => tF (s x) (n x)) e encBits := by
  have := frame_ptime
  unfold tF; fun_prop

theorem init_ptime {γ : Type} {e : γ ↪ List Bool} {s : γ → Bits} {n H : γ → ℕ}
    (hs : ComputableTidilyInPolyTime s e encBits) (hn : ComputableTidilyInPolyTime n e encUnary)
    (hH : ComputableTidilyInPolyTime H e encUnary) :
    ComputableTidilyInPolyTime (fun x => (cfgWires M (H x)).map (initGate M (n x) (tmplOf (s x) (n x))))
      e (encList encGate) := by
  have hF := tF_ptime hs hn
  simp only [cfgWires, List.map_append, List.map_map, List.map_flatMap]
  refine listAppend' ?_ ?_
  · refine mapConst _ (fun q _ => ?_)
    simp only [Function.comp_apply, initGate]; fun_prop
  · refine flatMapConst _ (fun k _ => ?_)
    refine flatMapWithInput (by fun_prop) ?_
    refine mapConst _ (fun sy _ => ?_)
    simp only [Function.comp_apply]
    by_cases hk : k = M.k0
    · subst hk
      simp only [initCell]
      have hF1 : ComputableTidilyInPolyTime (fun x : γ × ℕ => tF (s x.1) (n x.1)) (encPair e encUnary)
          encBits := hF.comp (fst e encUnary)
      have hL := length_bits_comp hF1
      have hi : ComputableTidilyInPolyTime (fun x : γ × ℕ => x.2) (encPair e encUnary) encUnary :=
        snd e encUnary
      have hn1 : ComputableTidilyInPolyTime (fun x : γ × ℕ => n x.1) (encPair e encUnary) encUnary :=
        hn.comp (fst e encUnary)
      have hg := bitsGetDWithInput hF1 hi false
      refine ite_decide (unary_lt' hi hL) ?_ (ite_decide (unary_lt' (by fun_prop) hn1)
        (litGate' M (by fun_prop) sy) (by fun_prop))
      refine gconstb (cond hg (by fun_prop) (by fun_prop))
    · simp only [initGate, if_neg hk]; fun_prop

end AMRangeAvoid.Characterization.Aux.COMP.COMPP

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPP

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

variable (M : LM)

theorem out_ptime {γ : Type} {e : γ ↪ List Bool} {n H T i : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n e encUnary) (hH : ComputableTidilyInPolyTime H e encUnary)
    (hT : ComputableTidilyInPolyTime T e encUnary) (hi : ComputableTidilyInPolyTime i e encUnary) :
    ComputableTidilyInPolyTime (fun x => outGates M (n x) (H x) (T x) (i x)) e (encList encGate) := by
  simp only [outGates]
  refine flatMapConst _ (fun a _ => ?_)
  refine cons' (gconj ?_ ?_) (cons' (gdisj ?_ ?_) (const []))
  all_goals (try simp only [outStart, blockSize, cfgSize, lam, cellOff]); all_goals fun_prop

theorem gen_ptime {γ : Type} {e : γ ↪ List Bool} {s : γ → Bits} {n H T ol : γ → ℕ}
    (hs : ComputableTidilyInPolyTime s e encBits) (hn : ComputableTidilyInPolyTime n e encUnary)
    (hH : ComputableTidilyInPolyTime H e encUnary) (hT : ComputableTidilyInPolyTime T e encUnary)
    (hol : ComputableTidilyInPolyTime ol e encUnary) :
    ComputableTidilyInPolyTime (fun x => gen M (H x) (T x) (n x) (ol x) (tmplOf (s x) (n x)))
      e encCircuit := by
  have hin : ComputableTidilyInPolyTime (fun x => (List.range (n x)).map Gate.input) e
      (encList encGate) := by
    refine mapWithInput (by fun_prop) ?_
    exact ginput (snd e encUnary)
  have hinit := init_ptime M hs hn hH
  have hblk : ComputableTidilyInPolyTime (fun x => (List.range (T x)).flatMap (blockGates M (n x) (H x)))
      e (encList encGate) := by
    refine flatMapWithInput (by fun_prop) ?_
    have h3 : ComputableTidilyInPolyTime (fun p : γ × ℕ => (n p.1, H p.1, p.2)) (encPair e encUnary) e3 :=
      (hn.comp (fst e encUnary)).prod ((hH.comp (fst e encUnary)).prod (snd e encUnary))
    have h := (block_ptime M).comp h3
    have heq : (fun x : ℕ × ℕ × ℕ => blockGates M x.1 x.2.1 x.2.2) ∘ (fun p : γ × ℕ => (n p.1, H p.1, p.2)) =
        fun p : γ × ℕ => blockGates M (n p.1) (H p.1) p.2 := funext fun _ => rfl
    rw [heq] at h
    exact h
  have hout : ComputableTidilyInPolyTime
      (fun x => (List.range (ol x)).flatMap (outGates M (n x) (H x) (T x))) e (encList encGate) := by
    refine flatMapWithInput (by fun_prop) ?_
    exact out_ptime M (hn.comp (fst e encUnary)) (hH.comp (fst e encUnary)) (hT.comp (fst e encUnary))
      (snd e encUnary)
  have hgates : ComputableTidilyInPolyTime (fun x => (List.range (n x)).map Gate.input ++
      [Gate.const false, Gate.const true] ++ (cfgWires M (H x)).map (initGate M (n x) (tmplOf (s x) (n x))) ++
      (List.range (T x)).flatMap (blockGates M (n x) (H x)) ++
      (List.range (ol x)).flatMap (outGates M (n x) (H x) (T x))) e (encList encGate) :=
    listAppend' (listAppend' (listAppend' (listAppend' hin (const _)) hinit) hblk) hout
  have houts : ComputableTidilyInPolyTime (fun x => (List.range (ol x)).map
      fun i => outStart M (n x) (H x) (T x) + (i * M.A + M.A - 1) * 2 + 1) e (encList encNat) := by
    refine mapWithInput (by fun_prop) ?_
    refine unary_to_binary.comp ?_
    have hn1 := hn.comp (fst e encUnary)
    have hH1 := hH.comp (fst e encUnary)
    have hT1 := hT.comp (fst e encUnary)
    have hi1 := snd e encUnary
    simp only [outStart, blockSize, cfgSize, lam]
    fun_prop
  have h := circMk_ptime.comp (hn.prod (hgates.prod houts))
  have heq : ((fun p : ℕ × List Gate × List ℕ => Circuit.mk p.1 p.2.1 p.2.2) ∘ fun x =>
      (n x, ((List.range (n x)).map Gate.input ++
      [Gate.const false, Gate.const true] ++ (cfgWires M (H x)).map (initGate M (n x) (tmplOf (s x) (n x))) ++
      (List.range (T x)).flatMap (blockGates M (n x) (H x)) ++
      (List.range (ol x)).flatMap (outGates M (n x) (H x) (T x)), (List.range (ol x)).map
      fun i => outStart M (n x) (H x) (T x) + (i * M.A + M.A - 1) * 2 + 1))) =
      fun x => gen M (H x) (T x) (n x) (ol x) (tmplOf (s x) (n x)) := by
    funext x; rfl
  rw [heq] at h
  exact h

end AMRangeAvoid.Characterization.Aux.COMP.COMPP

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPP

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

variable (M : LM)

def pq (b : Bits) : List Bits × Bits := (readFrames 3 b).getD ([], [true])

def pok (q : List Bits × Bits) : Bool := q.1.length == 3 && q.2.isEmpty

noncomputable def pcore (p : Polynomial ℕ) (c : ℕ) (q : List Bits × Bits) : Bits :=
  (gen M (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2 +
      c * p.eval (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2))
    (p.eval (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2))
    (q.1.getD 1 []).length (q.1.getD 2 []).length
    (tmplOf (q.1.getD 0 []) (q.1.getD 1 []).length)).code

theorem genBits_eq (p : Polynomial ℕ) (c : ℕ) (b : Bits) :
    genBits M p c b = if pok (pq b) then pcore M p c (pq b) else [] := by
  unfold genBits pq
  rcases h : readFrames 3 b with _ | ⟨l, rest⟩
  · simp [pok]
  · simp only [Option.getD_some]
    rcases l with _ | ⟨a, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, l⟩⟩⟩⟩ <;>
      rcases rest with _ | ⟨x, rest⟩ <;> simp [pok, pcore]

theorem pcore_ptime (p : Polynomial ℕ) (c : ℕ) :
    ComputableTidilyInPolyTime (pcore M p c) (encPair (encList encBits) encBits) encBits := by
  have hl : ComputableTidilyInPolyTime (fun q : List Bits × Bits => q.1)
      (encPair (encList encBits) encBits) (encList encBits) := fst _ _
  have hs : ComputableTidilyInPolyTime (fun q : List Bits × Bits => q.1.getD 0 [])
      (encPair (encList encBits) encBits) encBits := (listGetD []).comp (hl.prod (const 0))
  have hu : ComputableTidilyInPolyTime (fun q : List Bits × Bits => (q.1.getD 1 []).length)
      (encPair (encList encBits) encBits) encUnary :=
    length_bits_comp ((listGetD []).comp (hl.prod (const 1)))
  have hv : ComputableTidilyInPolyTime (fun q : List Bits × Bits => (q.1.getD 2 []).length)
      (encPair (encList encBits) encBits) encUnary :=
    length_bits_comp ((listGetD []).comp (hl.prod (const 2)))
  have hL : ComputableTidilyInPolyTime
      (fun q : List Bits × Bits => 2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2)
      (encPair (encList encBits) encBits) encUnary := by
    have := length_bits_comp hs
    fun_prop
  have hT := (unary_eval p).comp hL
  have hH : ComputableTidilyInPolyTime
      (fun q : List Bits × Bits => 2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2 +
        c * p.eval (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2))
      (encPair (encList encBits) encBits) encUnary := by
    have hT' : ComputableTidilyInPolyTime
        (fun q : List Bits × Bits => p.eval (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2))
        (encPair (encList encBits) encBits) encUnary := hT
    fun_prop
  have hg := gen_ptime M hs hu hH hT hv
  have h := circuitCode_ptime.comp hg
  exact h

theorem genBits_ptime' (p : Polynomial ℕ) (c : ℕ) :
    ComputableTidilyInPolyTime (genBits M p c) encBits encBits := by
  have hq : ComputableTidilyInPolyTime pq encBits (encPair (encList encBits) encBits) :=
    optionGetDWithInput (readFrames_ptime 3) (const _)
  have hok : ComputableTidilyInPolyTime pok (encPair (encList encBits) encBits) encBool := by
    unfold pok
    refine bool_and' (unary_beq (length_list encBits |>.comp (fst _ _)) (const 3)) ?_
    exact bitsIsEmpty.comp (snd _ _)
  have h := cond (hok.comp hq) ((pcore_ptime M p c).comp hq) (const ([] : Bits))
  have heq : (fun b => if (pok ∘ pq) b then (pcore M p c ∘ pq) b else []) = genBits M p c := by
    funext b; rw [genBits_eq]; rfl
  rw [heq] at h
  exact h

end AMRangeAvoid.Characterization.Aux.COMP.COMPP

namespace AMRangeAvoid.Characterization.Aux.COMP

open AMRangeAvoid.Characterization Turing.MultiTapeTM

theorem genBits_ptime (M : LM) (p : Polynomial ℕ) (c : ℕ) :
    ComputableTidilyInPolyTime (genBits M p c) encBits encBits :=
  COMPP.genBits_ptime' M p c

end AMRangeAvoid.Characterization.Aux.COMP

namespace AMRangeAvoid.Characterization.Aux.COMP

open AMRangeAvoid.Characterization

theorem readUnary_rep (k : ℕ) (rest : Bits) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, readUnary, ih]

theorem readFrame_frame (x rest : Bits) : readFrame (frame x ++ rest) = some (x, rest) := by
  have : frame x ++ rest = List.replicate x.length true ++ false :: (x ++ rest) := by
    simp [frame]
  rw [this]
  simp [readFrame, readUnary_rep]

theorem readFrame_frame' (x : Bits) : readFrame (frame x) = some (x, []) := by
  simpa using readFrame_frame x []

theorem readFrames_tupleCode3 (a b c : Bits) :
    readFrames 3 (tupleCode [a, b, c]) = some ([a, b, c], []) := by
  have : tupleCode [a, b, c] = frame a ++ (frame b ++ (frame c ++ [])) := by
    simp [tupleCode]
  rw [this]
  simp [readFrames, readFrame_frame, readFrame_frame']

theorem inst_tmplOf (s x : Bits) (n : ℕ) (hx : x.length = n) :
    inst (tmplOf s n) x = tupleCode [s, x] := by
  subst hx
  have h2 : (List.range x.length).map (fun j => x[j]?.getD false) = x := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [List.getElem?_eq_getElem h2]
  simp [inst, tmplOf, Function.comp_def, h2, tupleCode, frame]

theorem tupleCode2_length (s x : Bits) :
    (tupleCode [s, x]).length = 2 * s.length + 2 * x.length + 2 := by
  simp [tupleCode, frame]; omega

theorem circuit_compiler (h : Bits → Bits) (hh : PolyTime h) :
    ∃ F : Bits → Bits, PolyTime F ∧ ∀ (s : Bits) (n ol : ℕ), ∃ C : Circuit,
      F (tupleCode [s, List.replicate n true, List.replicate ol true]) = C.code ∧
      C.valid = true ∧ C.inputs = n ∧ C.outputs.length = ol ∧
      ∀ z : Word n, C.eval (wordBits z) =
        List.ofFn (fun i : Fin ol => (h (tupleCode [s, wordBits z])).getD i false) := by
  obtain ⟨tmc⟩ := hh
  obtain ⟨M, c, hM⟩ := fin_local tmc.tm tmc.inputAlphabet tmc.outputAlphabet
  refine ⟨genBits M tmc.time c, Clib.polyTime_of_tidy (genBits_ptime M tmc.time c), ?_⟩
  intro s n ol
  set L := 2 * s.length + 2 * n + 2 with hL
  set T := tmc.time.eval L with hT
  obtain ⟨hv, hi, ho, he⟩ := gen_spec M (L + c * T) T n ol (tmplOf s n)
  refine ⟨gen M (L + c * T) T n ol (tmplOf s n), ?_, hv, hi, ho, ?_⟩
  · simp [genBits, readFrames_tupleCode3, hL, hT]
  · intro z
    have hz : (wordBits z).length = n := by simp [wordBits]
    have hb := inst_tmplOf s (wordBits z) n hz
    have hlen : (tupleCode [s, wordBits z]).length = L := by
      rw [tupleCode2_length, hz]
    have hrun := hM (tupleCode [s, wordBits z]) (h (tupleCode [s, wordBits z]))
      (tmc.time.eval (tupleCode [s, wordBits z]).length) (tmc.outputsFun _)
    rw [hlen] at hrun
    obtain ⟨hstk, hout⟩ := hrun
    rw [he (wordBits z) hz, hb]
    · exact hout T le_rfl ol
    · intro t ht k
      rw [hb]
      exact le_trans (hstk t k) (Nat.add_le_add_left (Nat.mul_le_mul_left c ht) L)

end AMRangeAvoid.Characterization.Aux.COMP



namespace AMRtoBC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Aux.CODEC

/-- gate translation -/
def trG : Gate → ProperEqExtensive.BGate
  | .const b => if b then .tt else .ff
  | .input i => .input i
  | .neg i => .not i
  | .conj i j => .and i j
  | .disj i j => .or i j

def trC (C : Circuit) : ProperEqExtensive.BCircuit := ⟨C.inputs, C.gates.map trG, C.outputs⟩

theorem trG_eval (x vs : Bits) (g : Gate) :
    (trG g).eval (fun k => x.getD k false) vs = g.eval x vs := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem foldl_tr (x : Bits) (gs : List Gate) (init : List Bool) :
    (gs.map trG).foldl (fun vals g => vals ++ [g.eval (fun k => x.getD k false) vals]) init =
      gs.foldl (fun vs g => vs ++ [g.eval x vs]) init := by
  induction gs generalizing init with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.foldl_cons, trG_eval, ih]

theorem run_trC (C : Circuit) (x : Bits) : (trC C).run x = C.eval x := by
  simp only [ProperEqExtensive.BCircuit.run, ProperEqExtensive.BCircuit.values, trC, Circuit.eval]
  rw [foldl_tr]

theorem trG_args_lt (inputs i : ℕ) (g : Gate) (hg : g.valid inputs i = true) :
    (∀ k, trG g = .input k → k < inputs) ∧ ∀ a ∈ (trG g).args, a < i := by
  cases g with
  | const b =>
    cases b <;> simp [trG, ProperEqExtensive.BGate.args]
  | input j =>
    simp only [Gate.valid, decide_eq_true_eq] at hg
    refine ⟨fun k hk => ?_, by simp [trG, ProperEqExtensive.BGate.args]⟩
    simp only [trG, ProperEqExtensive.BGate.input.injEq] at hk; omega
  | neg j =>
    simp only [Gate.valid, decide_eq_true_eq] at hg
    simp [trG, ProperEqExtensive.BGate.args, hg]
  | conj j k =>
    simp only [Gate.valid, decide_eq_true_eq] at hg
    simp [trG, ProperEqExtensive.BGate.args, hg.1, hg.2]
  | disj j k =>
    simp only [Gate.valid, decide_eq_true_eq] at hg
    simp [trG, ProperEqExtensive.BGate.args, hg.1, hg.2]

theorem hasShape_trC (C : Circuit) (hv : C.valid = true) :
    (trC C).HasShape C.inputs C.outputs.length := by
  simp only [Circuit.valid, Bool.and_eq_true, List.all_eq_true] at hv
  obtain ⟨hg, ho⟩ := hv
  refine ⟨rfl, rfl, fun o ho' => ?_, fun i hi => ?_⟩
  · have := ho o ho'
    simpa [trC] using this
  · have hi' : i < C.gates.length := by simpa [trC] using hi
    have hmem : (C.gates[i], i) ∈ C.gates.zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simpa using hi', by simp [List.getElem_zipIdx]⟩
    have hval := hg _ hmem
    have := trG_args_lt C.inputs i C.gates[i] hval
    simpa [trC] using this

/-! ### polynomial-time printing of the translated circuit -/

theorem nat_tp : ComputableTidilyInPolyTime ProperEqExtensive.encNat Turing.MultiTapeTM.encNat
    Turing.MultiTapeTM.encBits :=
  ComputableTidilyInPolyTime.of_linear (ComputableTidilyInLinearTimeAndSpace.of_frame fun _ => rfl)

def bgT (t : ℕ × ℕ × ℕ) : List Bool :=
  if t.1 = 0 then (if t.2.1 = 1 then ProperEqExtensive.encNat 1 else ProperEqExtensive.encNat 2)
  else if t.1 = 1 then ProperEqExtensive.encNat 0 ++ ProperEqExtensive.encNat t.2.1
  else if t.1 = 2 then ProperEqExtensive.encNat 5 ++ ProperEqExtensive.encNat t.2.1
  else if t.1 = 3 then ProperEqExtensive.encNat 3 ++ ProperEqExtensive.encNat t.2.1 ++
    ProperEqExtensive.encNat t.2.2
  else ProperEqExtensive.encNat 4 ++ ProperEqExtensive.encNat t.2.1 ++ ProperEqExtensive.encNat t.2.2

theorem bgT_eq (g : Gate) : bgT (gateTriple g) = ProperEqExtensive.encBGate (trG g) := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem bgT_ptime : ComputableTidilyInPolyTime bgT encNat3 encBits := by
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encNat3 encNat := fst _ _
  have ha : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encNat3 encNat :=
    (fst _ _).comp (snd _ _)
  have hb : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encNat3 encNat :=
    (snd _ _).comp (snd _ _)
  have na := nat_tp.comp ha
  have nb := nat_tp.comp hb
  exact B_ifTag 0 ht (B_ifTag 1 ha (const _) (const _))
    (B_ifTag 1 ht (bitsAppend (const _) na)
      (B_ifTag 2 ht (bitsAppend (const _) na)
        (B_ifTag 3 ht (bitsAppend (bitsAppend (const _) na) nb)
          (bitsAppend (bitsAppend (const _) na) nb))))

theorem bgCode_ptime :
    ComputableTidilyInPolyTime (fun g => true :: ProperEqExtensive.encBGate (trG g)) encGate encBits := by
  have e : (fun g => true :: bgT (gateTriple g)) = fun g => true :: ProperEqExtensive.encBGate (trG g) :=
    funext fun g => by rw [bgT_eq]
  rw [← e]
  exact bitsCons (const true) (bgT_ptime.comp A_gateTriple_ptime)

theorem onCode_ptime :
    ComputableTidilyInPolyTime (fun a => true :: ProperEqExtensive.encNat a) encNat encBits :=
  bitsCons (const true) nat_tp

theorem bcode_eq (C : Circuit) : ProperEqExtensive.encBCircuit (trC C) =
    ProperEqExtensive.encNat C.inputs ++
      ((C.gates.map (fun g => true :: ProperEqExtensive.encBGate (trG g))).flatten ++ [false]) ++
      ((C.outputs.map (fun a => true :: ProperEqExtensive.encNat a)).flatten ++ [false]) := by
  simp [ProperEqExtensive.encBCircuit, trC, ProperEqExtensive.encList, List.flatMap_def]
  rfl

theorem bcode_ptime :
    ComputableTidilyInPolyTime (fun C => ProperEqExtensive.encBCircuit (trC C)) encCircuit encBits := by
  have h1 : ComputableTidilyInPolyTime (fun C : Circuit => ProperEqExtensive.encNat C.inputs)
      encCircuit encBits := nat_tp.comp (unary_to_binary.comp (B_inputs id'))
  have h3 : ComputableTidilyInPolyTime
      (fun C : Circuit => (C.gates.map (fun g => true :: ProperEqExtensive.encBGate (trG g))).flatten)
      encCircuit encBits := bitsFlatten ((map bgCode_ptime).comp (B_gates id'))
  have h5 : ComputableTidilyInPolyTime
      (fun C : Circuit => (C.outputs.map (fun a => true :: ProperEqExtensive.encNat a)).flatten)
      encCircuit encBits := bitsFlatten ((map onCode_ptime).comp (B_outputs id'))
  have h := bitsAppend (bitsAppend h1 (bitsAppend h3 (const [false])))
    (bitsAppend h5 (const [false]))
  have e : (fun C : Circuit => ProperEqExtensive.encBCircuit (trC C)) = _ := funext bcode_eq
  rw [e]
  exact h

end AMRtoBC

namespace AMRangeAvoid.Characterization.Aux.COMP.COMPP

open AMRangeAvoid.Characterization Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open AMRangeAvoid.Characterization.Clib

variable (M : LM)

noncomputable def pcoreB (p : Polynomial ℕ) (c : ℕ) (q : List Bits × Bits) : Bits :=
  ProperEqExtensive.encBCircuit (AMRtoBC.trC
  (gen M (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2 +
      c * p.eval (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2))
    (p.eval (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2))
    (q.1.getD 1 []).length (q.1.getD 2 []).length
    (tmplOf (q.1.getD 0 []) (q.1.getD 1 []).length)))

noncomputable def genBitsB (p : Polynomial ℕ) (c : ℕ) (b : Bits) : Bits :=
  if pok (pq b) then pcoreB M p c (pq b) else []

theorem pcoreB_ptime (p : Polynomial ℕ) (c : ℕ) :
    ComputableTidilyInPolyTime (pcoreB M p c) (encPair (encList encBits) encBits) encBits := by
  have hl : ComputableTidilyInPolyTime (fun q : List Bits × Bits => q.1)
      (encPair (encList encBits) encBits) (encList encBits) := fst _ _
  have hs : ComputableTidilyInPolyTime (fun q : List Bits × Bits => q.1.getD 0 [])
      (encPair (encList encBits) encBits) encBits := (listGetD []).comp (hl.prod (const 0))
  have hu : ComputableTidilyInPolyTime (fun q : List Bits × Bits => (q.1.getD 1 []).length)
      (encPair (encList encBits) encBits) encUnary :=
    length_bits_comp ((listGetD []).comp (hl.prod (const 1)))
  have hv : ComputableTidilyInPolyTime (fun q : List Bits × Bits => (q.1.getD 2 []).length)
      (encPair (encList encBits) encBits) encUnary :=
    length_bits_comp ((listGetD []).comp (hl.prod (const 2)))
  have hL : ComputableTidilyInPolyTime
      (fun q : List Bits × Bits => 2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2)
      (encPair (encList encBits) encBits) encUnary := by
    have := length_bits_comp hs
    fun_prop
  have hT := (unary_eval p).comp hL
  have hH : ComputableTidilyInPolyTime
      (fun q : List Bits × Bits => 2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2 +
        c * p.eval (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2))
      (encPair (encList encBits) encBits) encUnary := by
    have hT' : ComputableTidilyInPolyTime
        (fun q : List Bits × Bits => p.eval (2 * (q.1.getD 0 []).length + 2 * (q.1.getD 1 []).length + 2))
        (encPair (encList encBits) encBits) encUnary := hT
    fun_prop
  have hg := gen_ptime M hs hu hH hT hv
  exact AMRtoBC.bcode_ptime.comp hg

theorem genBitsB_ptime (p : Polynomial ℕ) (c : ℕ) :
    ComputableTidilyInPolyTime (genBitsB M p c) encBits encBits := by
  have hq : ComputableTidilyInPolyTime pq encBits (encPair (encList encBits) encBits) :=
    optionGetDWithInput (readFrames_ptime 3) (const _)
  have hok : ComputableTidilyInPolyTime pok (encPair (encList encBits) encBits) encBool := by
    unfold pok
    refine bool_and' (unary_beq (length_list encBits |>.comp (fst _ _)) (const 3)) ?_
    exact bitsIsEmpty.comp (snd _ _)
  have h := cond (hok.comp hq) ((pcoreB_ptime M p c).comp hq) (const ([] : Bits))
  have heq : (fun b => if (pok ∘ pq) b then (pcoreB M p c ∘ pq) b else []) = genBitsB M p c := by
    funext b; rfl
  rw [heq] at h
  exact h

end AMRangeAvoid.Characterization.Aux.COMP.COMPP

namespace AMRtoBC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Aux.COMP
open AMRangeAvoid.Characterization.Aux.COMP.COMPP

theorem main (h : List Bool → List Bool)
    (hh : Turing.MultiTapeTM.ComputableInPolyTime h Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits) :
    ∃ G : List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime G Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits ∧
      ∀ (s : List Bool) (n ol : ℕ), ∃ C : ProperEqExtensive.BCircuit,
        G (AMRangeAvoid.Characterization.tupleCode
            [s, List.replicate n true, List.replicate ol true]) = ProperEqExtensive.encBCircuit C ∧
        C.HasShape n ol ∧
        ∀ v : List Bool, v.length = n →
          C.run v = List.ofFn (fun i : Fin ol =>
            (h (AMRangeAvoid.Characterization.tupleCode [s, v])).getD i false) := by
  obtain ⟨tmc⟩ := Turing.MultiTapeTM.computableInPolyTime_to_tm2 hh
  obtain ⟨M, c, hM⟩ := fin_local tmc.tm tmc.inputAlphabet tmc.outputAlphabet
  refine ⟨genBitsB M tmc.time c,
    Turing.MultiTapeTM.computableInPolyTime_iff_computableTidilyInPolyTime.mpr
      (genBitsB_ptime M tmc.time c), ?_⟩
  intro s n ol
  set L := 2 * s.length + 2 * n + 2 with hL
  set T := tmc.time.eval L with hT
  obtain ⟨hv, hi, ho, he⟩ := gen_spec M (L + c * T) T n ol (tmplOf s n)
  refine ⟨trC (gen M (L + c * T) T n ol (tmplOf s n)), ?_, ?_, ?_⟩
  · simp [genBitsB, pcoreB, readFrames_tupleCode3, hL, hT, pq, pok]
  · have := hasShape_trC _ hv
    rw [hi, ho] at this
    exact this
  · intro v hz
    rw [run_trC]
    have hb := inst_tmplOf s v n hz
    have hlen : (tupleCode [s, v]).length = L := by
      rw [tupleCode2_length, hz]
    have hrun := hM (tupleCode [s, v]) (h (tupleCode [s, v]))
      (tmc.time.eval (tupleCode [s, v]).length) (tmc.outputsFun _)
    rw [hlen] at hrun
    obtain ⟨hstk, hout⟩ := hrun
    rw [he v hz, hb]
    · exact hout T le_rfl ol
    · intro t ht k
      rw [hb]
      exact le_trans (hstk t k) (Nat.add_le_add_left (Nat.mul_le_mul_left c ht) L)

end AMRtoBC

theorem solution (h : List Bool → List Bool)
    (hh : Turing.MultiTapeTM.ComputableInPolyTime h Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encBits) :
    ∃ G : List Bool → List Bool,
      Turing.MultiTapeTM.ComputableInPolyTime G Turing.MultiTapeTM.encBits
        Turing.MultiTapeTM.encBits ∧
      ∀ (s : List Bool) (n ol : ℕ), ∃ C : ProperEqExtensive.BCircuit,
        G (AMRangeAvoid.Characterization.tupleCode
            [s, List.replicate n true, List.replicate ol true]) = ProperEqExtensive.encBCircuit C ∧
        C.HasShape n ol ∧
        ∀ v : List Bool, v.length = n →
          C.run v = List.ofFn (fun i : Fin ol =>
            (h (AMRangeAvoid.Characterization.tupleCode [s, v])).getD i false) :=
  AMRtoBC.main h hh
