-- Prove2me | solution 1 for NPcoNP.NP_ne_coNP_imp_P_ne_NP
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T18:06:24.397823+00:00
-- url     : https://prove2.me/submissions/fcf3738e-0eae-4248-804f-c62f6201877c

import Mathlib
import Definitions.hex_c3.hex_fc.Def_FC_BitstringEncoding
import Definitions.hex_a9.hex_f0.Def_FC_Complexity
set_option autoImplicit false
open Turing TM2

def cpG {Λ : Type} : Option Λ → Option (Λ ⊕ Unit)
  | some l => some (Sum.inl l)
  | none => some (Sum.inr ())

def cpLift (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ →
    TM2.Stmt tm.Γ (tm.Λ ⊕ Unit) (tm.σ × Option Bool)
  | .push k f q => .push k (fun s => f s.1) (cpLift tm q)
  | .peek k f q => .peek k (fun s o => (f s.1 o, s.2)) (cpLift tm q)
  | .pop k f q => .pop k (fun s o => (f s.1 o, s.2)) (cpLift tm q)
  | .load f q => .load (fun s => (f s.1, s.2)) (cpLift tm q)
  | .branch p q1 q2 => .branch (fun s => p s.1) (cpLift tm q1) (cpLift tm q2)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr ())

@[reducible] def cpMachine (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) : FinTM2 where
  K := tm.K
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ := tm.Γ
  Λ := tm.Λ ⊕ Unit
  main := Sum.inl tm.main
  σ := tm.σ × Option Bool
  initialState := (tm.initialState, none)
  Γk₀Fin := tm.Γk₀Fin
  ΛFin := by haveI := tm.ΛFin; infer_instance
  σFin := by haveI := tm.σFin; infer_instance
  kFin := tm.kFin
  m := fun
    | Sum.inl l => cpLift tm (tm.m l)
    | Sum.inr _ =>
      .pop tm.k₁ (fun s o => (s.1, o.map e))
        (.push tm.k₁ (fun s => e.symm (!(s.2.getD false)))
          (.load (fun _ => (tm.initialState, none)) .halt))

theorem cpLift_stepAux (tm : FinTM2) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (o : Option Bool)
    (S : ∀ k, List (tm.Γ k)) :
    TM2.stepAux (cpLift tm q) (v, o) S =
      (⟨cpG (TM2.stepAux q v S).l, ((TM2.stepAux q v S).var, o), (TM2.stepAux q v S).stk⟩ :
        TM2.Cfg tm.Γ (tm.Λ ⊕ Unit) (tm.σ × Option Bool)) := by
  induction q generalizing v S with
  | push k f q ih => simp only [cpLift, TM2.stepAux]; exact ih _ _
  | peek k f q ih => simp only [cpLift, TM2.stepAux]; exact ih _ _
  | pop k f q ih => simp only [cpLift, TM2.stepAux]; exact ih _ _
  | load f q ih => simp only [cpLift, TM2.stepAux]; exact ih _ _
  | branch p q1 q2 ih1 ih2 =>
    simp only [cpLift, TM2.stepAux]
    cases p v <;> simp [ih1, ih2]
  | goto f => rfl
  | halt => rfl

def cpF (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    TM2.Cfg tm.Γ (tm.Λ ⊕ Unit) (tm.σ × Option Bool) :=
  ⟨cpG c.l, (c.var, none), c.stk⟩

theorem cpIter (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) (n : ℕ) :
    ∀ c c' : TM2.Cfg tm.Γ tm.Λ tm.σ,
    (flip Option.bind tm.step)^[n] (some c) = some c' →
    (flip Option.bind (cpMachine tm e).step)^[n] (some (cpF tm c)) = some (cpF tm c') := by
  induction n with
  | zero =>
    intro c c' h
    have : c = c' := Option.some.inj h
    subst this; rfl
  | succ n ih =>
    intro c c' h
    rw [Function.iterate_succ_apply'] at h ⊢
    cases h1 : (flip Option.bind tm.step)^[n] (some c) with
    | none =>
      rw [h1] at h
      have h2 : (none : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c' := h
      cases h2
    | some c1 =>
      rw [h1] at h
      rw [ih c c1 h1]
      obtain ⟨l, v, S⟩ := c1
      cases l with
      | none =>
        have h2 : (none : Option (TM2.Cfg tm.Γ tm.Λ tm.σ)) = some c' := h
        cases h2
      | some l =>
        have h' : TM2.stepAux (tm.m l) v S = c' := by
          have : tm.step ⟨some l, v, S⟩ = some c' := h
          exact Option.some.inj this
        subst h'
        show some (TM2.stepAux (cpLift tm (tm.m l)) (v, none) S) = _
        rw [cpLift_stepAux]
        rfl

theorem cpFinal (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) (x : tm.Γ tm.k₁) :
    (cpMachine tm e).step (cpF tm (haltList tm [x])) =
      some (haltList (cpMachine tm e) [e.symm (!(e x))]) := by
  show some (TM2.stepAux _ _ _) = _
  congr 1
  unfold haltList
  simp only [cpMachine, TM2.stepAux, cpF, haltList]
  congr 1
  funext k'
  by_cases h : k' = tm.k₁
  · subst h; simp
  · simp [Function.update_of_ne h, h]

theorem cpInit (tm : FinTM2) (e : tm.Γ tm.k₁ ≃ Bool) (s : List (tm.Γ tm.k₀)) :
    initList (cpMachine tm e) s = cpF tm (initList tm s) := rfl

open NPcoNP NPcoNP.BitstringEncoding in
theorem cpPoly (L : List Bool → Bool) (hL : IsPolyTime L) :
    IsPolyTime (fun x => !(L x)) := by
  obtain ⟨h⟩ := hL
  refine ⟨{ tm := cpMachine h.tm h.outputAlphabet
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := h.time + Polynomial.C 1
            outputsFun := ?_ }⟩
  intro x
  obtain ⟨⟨k, hk⟩, hle⟩ := h.outputsFun x
  have hk0 : (flip Option.bind h.tm.step)^[k] (some (initList h.tm
      (List.map h.inputAlphabet.invFun (bitEncode x)))) =
      some (haltList h.tm [h.outputAlphabet.invFun (L x)]) := hk
  have hk1 := cpIter h.tm h.outputAlphabet k _ _ hk0
  refine ⟨⟨k + 1, ?_⟩, ?_⟩
  · show (flip Option.bind (cpMachine h.tm h.outputAlphabet).step)^[k + 1]
      (some (initList (cpMachine h.tm h.outputAlphabet)
        (List.map h.inputAlphabet.invFun (bitEncode x)))) =
      some (haltList (cpMachine h.tm h.outputAlphabet) [h.outputAlphabet.invFun (!(L x))])
    rw [Function.iterate_succ_apply', cpInit, hk1]
    have := cpFinal h.tm h.outputAlphabet (h.outputAlphabet.invFun (L x))
    simp only [Equiv.invFun_as_coe, Equiv.apply_symm_apply] at this ⊢
    exact this
  · have hle' : k ≤ Polynomial.eval (bitEncode x).length h.time := hle
    show k + 1 ≤ Polynomial.eval (bitEncode x).length (h.time + Polynomial.C 1)
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    omega

theorem cpSet : { L | Lᶜ ∈ NPcoNP.P } ⊆ NPcoNP.P := by
  intro L hL
  have h : NPcoNP.IsPolyTime (fun x => !(Lᶜ x)) := cpPoly _ hL
  have : (fun x => !(Lᶜ x)) = L := by
    funext x; simp
  rw [this] at h
  exact h

theorem cpeEq : { L | Lᶜ ∈ NPcoNP.P } = NPcoNP.P := by
  apply Set.Subset.antisymm cpSet
  intro L hL
  have h : NPcoNP.IsPolyTime (fun x => !(L x)) := cpPoly _ hL
  exact h

theorem solution : NPcoNP.NP ≠ NPcoNP.coNP → NPcoNP.P ≠ NPcoNP.NP := by
  intro h hPN
  apply h
  have h2 : NPcoNP.coNP = NPcoNP.P := by
    show { L | Lᶜ ∈ NPcoNP.NP } = _
    rw [← hPN]; exact cpeEq
  rw [h2, hPN]
