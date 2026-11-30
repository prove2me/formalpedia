-- Prove2me | solution 1 for Kernelization.unary_fuel_stack_simulation
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T17:00:34.538175+00:00
-- url     : https://prove2.me/submissions/02987cb6-863c-4dd1-82db-2327b2601674

import Mathlib

section -- KernelClock


namespace Kernelization

open Turing

namespace Clock

variable {K Λ σ : Type} {Γ : K → Type}

/-- The old stack alphabets are retained at `some k`. The additional
stack contains a unary budget and is indexed by `none`. -/
abbrev alphabet (Γ : K → Type) : Option K → Type
  | some k => Γ k
  | none => Unit

def extendStack (s : ∀ k, List (Γ k)) (fuel : List Unit) :
    ∀ k, List (alphabet Γ k)
  | some k => s k
  | none => fuel

def config (c : TM2.Cfg Γ Λ σ) (fuel : List Unit) (running : Bool) :
    TM2.Cfg (alphabet Γ) Λ (σ × Bool) :=
  ⟨c.l,(c.var,running),extendStack c.stk fuel⟩

def translate : TM2.Stmt Γ Λ σ → TM2.Stmt (alphabet Γ) Λ (σ × Bool)
  | .push k f q => .push (some k) (fun x => f x.1) (translate q)
  | .peek k f q => .peek (some k) (fun x c => (f x.1 c,x.2)) (translate q)
  | .pop k f q => .pop (some k) (fun x c => (f x.1 c,x.2)) (translate q)
  | .load f q => .load (fun x => (f x.1,x.2)) (translate q)
  | .branch f q r => .branch (fun x => f x.1) (translate q) (translate r)
  | .goto f => .goto (fun x => f x.1)
  | .halt => .halt

/-- Each label call first examines and spends one budget symbol, within
the same charged TM2 step. On an empty budget it halts with flag false
and preserves the simulated state and all original stacks. -/
def guarded (q : TM2.Stmt Γ Λ σ) : TM2.Stmt (alphabet Γ) Λ (σ × Bool) :=
  .peek none (fun x b => (x.1,b.isSome))
    (.branch Prod.snd (.pop none (fun x _ => x) (translate q)) .halt)

variable [DecidableEq K]

private theorem extendStack_update (s : ∀ k, List (Γ k)) (fuel : List Unit)
    (k : K) (value : List (Γ k)) :
    Function.update (extendStack s fuel) (some k) value =
      extendStack (Function.update s k value) fuel := by
  funext i
  cases i with
  | none => simp [extendStack,Function.update_of_ne]
  | some i =>
    by_cases hi : i=k
    · subst i
      simp [extendStack]
    · have hs : (some i : Option K) ≠ some k := by simp [hi]
      simp [extendStack,Function.update_of_ne hs,Function.update_of_ne hi]

private theorem extendStack_update_fuel (s : ∀ k, List (Γ k)) (fuel fuel' : List Unit) :
    Function.update (extendStack s fuel) none fuel' = extendStack s fuel' := by
  funext i
  cases i <;> simp [extendStack,Function.update_of_ne]

theorem eval_translate (q : TM2.Stmt Γ Λ σ) (v : σ)
    (s : ∀ k, List (Γ k)) (fuel : List Unit) (flag : Bool) :
    TM2.stepAux (translate q) (v,flag) (extendStack s fuel) =
      config (TM2.stepAux q v s) fuel flag := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [translate,TM2.stepAux]
    rw [show extendStack s fuel (some k)=s k from rfl,extendStack_update,ih]
  | peek k f q ih =>
    simpa only [translate,TM2.stepAux,extendStack] using ih (f v (s k).head?) s
  | pop k f q ih =>
    simp only [translate,TM2.stepAux]
    rw [show extendStack s fuel (some k)=s k from rfl,extendStack_update,ih]
  | load f q ih => exact ih (f v) s
  | branch f q r ihq ihr =>
    cases hf : f v <;> simp [translate,TM2.stepAux,hf,ihq,ihr]
  | goto f => rfl
  | halt => rfl

theorem step_spend (M : Λ → TM2.Stmt Γ Λ σ) {a b : TM2.Cfg Γ Λ σ}
    (h : TM2.step M a = some b) (fuel : List Unit) (flag : Bool) :
    TM2.step (guarded ∘ M) (config a (()::fuel) flag) = some (config b fuel true) := by
  obtain ⟨label,v,s⟩ := a
  cases label with
  | none => cases h
  | some l =>
    have hb : TM2.stepAux (M l) v s = b := Option.some.inj h
    simp [TM2.step,config,guarded,extendStack,extendStack_update_fuel,
      eval_translate,hb]

theorem step_exhausted (M : Λ → TM2.Stmt Γ Λ σ) {a : TM2.Cfg Γ Λ σ}
    (h : a.l.isSome) (flag : Bool) :
    TM2.step (guarded ∘ M) (config a [] flag) =
      some {config a [] false with l := none} := by
  obtain ⟨label,v,s⟩ := a
  cases label with
  | none => simp at h
  | some l => rfl

/-- A time-indexed simulation for every exact run prefix. The lifted
run spends precisely one fuel marker per source step. -/
theorem iterate_spend (M : Λ → TM2.Stmt Γ Λ σ) (n extra : ℕ)
    {a b : TM2.Cfg Γ Λ σ}
    (h : (flip Option.bind (TM2.step M))^[n] (some a) = some b) :
    (flip Option.bind (TM2.step (guarded ∘ M)))^[n]
      (some (config a (List.replicate (n+extra) ()) true)) =
      some (config b (List.replicate extra ()) true) := by
  induction n generalizing a with
  | zero =>
    change some a = some b at h
    cases Option.some.inj h
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    cases he : TM2.step M a with
    | none =>
      change (flip Option.bind (TM2.step M))^[n] (TM2.step M a) = some b at h
      rw [he,Function.iterate_fixed (show flip Option.bind (TM2.step M) none = none from rfl)] at h
      contradiction
    | some c =>
      change (flip Option.bind (TM2.step M))^[n] (TM2.step M a) = some b at h
      rw [he] at h
      have hf : List.replicate (n+1+extra) () = ()::List.replicate (n+extra) () := by
        rw [show n+1+extra = (n+extra)+1 by omega,List.replicate_succ]
      rw [hf]
      change (flip Option.bind (TM2.step (guarded ∘ M)))^[n]
        (TM2.step (guarded ∘ M) (config a (()::List.replicate (n+extra) ()) true)) = _
      rw [step_spend M he]
      exact ih h

end Clock

theorem unary_fuel_stack_checked {K Λ σ : Type} [DecidableEq K]
    (Γ : K → Type) (M : Λ → TM2.Stmt Γ Λ σ) :
    let A := fun key : Option K => match key with | some k => Γ k | none => Unit
    ∃ (program : Λ → TM2.Stmt A Λ (σ × Bool))
      (lift : TM2.Cfg Γ Λ σ → List Unit → Bool → TM2.Cfg A Λ (σ × Bool)),
      (∀ c fuel flag, (lift c fuel flag).l = c.l ∧ (lift c fuel flag).var = (c.var, flag) ∧
        (lift c fuel flag).stk none = fuel ∧ ∀ k, (lift c fuel flag).stk (some k) = c.stk k) ∧
      (∀ a b fuel flag, TM2.step M a = some b →
        TM2.step program (lift a (() :: fuel) flag) = some (lift b fuel true)) ∧
      (∀ a flag, a.l.isSome →
        TM2.step program (lift a [] flag) = some { lift a [] false with l := none }) ∧
      (∀ (n extra : ℕ) (a b : TM2.Cfg Γ Λ σ),
        (flip Option.bind (TM2.step M))^[n] (some a) = some b →
        (flip Option.bind (TM2.step program))^[n]
          (some (lift a (List.replicate (n + extra) ()) true)) =
          some (lift b (List.replicate extra ()) true)) := by
  refine ⟨Clock.guarded ∘ M, Clock.config, ?_, ?_, ?_, ?_⟩
  · intro c fuel flag
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · intro a b fuel flag h
    exact Clock.step_spend M h fuel flag
  · intro a flag h
    exact Clock.step_exhausted M h flag
  · intro n extra a b h
    exact Clock.iterate_spend M n extra h

end Kernelization

end

namespace Kernelization

open Turing

theorem _root_.solution {K Λ σ : Type} [DecidableEq K]
    (Γ : K → Type) (M : Λ → TM2.Stmt Γ Λ σ) :
    let A := fun key : Option K => match key with | some k => Γ k | none => Unit
    ∃ (program : Λ → TM2.Stmt A Λ (σ × Bool))
      (lift : TM2.Cfg Γ Λ σ → List Unit → Bool → TM2.Cfg A Λ (σ × Bool)),
      (∀ c fuel flag, (lift c fuel flag).l = c.l ∧ (lift c fuel flag).var = (c.var, flag) ∧
        (lift c fuel flag).stk none = fuel ∧ ∀ k, (lift c fuel flag).stk (some k) = c.stk k) ∧
      (∀ a b fuel flag, TM2.step M a = some b →
        TM2.step program (lift a (() :: fuel) flag) = some (lift b fuel true)) ∧
      (∀ a flag, a.l.isSome →
        TM2.step program (lift a [] flag) = some { lift a [] false with l := none }) ∧
      (∀ (n extra : ℕ) (a b : TM2.Cfg Γ Λ σ),
        (flip Option.bind (TM2.step M))^[n] (some a) = some b →
        (flip Option.bind (TM2.step program))^[n]
          (some (lift a (List.replicate (n + extra) ()) true)) =
          some (lift b (List.replicate extra ()) true)) := unary_fuel_stack_checked Γ M

end Kernelization
