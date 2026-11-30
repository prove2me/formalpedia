-- Prove2me | solution 1 for MSCAlg.sym_fpt_of_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:42:21.559839+00:00
-- url     : https://prove2.me/submissions/b0db2f49-de09-40eb-a391-c27531df608f

import Mathlib
import Definitions.hex_dc.hex_b8.Def_MultiSpinCounting_Positive_Encoding
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge

section BRCompSection
set_option autoImplicit true
open Turing

namespace Turing

theorem iterate_none {α : Type*} (f : α → Option α) : ∀ m : ℕ,
    (flip bind f)^[m] (none : Option α) = none
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_none f m

namespace BRCompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)

abbrev Key : Type := tm₁.K ⊕ (tm₂.K ⊕ Unit)

abbrev Gam : Key tm₁ tm₂ → Type
  | .inl a => tm₁.Γ a
  | .inr (.inl b) => tm₂.Γ b
  | .inr (.inr _) => tm₂.Γ tm₂.k₀

abbrev Lab : Type := tm₁.Λ ⊕ (Fin 2 ⊕ tm₂.Λ)

abbrev Sta : Type := tm₁.σ × (tm₂.σ × Option (tm₂.Γ tm₂.k₀))

def pack (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) : (k : Key tm₁ tm₂) → List (Gam tm₁ tm₂ k)
  | .inl a => S₁ a
  | .inr (.inl b) => S₂ b
  | .inr (.inr _) => T

theorem pack_update_left (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (k : tm₁.K) (x : List (tm₁.Γ k)) :
    Function.update (pack tm₁ tm₂ S₁ S₂ T) (Sum.inl k) x
      = pack tm₁ tm₂ (Function.update S₁ k x) S₂ T := by
  funext j
  rcases j with a | (b | u)
  · by_cases h : a = k
    · subst h; simp [pack]
    · simp only [pack, Function.update_of_ne (by simp [h] : (Sum.inl a : Key tm₁ tm₂) ≠ Sum.inl k),
        Function.update_of_ne h]
  · simp only [pack, Function.update_of_ne (by simp : (Sum.inr (Sum.inl b) : Key tm₁ tm₂) ≠ Sum.inl k)]
  · simp only [pack, Function.update_of_ne (by simp : (Sum.inr (Sum.inr u) : Key tm₁ tm₂) ≠ Sum.inl k)]

theorem pack_update_right (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (k : tm₂.K) (x : List (tm₂.Γ k)) :
    Function.update (pack tm₁ tm₂ S₁ S₂ T) (Sum.inr (Sum.inl k)) x
      = pack tm₁ tm₂ S₁ (Function.update S₂ k x) T := by
  funext j
  rcases j with a | (b | u)
  · simp only [pack, Function.update_of_ne (by simp : (Sum.inl a : Key tm₁ tm₂) ≠ Sum.inr (Sum.inl k))]
  · by_cases h : b = k
    · subst h; simp [pack]
    · have hne : ¬ ((Sum.inr (Sum.inl b) : Key tm₁ tm₂) = Sum.inr (Sum.inl k)) :=
        fun hh => h (by simpa using hh)
      rw [Function.update_of_ne (a := Sum.inr (Sum.inl b)) (a' := Sum.inr (Sum.inl k))
            (v := x) (f := pack tm₁ tm₂ S₁ S₂ T) hne]
      simp only [pack, Function.update_of_ne (a := b) (a' := k) (v := x) (f := S₂) h]
  · simp only [pack,
      Function.update_of_ne (by simp : (Sum.inr (Sum.inr u) : Key tm₁ tm₂) ≠ Sum.inr (Sum.inl k))]

theorem pack_update_tmp (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (x : List (tm₂.Γ tm₂.k₀)) :
    Function.update (pack tm₁ tm₂ S₁ S₂ T) (Sum.inr (Sum.inr ())) x
      = pack tm₁ tm₂ S₁ S₂ x := by
  funext j
  rcases j with a | (b | u)
  · simp only [pack,
      Function.update_of_ne (by simp : (Sum.inl a : Key tm₁ tm₂) ≠ Sum.inr (Sum.inr ()))]
  · simp only [pack,
      Function.update_of_ne (by simp : (Sum.inr (Sum.inl b) : Key tm₁ tm₂) ≠ Sum.inr (Sum.inr ()))]
  · simp only [pack]
    congr 1
    cases u
    rfl

def lab₁ : Option tm₁.Λ → Option (Lab tm₁ tm₂)
  | none => some (Sum.inr (Sum.inl 0))
  | some l => some (Sum.inl l)

def lab₂ : Option tm₂.Λ → Option (Lab tm₁ tm₂)
  | none => none
  | some l => some (Sum.inr (Sum.inr l))

def tr₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .push k g q => .push (Sum.inl k) (fun s => g s.1) (tr₁ q)
  | .peek k g q => .peek (Sum.inl k) (fun s o => (g s.1 o, s.2)) (tr₁ q)
  | .pop k g q => .pop (Sum.inl k) (fun s o => (g s.1 o, s.2)) (tr₁ q)
  | .load g q => .load (fun s => (g s.1, s.2)) (tr₁ q)
  | .branch g q r => .branch (fun s => g s.1) (tr₁ q) (tr₁ r)
  | .goto g => .goto (fun s => Sum.inl (g s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl 0))

def tr₂ : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .push k g q => .push (Sum.inr (Sum.inl k)) (fun s => g s.2.1) (tr₂ q)
  | .peek k g q => .peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, (g s.2.1 o, s.2.2))) (tr₂ q)
  | .pop k g q => .pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, (g s.2.1 o, s.2.2))) (tr₂ q)
  | .load g q => .load (fun s => (s.1, (g s.2.1, s.2.2))) (tr₂ q)
  | .branch g q r => .branch (fun s => g s.2.1) (tr₂ q) (tr₂ r)
  | .goto g => .goto (fun s => Sum.inr (Sum.inr (g s.2.1)))
  | .halt => .halt

theorem stepAux_tr₁ (q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v₁ : tm₁.σ) (v₂ : tm₂.σ)
    (b : Option (tm₂.Γ tm₂.k₀)) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    TM2.stepAux (tr₁ tm₁ tm₂ q) (v₁, v₂, b) (pack tm₁ tm₂ S₁ S₂ T)
      = ⟨lab₁ tm₁ tm₂ (TM2.stepAux q v₁ S₁).l,
          ((TM2.stepAux q v₁ S₁).var, v₂, b),
          pack tm₁ tm₂ (TM2.stepAux q v₁ S₁).stk S₂ T⟩ := by
  induction q generalizing v₁ S₁ with
  | push k g q ih =>
      simp only [tr₁, TM2.stepAux, pack_update_left tm₁ tm₂]
      exact ih _ _
  | peek k g q ih =>
      simp only [tr₁, TM2.stepAux]
      exact ih _ _
  | pop k g q ih =>
      simp only [tr₁, TM2.stepAux, pack_update_left tm₁ tm₂]
      exact ih _ _
  | load g q ih =>
      simp only [tr₁, TM2.stepAux]
      exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v₁
      · simp only [tr₁, TM2.stepAux, hg, Bool.cond_false]
        exact ihr _ _
      · simp only [tr₁, TM2.stepAux, hg, Bool.cond_true]
        exact ihq _ _
  | goto g => simp only [tr₁, TM2.stepAux, lab₁]
  | halt => simp only [tr₁, TM2.stepAux, lab₁]

theorem stepAux_tr₂ (q : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v₁ : tm₁.σ) (v₂ : tm₂.σ)
    (b : Option (tm₂.Γ tm₂.k₀)) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    TM2.stepAux (tr₂ tm₁ tm₂ q) (v₁, v₂, b) (pack tm₁ tm₂ S₁ S₂ T)
      = ⟨lab₂ tm₁ tm₂ (TM2.stepAux q v₂ S₂).l,
          (v₁, ((TM2.stepAux q v₂ S₂).var, b)),
          pack tm₁ tm₂ S₁ (TM2.stepAux q v₂ S₂).stk T⟩ := by
  induction q generalizing v₂ S₂ with
  | push k g q ih =>
      simp only [tr₂, TM2.stepAux, pack_update_right tm₁ tm₂]
      exact ih _ _
  | peek k g q ih =>
      simp only [tr₂, TM2.stepAux]
      exact ih _ _
  | pop k g q ih =>
      simp only [tr₂, TM2.stepAux, pack_update_right tm₁ tm₂]
      exact ih _ _
  | load g q ih =>
      simp only [tr₂, TM2.stepAux]
      exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v₂
      · simp only [tr₂, TM2.stepAux, hg, Bool.cond_false]
        exact ihr _ _
      · simp only [tr₂, TM2.stepAux, hg, Bool.cond_true]
        exact ihq _ _
  | goto g => simp only [tr₂, TM2.stepAux, lab₂]
  | halt => simp only [tr₂, TM2.stepAux, lab₂]
end BRCompCore

end Turing

namespace Turing

namespace BRCompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)

def compCode (copy : TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) :
    Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .inl l => tr₁ tm₁ tm₂ (tm₁.m l)
  | .inr (.inl _) => copy
  | .inr (.inr l) => tr₂ tm₁ tm₂ (tm₂.m l)

def compStep (copy : TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) :
    TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) →
      Option (TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) :=
  TM2.step (compCode tm₁ tm₂ copy)

def cfg₁ (c : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) (v₂ : tm₂.σ) (b : Option (tm₂.Γ tm₂.k₀))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  ⟨lab₁ tm₁ tm₂ c.l, (c.var, v₂, b), pack tm₁ tm₂ c.stk S₂ T⟩

theorem step_cfg₁ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₁.Λ, M (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l))
    (v₂ : tm₂.σ) (b : Option (tm₂.Γ tm₂.k₀)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) {c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ}
    (h : tm₁.step c = some c') :
    TM2.step M (cfg₁ tm₁ tm₂ c v₂ b S₂ T) = some (cfg₁ tm₁ tm₂ c' v₂ b S₂ T) := by
  obtain ⟨l, v₁, S₁⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hh : c' = TM2.stepAux (tm₁.m l) v₁ S₁ := (Option.some.inj h).symm
      subst hh
      simp only [cfg₁, lab₁, hM, TM2.step.eq_2, FinTM2.step, stepAux_tr₁]

theorem iterate_cfg₁ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₁.Λ, M (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l))
    (v₂ : tm₂.σ) (b : Option (tm₂.Γ tm₂.k₀)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) :
    ∀ (m : ℕ) (c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ),
      (flip bind tm₁.step)^[m] (some c) = some c' →
      (flip bind (TM2.step M))^[m] (some (cfg₁ tm₁ tm₂ c v₂ b S₂ T))
        = some (cfg₁ tm₁ tm₂ c' v₂ b S₂ T)
  | 0, c, c', h => by
      simp only [Function.iterate_zero, id_eq] at h
      have h' : c = c' := Option.some.inj h
      subst h'; rfl
  | m + 1, c, c', h => by
      rw [Function.iterate_succ_apply] at h ⊢
      rw [show (flip bind tm₁.step) (some c) = tm₁.step c from rfl] at h
      cases hstep : tm₁.step c with
      | none => rw [hstep] at h; exact absurd h (by rw [iterate_none]; simp)
      | some d =>
          rw [hstep] at h
          rw [show (flip bind (TM2.step M)) (some (cfg₁ tm₁ tm₂ c v₂ b S₂ T))
                = TM2.step M (cfg₁ tm₁ tm₂ c v₂ b S₂ T) from rfl,
              step_cfg₁ tm₁ tm₂ M hM v₂ b S₂ T hstep]
          exact iterate_cfg₁ M hM v₂ b S₂ T m d c' h

def cfg₂ (c : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) (v₁ : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀))
    (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) :
    TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  ⟨lab₂ tm₁ tm₂ c.l, (v₁, (c.var, b)), pack tm₁ tm₂ S₁ c.stk T⟩

theorem step_cfg₂ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₂.Λ, M (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l))
    (v₁ : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀)) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) {c c' : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ}
    (h : tm₂.step c = some c') :
    TM2.step M (cfg₂ tm₁ tm₂ c v₁ b S₁ T) = some (cfg₂ tm₁ tm₂ c' v₁ b S₁ T) := by
  obtain ⟨l, v₂, S₂⟩ := c
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
      have hh : c' = TM2.stepAux (tm₂.m l) v₂ S₂ := (Option.some.inj h).symm
      subst hh
      simp only [cfg₂, lab₂, hM, TM2.step.eq_2, FinTM2.step, stepAux_tr₂]

theorem iterate_cfg₂ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₂.Λ, M (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l))
    (v₁ : tm₁.σ) (b : Option (tm₂.Γ tm₂.k₀)) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (T : List (tm₂.Γ tm₂.k₀)) :
    ∀ (m : ℕ) (c c' : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ),
      (flip bind tm₂.step)^[m] (some c) = some c' →
      (flip bind (TM2.step M))^[m] (some (cfg₂ tm₁ tm₂ c v₁ b S₁ T))
        = some (cfg₂ tm₁ tm₂ c' v₁ b S₁ T)
  | 0, c, c', h => by
      simp only [Function.iterate_zero, id_eq] at h
      have h' : c = c' := Option.some.inj h
      subst h'; rfl
  | m + 1, c, c', h => by
      rw [Function.iterate_succ_apply] at h ⊢
      rw [show (flip bind tm₂.step) (some c) = tm₂.step c from rfl] at h
      cases hstep : tm₂.step c with
      | none => rw [hstep] at h; exact absurd h (by rw [iterate_none]; simp)
      | some d =>
          rw [hstep] at h
          rw [show (flip bind (TM2.step M)) (some (cfg₂ tm₁ tm₂ c v₁ b S₁ T))
                = TM2.step M (cfg₂ tm₁ tm₂ c v₁ b S₁ T) from rfl,
              step_cfg₂ tm₁ tm₂ M hM v₁ b S₁ T hstep]
          exact iterate_cfg₂ M hM v₁ b S₁ T m d c' h

end BRCompCore

end Turing

namespace Turing

namespace BRCompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)
variable {βΓ : Type} [Inhabited βΓ]

def copyStmt₁ (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  .pop (Sum.inl tm₁.k₁) (fun v o => (v.1, (v.2.1, o.map (fun x => ia₂.invFun (oa₁ x)))))
    (.branch (fun v => v.2.2.isSome)
      (.push (Sum.inr (Sum.inr ()))
        (fun v => (v.2.2).getD (ia₂.invFun default))
        (.goto (fun _ => Sum.inr (Sum.inl 0))))
      (.goto (fun _ => Sum.inr (Sum.inl 1))))

def copyStmt₂ (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, (v.2.1, o)))
    (.branch (fun v => v.2.2.isSome)
      (.push (Sum.inr (Sum.inl tm₂.k₀))
        (fun v => (v.2.2).getD (ia₂.invFun default))
        (.goto (fun _ => Sum.inr (Sum.inl 1))))
      (.goto (fun _ => Sum.inr (Sum.inr tm₂.main))))

def compProg (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .inl l => tr₁ tm₁ tm₂ (tm₁.m l)
  | .inr (.inl 0) => copyStmt₁ tm₁ tm₂ oa₁ ia₂
  | .inr (.inl 1) => copyStmt₂ tm₁ tm₂ ia₂
  | .inr (.inr l) => tr₂ tm₁ tm₂ (tm₂.m l)

theorem compProg_inl (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) (l : tm₁.Λ) :
    compProg tm₁ tm₂ oa₁ ia₂ (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l) := rfl

theorem compProg_inr_inr (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (l : tm₂.Λ) :
    compProg tm₁ tm₂ oa₁ ia₂ (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l) := rfl

theorem step_copy₁_some (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (v : Sta tm₁ tm₂) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (x : tm₁.Γ tm₁.k₁) (xs : List (tm₁.Γ tm₁.k₁)) (hS₁ : S₁ tm₁.k₁ = x :: xs) :
    TM2.step (compProg tm₁ tm₂ oa₁ ia₂) ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
      = some ⟨some (Sum.inr (Sum.inl 0)), (v.1, (v.2.1, some (ia₂.invFun (oa₁ x)))),
          pack tm₁ tm₂ (Function.update S₁ tm₁.k₁ xs) S₂
            (ia₂.invFun (oa₁ x) :: T)⟩ := by
  simp only [compProg, copyStmt₁, TM2.step, TM2.stepAux, hS₁, Option.map_some,
    Option.isSome_some, Option.getD_some, cond_true, List.head?_cons, List.tail_cons,
    pack, pack_update_left, pack_update_tmp, pack_update_right]

theorem step_copy₁_nil (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (v : Sta tm₁ tm₂) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (hS₁ : S₁ tm₁.k₁ = []) :
    TM2.step (compProg tm₁ tm₂ oa₁ ia₂) ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
      = some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ S₁ S₂ T⟩ := by
  have hupd : Function.update S₁ tm₁.k₁ ([] : List (tm₁.Γ tm₁.k₁)) = S₁ := by
    rw [← hS₁]; exact Function.update_eq_self _ _
  rw [← hupd]
  simp [compProg, copyStmt₁, TM2.step, TM2.stepAux, pack, pack_update_tmp, pack_update_right,
    pack_update_left]

theorem step_copy₂_some (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (v : Sta tm₁ tm₂) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀))
    (x : tm₂.Γ tm₂.k₀) (xs : List (tm₂.Γ tm₂.k₀)) (hT : T = x :: xs) :
    TM2.step (compProg tm₁ tm₂ oa₁ ia₂) ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ T⟩
      = some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, some x)),
          pack tm₁ tm₂ S₁ (Function.update S₂ tm₂.k₀ (x :: S₂ tm₂.k₀)) xs⟩ := by
  subst hT
  simp [compProg, copyStmt₂, TM2.step, TM2.stepAux, pack, pack_update_tmp, pack_update_right,
    pack_update_left]

theorem step_copy₂_nil (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (v : Sta tm₁ tm₂) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (S₂ : (k : tm₂.K) → List (tm₂.Γ k)) (T : List (tm₂.Γ tm₂.k₀)) (hT : T = []) :
    TM2.step (compProg tm₁ tm₂ oa₁ ia₂) ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ T⟩
      = some ⟨some (Sum.inr (Sum.inr tm₂.main)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ S₁ S₂ T⟩ := by
  subst hT
  simp only [compProg, copyStmt₂, TM2.step, TM2.stepAux, List.head?_nil, Option.map_none,
    Option.isSome_none, Bool.false_eq_true, cond_false, pack]
  rw [show ([] : List (tm₂.Γ tm₂.k₀)).tail = [] from rfl, pack_update_tmp]

end BRCompCore

end Turing

namespace Turing

namespace BRCompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)
variable {βΓ : Type} [Inhabited βΓ]

end BRCompCore

end Turing

open StateTransition

namespace BRQMCExit

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ : Type*} {σ : Type*}

open Turing.TM2.Stmt

def EvalsToInTime.trans' {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₂ + m₁) :=
  EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂

def EvalsToInTime.mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

theorem flip_bind_step (M : Λ → Turing.TM2.Stmt Γ Λ σ) (c : Turing.TM2.Cfg Γ Λ σ) :
    (flip bind (Turing.TM2.step M)) c = Turing.TM2.step M c := by
  rcases c with ⟨l, v, S⟩
  cases l <;> rfl

def drainDetect (k : K) (A C N : Λ) (flag : σ → Bool) (mark : σ → Bool → σ) :
    Turing.TM2.Stmt Γ Λ σ :=
  peek k (fun v o => mark v o.isNone)
    (branch flag (goto fun _ => N) (goto fun _ => C))

def drainPop (k : K) (A : Λ) : Turing.TM2.Stmt Γ Λ σ :=
  pop k (fun v _ => v) (goto fun _ => A)

variable {M : Λ → Turing.TM2.Stmt Γ Λ σ} {k : K} {A C N : Λ} {flag : σ → Bool}
  {mark : σ → Bool → σ}

theorem step_drain_nil (hA : M A = drainDetect (Γ := Γ) k A C N flag mark)
    (hft : ∀ v, flag (mark v true) = true) (v : σ) (S : ∀ j, List (Γ j)) (hS : S k = []) :
    Turing.TM2.step M ⟨some A, v, S⟩ = some ⟨some N, mark v true, S⟩ := by
  show some (Turing.TM2.stepAux (M A) v S) = _
  rw [hA, drainDetect]
  simp [hS, hft]

theorem step_drain_cons (hA : M A = drainDetect (Γ := Γ) k A C N flag mark)
    (hff : ∀ v, flag (mark v false) = false) (v : σ) (S : ∀ j, List (Γ j))
    (x : Γ k) (xs : List (Γ k)) (hS : S k = x :: xs) :
    Turing.TM2.step M ⟨some A, v, S⟩ = some ⟨some C, mark v false, S⟩ := by
  show some (Turing.TM2.stepAux (M A) v S) = _
  rw [hA, drainDetect]
  simp [hS, hff]

theorem step_drain_pop (hC : M C = drainPop (Γ := Γ) (σ := σ) k A) (v : σ)
    (S : ∀ j, List (Γ j)) (xs : List (Γ k)) (hS : S k = x :: xs) :
    Turing.TM2.step M ⟨some C, v, S⟩ = some ⟨some A, v, Function.update S k xs⟩ := by
  show some (Turing.TM2.stepAux (M C) v S) = _
  rw [hC, drainPop]
  simp [hS]

def drain_stack (hA : M A = drainDetect (Γ := Γ) k A C N flag mark)
    (hC : M C = drainPop (Γ := Γ) (σ := σ) k A)
    (hft : ∀ v, flag (mark v true) = true) (hff : ∀ v, flag (mark v false) = false)
    (L : List (Γ k)) (v : σ) (S : ∀ j, List (Γ j)) (hS : S k = L) :
    EvalsToInTime (Turing.TM2.step M) ⟨some A, v, S⟩
      (some ⟨some N, mark ((fun w => mark w false)^[L.length] v) true,
        Function.update S k []⟩) (2 * L.length + 1) := by
  induction L generalizing v S with
  | nil =>
    have hstep := step_drain_nil hA hft v S hS
    have hupd : Function.update S k ([] : List (Γ k)) = S := by
      rw [← hS]; exact Function.update_eq_self k S
    refine ⟨⟨1, ?_⟩, by simp⟩
    rw [Function.iterate_one, flip_bind_step M, hstep]
    simp only [List.length_nil, Function.iterate_zero_apply]
    rw [hupd]
  | cons x xs ih =>
    have hstep1 := step_drain_cons hA hff v S x xs hS
    have hstep2 := step_drain_pop hC (mark v false) (S := S) xs (x := x) hS
    have hS' : Function.update S k xs k = xs := by simp
    have ih' := ih (mark v false) (Function.update S k xs) hS'
    have e1 : EvalsToInTime (Turing.TM2.step M) ⟨some A, v, S⟩
        (some ⟨some C, mark v false, S⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one, flip_bind_step M, hstep1]⟩, by simp⟩
    have e2 : EvalsToInTime (Turing.TM2.step M) ⟨some C, mark v false, S⟩
        (some ⟨some A, mark v false, Function.update S k xs⟩) 1 :=
      ⟨⟨1, by rw [Function.iterate_one, flip_bind_step M, hstep2]⟩, by simp⟩
    have hfin : EvalsToInTime (Turing.TM2.step M) ⟨some A, v, S⟩
        (some ⟨some N, mark ((fun w => mark w false)^[xs.length] (mark v false)) true,
          Function.update (Function.update S k xs) k []⟩) (2 * xs.length + 1 + 2) :=
      EvalsToInTime.trans' (EvalsToInTime.trans' e1 e2) ih'
    have hiter : ((fun w => mark w false)^[xs.length] (mark v false))
        = (fun w => mark w false)^[(x :: xs).length] v := by
      rw [List.length_cons, Function.iterate_succ_apply]
    have hupd2 : Function.update (Function.update S k xs) k ([] : List (Γ k))
        = Function.update S k [] := by simp
    rw [hiter, hupd2] at hfin
    have hb : 2 * (x :: xs).length + 1 = 2 * xs.length + 1 + 2 := by
      simp only [List.length_cons]
      omega
    refine ⟨hfin.toEvalsTo, ?_⟩
    rw [hb]
    exact hfin.steps_le_m

def drain_stack' (hA : M A = drainDetect (Γ := Γ) k A C N flag mark)
    (hC : M C = drainPop (Γ := Γ) (σ := σ) k A)
    (hft : ∀ v, flag (mark v true) = true) (hff : ∀ v, flag (mark v false) = false)
    (v : σ) (S : ∀ j, List (Γ j)) :
    EvalsToInTime (Turing.TM2.step M) ⟨some A, v, S⟩
      (some ⟨some N, mark ((fun w => mark w false)^[(S k).length] v) true,
        Function.update S k []⟩) (2 * (S k).length + 1) :=
  drain_stack hA hC hft hff (S k) v S rfl

def EvalsToInTime.congr_cfg {α : Type*} {f : α → Option α} {a a' : α} {b b' : Option α} {m : ℕ}
    (ha : a = a') (hb : b = b') (h : EvalsToInTime f a b m) : EvalsToInTime f a' b' m := by
  subst ha; subst hb; exact h

def tm2OutputsInTime_of_cfg {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {n : ℕ} {c : tm.Cfg}
    (h : EvalsToInTime (Turing.TM2.step tm.m) (Turing.initList tm l) (some c) n)
    (hc : c = Turing.haltList tm out) : Turing.TM2OutputsInTime tm l (some out) n := by
  subst c
  unfold Turing.TM2OutputsInTime
  exact h

def cfg_of_tm2OutputsInTime {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {n : ℕ} (h : Turing.TM2OutputsInTime tm l (some out) n) :
    EvalsToInTime (Turing.TM2.step tm.m) (Turing.initList tm l) (some (Turing.haltList tm out)) n := by
  unfold Turing.TM2OutputsInTime at h
  exact h

def initStacks (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) : ∀ k, List (tm.Γ k) :=
  fun k => @dite (List (tm.Γ k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀)
    (fun h => by rw [h]; exact l) fun _ => []

theorem mk_initList {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)} {v : tm.σ}
    {S : ∀ k, List (tm.Γ k)} (hv : v = tm.initialState) (hS : S = initStacks tm l) :
    (⟨some tm.main, v, S⟩ : tm.Cfg) = Turing.initList tm l := by
  subst hv
  subst hS
  rfl

def goto_step {M : Λ → Turing.TM2.Stmt Γ Λ σ} {A B : Λ} (h : M A = goto (fun _ => B))
    (v : σ) (S : ∀ j, List (Γ j)) :
    EvalsToInTime (Turing.TM2.step M) ⟨some A, v, S⟩ (some ⟨some B, v, S⟩) 1 := by
  have hstep : Turing.TM2.step M ⟨some A, v, S⟩ = some ⟨some B, v, S⟩ := by
    show some (Turing.TM2.stepAux (M A) v S) = _
    rw [h]
    rfl
  exact ⟨⟨1, by rw [Function.iterate_one, flip_bind_step M, hstep]⟩, by simp⟩

def haltStacks (tm : Turing.FinTM2) (out : List (tm.Γ tm.k₁)) : ∀ k, List (tm.Γ k) :=
  fun k => @dite (List (tm.Γ k)) (k = tm.k₁) (tm.kDecidableEq k tm.k₁)
    (fun h => by rw [h]; exact out) fun _ => []

theorem mk_haltList {tm : Turing.FinTM2} {out : List (tm.Γ tm.k₁)} {v : tm.σ}
    {S : ∀ k, List (tm.Γ k)} (hv : v = tm.initialState) (hS : S = haltStacks tm out) :
    (⟨none, v, S⟩ : tm.Cfg) = Turing.haltList tm out := by
  subst hv
  subst hS
  rfl

def halt_at (hN : M N = load (fun _ : σ => v₀) halt) (v : σ) (S : ∀ j, List (Γ j)) :
    EvalsToInTime (Turing.TM2.step M) ⟨some N, v, S⟩ (some ⟨none, v₀, S⟩) 1 := by
  have hstep : Turing.TM2.step M ⟨some N, v, S⟩ = some ⟨none, v₀, S⟩ := by
    show some (Turing.TM2.stepAux (M N) v S) = _
    rw [hN]
    rfl
  exact ⟨⟨1, by rw [Function.iterate_one, flip_bind_step M, hstep]⟩, by simp⟩

def drain_then_halt (hA : M A = drainDetect (Γ := Γ) k A C N flag mark)
    (hC : M C = drainPop (Γ := Γ) (σ := σ) k A)
    (hft : ∀ v, flag (mark v true) = true) (hff : ∀ v, flag (mark v false) = false)
    (hN : M N = load (fun _ : σ => v₀) halt)
    (L : List (Γ k)) (v : σ) (S : ∀ j, List (Γ j)) (hS : S k = L) :
    EvalsToInTime (Turing.TM2.step M) ⟨some A, v, S⟩
      (some ⟨none, v₀, Function.update S k []⟩) (1 + (2 * L.length + 1)) := by
  exact EvalsToInTime.trans' (drain_stack hA hC hft hff L v S hS) (halt_at hN _ _)

def exit_stage_one {tm : Turing.FinTM2} {out : List (tm.Γ tm.k₁)} {k : tm.K} {A C N : tm.Λ}
    {flag : tm.σ → Bool} {mark : tm.σ → Bool → tm.σ}
    (hA : tm.m A = drainDetect (Γ := tm.Γ) k A C N flag mark)
    (hC : tm.m C = drainPop (Γ := tm.Γ) (σ := tm.σ) k A)
    (hft : ∀ v, flag (mark v true) = true) (hff : ∀ v, flag (mark v false) = false)
    (hN : tm.m N = load (fun _ : tm.σ => tm.initialState) halt)
    (hk : k ≠ tm.k₁) (v : tm.σ) (S : ∀ j, List (tm.Γ j))
    (hS : ∀ j, j ≠ k → S j = haltStacks tm out j) :
    EvalsToInTime (Turing.TM2.step tm.m) ⟨some A, v, S⟩
      (some (Turing.haltList tm out)) (1 + (2 * (S k).length + 1)) := by
  have h1 := drain_stack' (M := tm.m) hA hC hft hff (v := v) (S := S)
  have h2 := halt_at (M := tm.m) (N := N) (v₀ := tm.initialState) hN
    (mark ((fun w => mark w false)^[(S k).length] v) true) (Function.update S k [])
  have h3 := EvalsToInTime.trans' h1 h2
  have hcfg : (⟨none, tm.initialState, Function.update S k []⟩ : tm.Cfg) =
      Turing.haltList tm out := by
    refine mk_haltList (hv := rfl) ?_
    funext j
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self]
      simp [haltStacks, hk]
    · rw [Function.update_of_ne hj, hS j hj]
  have hcfg' : (some ⟨none, tm.initialState, Function.update S k []⟩ : Option tm.Cfg)
      = some (Turing.haltList tm out) := by rw [hcfg]
  exact EvalsToInTime.congr_cfg rfl hcfg' h3

@[simp] theorem initStacks_k0 (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) :
    initStacks tm l tm.k₀ = l := by
  simp [initStacks]

@[simp] theorem haltStacks_k1 (tm : Turing.FinTM2) (out : List (tm.Γ tm.k₁)) :
    haltStacks tm out tm.k₁ = out := by
  simp [haltStacks]

@[simp] theorem initList_stk (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    (Turing.initList tm l).stk k = initStacks tm l k := rfl

@[simp] theorem haltList_stk (tm : Turing.FinTM2) (out : List (tm.Γ tm.k₁)) (k : tm.K) :
    (Turing.haltList tm out).stk k = haltStacks tm out k := rfl

def tm2OutputsInTime_mono {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {out : Option (List (tm.Γ tm.k₁))} {m m' : ℕ} (h : Turing.TM2OutputsInTime tm l out m)
    (hm : m ≤ m') : Turing.TM2OutputsInTime tm l out m' :=
  EvalsToInTime.mono h hm

end BRQMCExit

namespace Turing

namespace BRCompCore

variable {tm₁ : FinTM2} {tm₂ : FinTM2}
variable {βΓ : Type} [Inhabited βΓ]

noncomputable def copy₁_trace (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    ∀ (L : List (tm₁.Γ tm₁.k₁)) (v : Sta tm₁ tm₂)
      (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k))
      (T : List (tm₂.Γ tm₂.k₀)), S₁ tm₁.k₁ = L →
      EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
        ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
        (some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ (Function.update S₁ tm₁.k₁ []) S₂
            ((L.map (fun x => ia₂.invFun (oa₁ x))).reverse ++ T)⟩) (L.length + 1)
  | [], v, S₁, S₂, T, hL => by
      have hupd : Function.update S₁ tm₁.k₁ ([] : List (tm₁.Γ tm₁.k₁)) = S₁ := by
        rw [← hL]; exact Function.update_eq_self _ _
      rw [hupd]
      have hstep := step_copy₁_nil tm₁ tm₂ oa₁ ia₂ v S₁ S₂ T hL
      have this := BRQMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      refine ⟨⟨1, ?_⟩, by simp⟩
      rw [Function.iterate_one, this]
      exact hstep
  | x :: xs, v, S₁, S₂, T, hL => by
      have hstep := step_copy₁_some tm₁ tm₂ oa₁ ia₂ v S₁ S₂ T x xs hL
      have this := BRQMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      have e1 : EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
          ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
          (some ⟨some (Sum.inr (Sum.inl 0)), (v.1, (v.2.1, some (ia₂.invFun (oa₁ x)))),
            pack tm₁ tm₂ (Function.update S₁ tm₁.k₁ xs) S₂ (ia₂.invFun (oa₁ x) :: T)⟩) 1 := by
        refine ⟨⟨1, ?_⟩, by simp⟩
        rw [Function.iterate_one, this]
        exact hstep
      refine (BRQMCExit.EvalsToInTime.trans' e1 (copy₁_trace oa₁ ia₂ xs (v.1, (v.2.1, some (ia₂.invFun (oa₁ x))))
        (Function.update S₁ tm₁.k₁ xs) S₂ (ia₂.invFun (oa₁ x) :: T) (by simp)))
        |> BRQMCExit.EvalsToInTime.congr_cfg rfl (by
            simp only [List.map_cons, List.reverse_cons, List.map_append, List.append_assoc,
              List.singleton_append, List.append_nil, List.nil_append, Function.update_idem])
        |> fun h => BRQMCExit.EvalsToInTime.mono h (by simp only [List.length_cons]; omega)

noncomputable def copy₂_trace (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    ∀ (L : List (tm₂.Γ tm₂.k₀)) (v : Sta tm₁ tm₂)
      (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k)),
      EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
        ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ L⟩
        (some ⟨some (Sum.inr (Sum.inr tm₂.main)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ S₁ (Function.update S₂ tm₂.k₀ (L.reverse ++ S₂ tm₂.k₀)) []⟩) (L.length + 1)
  | [], v, S₁, S₂ => by
      have hstep := step_copy₂_nil tm₁ tm₂ oa₁ ia₂ v S₁ S₂ [] rfl
      have this := BRQMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ []⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      have hupd : Function.update S₂ tm₂.k₀ (([] : List (tm₂.Γ tm₂.k₀)).reverse ++ S₂ tm₂.k₀)
          = S₂ := by simp
      rw [hupd]
      refine ⟨⟨1, ?_⟩, by simp⟩
      rw [Function.iterate_one, this]
      exact hstep
  | x :: xs, v, S₁, S₂ => by
      have hstep := step_copy₂_some tm₁ tm₂ oa₁ ia₂ v S₁ S₂ (x :: xs) x xs rfl
      have this := BRQMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ (x :: xs)⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      have e1 : EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
          ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ (x :: xs)⟩
          (some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, some x)),
            pack tm₁ tm₂ S₁ (Function.update S₂ tm₂.k₀ (x :: S₂ tm₂.k₀)) xs⟩) 1 := by
        refine ⟨⟨1, ?_⟩, by simp⟩
        rw [Function.iterate_one, this]
        exact hstep
      refine (BRQMCExit.EvalsToInTime.trans' e1 (copy₂_trace oa₁ ia₂ xs (v.1, (v.2.1, some x)) S₁
        (Function.update S₂ tm₂.k₀ (x :: S₂ tm₂.k₀))))
        |> BRQMCExit.EvalsToInTime.congr_cfg rfl (by
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
              Function.update_idem, Function.update_self])
        |> fun h => BRQMCExit.EvalsToInTime.mono h (by simp only [List.length_cons]; omega)

end BRCompCore

end Turing

attribute [instance] Turing.FinTM2.kDecidableEq Turing.FinTM2.kFin Turing.FinTM2.ΛFin
  Turing.FinTM2.σFin Turing.FinTM2.Γk₀Fin

namespace Turing

namespace TM2

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushes q
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ => 0
  | .halt => 0

variable [Fintype K] [DecidableEq K]

def volume (s : (k : K) → List (Γ k)) : ℕ := ∑ k, (s k).length

theorem length_update (s : (k : K) → List (Γ k)) (k : K) (v : List (Γ k)) :
    (fun j => (Function.update s k v j).length) =
      Function.update (fun j => (s j).length) k v.length := by
  funext j
  by_cases h : j = k
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem volume_update (s : (k : K) → List (Γ k)) (k : K) (v : List (Γ k)) :
    volume (Function.update s k v) + (s k).length = volume s + v.length := by
  classical
  unfold volume
  rw [length_update, Finset.sum_update_of_mem (Finset.mem_univ k)]
  have hh := Finset.sum_erase_add (Finset.univ : Finset K) (fun j => (s j).length)
    (Finset.mem_univ k)
  rw [Finset.sdiff_singleton_eq_erase]
  omega

theorem stepAux_volume (q : Stmt Γ Λ σ) (v : σ) (s : (k : K) → List (Γ k)) :
    volume (TM2.stepAux q v s).stk ≤ volume s + pushes q := by
  induction q generalizing v s with
  | push k g q ih =>
      have hv := volume_update s k (g v :: s k)
      simp only [List.length_cons] at hv
      have hq := ih v (Function.update s k (g v :: s k))
      simp only [TM2.stepAux, pushes]
      omega
  | peek k g q ih => exact ih _ _
  | pop k g q ih =>
      have hv := volume_update s k (s k).tail
      have hl := List.length_tail (l := s k)
      have hq := ih (g v (s k).head?) (Function.update s k (s k).tail)
      simp only [TM2.stepAux, pushes]
      omega
  | load g q ih => exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v
      · simp only [TM2.stepAux, hg, Bool.cond_false, pushes]
        exact (ihr v s).trans (Nat.add_le_add_left (le_max_right (pushes q) _) _)
      · simp only [TM2.stepAux, hg, Bool.cond_true, pushes]
        exact (ihq v s).trans (Nat.add_le_add_left (le_max_left _ (pushes r)) _)
  | goto g => simp only [TM2.stepAux, pushes, Nat.add_zero]; exact le_refl _
  | halt => simp only [TM2.stepAux, pushes, Nat.add_zero]; exact le_refl _

end TM2

open TM2 in

noncomputable def FinTM2.growth (tm : FinTM2) : ℕ := ∑ l, TM2.pushes (tm.m l)

namespace FinTM2

variable (tm : FinTM2)

theorem flip_bind_none : (flip bind tm.step) (none : Option tm.Cfg) = none := rfl

theorem flip_bind_some (c : tm.Cfg) : (flip bind tm.step) (some c) = tm.step c := rfl

theorem step_volume {a b : tm.Cfg} (h : tm.step a = some b) :
    TM2.volume b.stk ≤ TM2.volume a.stk + tm.growth := by
  classical
  obtain ⟨l, v, s⟩ := a
  cases l with
  | none => exact absurd h (by simp [FinTM2.step, TM2.step])
  | some l =>
      have hb : b = TM2.stepAux (tm.m l) v s := (Option.some.inj h).symm
      rw [hb, FinTM2.growth]
      refine (TM2.stepAux_volume _ _ _).trans (Nat.add_le_add_left ?_ _)
      exact Finset.single_le_sum (f := fun x => TM2.pushes (tm.m x))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)

theorem iterate_volume (tm : FinTM2) : ∀ (m : ℕ) (a b : tm.Cfg),
    (flip bind tm.step)^[m] (some a) = some b →
      TM2.volume b.stk ≤ TM2.volume a.stk + m * tm.growth
  | 0, a, b, h => by
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h; simp
  | m + 1, a, b, h => by
      rw [Function.iterate_succ_apply'] at h
      cases hprev : (flip bind tm.step)^[m] (some a) with
      | none => rw [hprev, tm.flip_bind_none] at h; exact absurd h (by simp)
      | some c =>
          rw [hprev, tm.flip_bind_some] at h
          have ih := iterate_volume tm m a c hprev
          have hs := tm.step_volume h
          have hmul : (m + 1) * tm.growth = m * tm.growth + tm.growth := Nat.succ_mul _ _
          rw [hmul]
          omega

theorem volume_initList (s : List (tm.Γ tm.k₀)) : TM2.volume (initList tm s).stk = s.length := by
  classical
  unfold TM2.volume
  rw [Finset.sum_eq_single tm.k₀]
  · simp [initList]
  · intro k _ hk
    simp only [initList, dif_neg hk, List.length_nil]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem volume_haltList (s : List (tm.Γ tm.k₁)) : TM2.volume (haltList tm s).stk = s.length := by
  classical
  unfold TM2.volume
  rw [Finset.sum_eq_single tm.k₁]
  · simp [haltList]
  · intro k _ hk
    simp only [haltList, dif_neg hk, List.length_nil]
  · intro h; exact absurd (Finset.mem_univ _) h

end FinTM2

end Turing

namespace StateTransition

variable {α : Type*}

def EvalsToInTime.mono {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

end StateTransition

namespace Turing

theorem TM2OutputsInTime.output_length_le {tm : FinTM2} {s : List (tm.Γ tm.k₀)}
    {t : List (tm.Γ tm.k₁)} {n : ℕ}
    (h : TM2OutputsInTime tm s (some t) n) : t.length ≤ s.length + n * tm.growth := by
  have hvol := tm.iterate_volume h.steps (initList tm s) (haltList tm t) h.evals_in_steps
  rw [tm.volume_initList, tm.volume_haltList] at hvol
  exact hvol.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end Turing

namespace Turing

open Polynomial in

noncomputable def FinTM2.sizeBound (tm : FinTM2) (p : Polynomial ℕ) : Polynomial ℕ :=
  X + p * C tm.growth

namespace FinTM2

theorem eval_sizeBound (tm : FinTM2) (p : Polynomial ℕ) (n : ℕ) :
    (tm.sizeBound p).eval n = n + p.eval n * tm.growth := by
  simp [sizeBound]

theorem eval_comp_sizeBound (tm : FinTM2) (q p : Polynomial ℕ) (n : ℕ) :
    (q.comp (tm.sizeBound p)).eval n = q.eval (n + p.eval n * tm.growth) := by
  rw [Polynomial.eval_comp, tm.eval_sizeBound]

end FinTM2

theorem TM2OutputsInTime.length_le_sizeBound {tm : FinTM2} {s : List (tm.Γ tm.k₀)}
    {t : List (tm.Γ tm.k₁)} {p : Polynomial ℕ}
    (h : TM2OutputsInTime tm s (some t) (p.eval s.length)) :
    t.length ≤ (tm.sizeBound p).eval s.length := by
  rw [tm.eval_sizeBound]
  exact TM2OutputsInTime.output_length_le h

end Turing

namespace Turing

namespace BRCompCore

open Polynomial

theorem initStacks_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    BRQMCExit.initStacks tm l = Function.update (fun k => ([] : List (tm.Γ k))) tm.k₀ l := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [BRQMCExit.initStacks]
  · simp [BRQMCExit.initStacks, Function.update, h]

def compInit (tm₁ tm₂ : FinTM2) : Sta tm₁ tm₂ :=
  (tm₁.initialState, (tm₂.initialState, none))

variable {tm₁ : FinTM2} {tm₂ : FinTM2}
variable {βΓ : Type} [Inhabited βΓ]

noncomputable abbrev compTM (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) : FinTM2 where
  K := Key tm₁ tm₂
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := Sum.inl tm₁.k₀
  k₁ := Sum.inr (Sum.inl tm₂.k₁)
  Γ := Gam tm₁ tm₂
  Λ := Lab tm₁ tm₂
  main := Sum.inl tm₁.main
  ΛFin := inferInstance
  σ := Sta tm₁ tm₂
  initialState := compInit tm₁ tm₂
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := compProg tm₁ tm₂ oa₁ ia₂

theorem pack_initStacks (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (l : List (tm₁.Γ tm₁.k₀)) :
    pack tm₁ tm₂ (BRQMCExit.initStacks tm₁ l) (fun _ => []) []
      = BRQMCExit.initStacks (compTM oa₁ ia₂) l := by
  funext k
  rcases k with a | (b | u)
  · show BRQMCExit.initStacks tm₁ l a = BRQMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inl a)
    unfold BRQMCExit.initStacks
    by_cases h : a = tm₁.k₀
    · subst h
      rw [dif_pos rfl, dif_pos rfl]
    · rw [dif_neg h, dif_neg (by simpa using h)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inl b))))
        = BRQMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inr (Sum.inl b))
    unfold BRQMCExit.initStacks
    rw [dif_neg (show (Sum.inr (Sum.inl b) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₀ from
      by intro e; cases e)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inr u))))
        = BRQMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inr (Sum.inr u))
    unfold BRQMCExit.initStacks
    rw [dif_neg (show (Sum.inr (Sum.inr u) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₀ from
      by intro e; cases e)]

theorem pack_haltStacks (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (u : List (tm₂.Γ tm₂.k₁)) :
    pack tm₁ tm₂ (fun _ => []) (BRQMCExit.haltStacks tm₂ u) []
      = BRQMCExit.haltStacks (compTM oa₁ ia₂) u := by
  funext k
  rcases k with a | (b | uu)
  · show ([] : List (Gam tm₁ tm₂ (Sum.inl a)))
        = BRQMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inl a)
    unfold BRQMCExit.haltStacks
    rw [dif_neg (show (Sum.inl a : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₁ from
      by intro e; cases e)]
  · show BRQMCExit.haltStacks tm₂ u b = BRQMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inr (Sum.inl b))
    unfold BRQMCExit.haltStacks
    by_cases h : b = tm₂.k₁
    · subst h
      rw [dif_pos rfl, dif_pos rfl]
    · rw [dif_neg h, dif_neg (by simpa using h)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inr uu))))
        = BRQMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inr (Sum.inr uu))
    unfold BRQMCExit.haltStacks
    rw [dif_neg (show (Sum.inr (Sum.inr uu) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₁ from
      by intro e; cases e)]

theorem update_haltStacks_self (t : List (tm₁.Γ tm₁.k₁)) :
    Function.update (BRQMCExit.haltStacks tm₁ t) tm₁.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = tm₁.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]
    simp [BRQMCExit.haltStacks, h]

noncomputable def phase₁ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₁.Λ, M (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l))
    {l : List (tm₁.Γ tm₁.k₀)} {t : List (tm₁.Γ tm₁.k₁)} {N : ℕ}
    (h : TM2OutputsInTime tm₁ l (some t) N) :
    EvalsToInTime (TM2.step M)
      ⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
        pack tm₁ tm₂ (BRQMCExit.initStacks tm₁ l) (fun _ => []) []⟩
      (some ⟨some (Sum.inr (Sum.inl 0)), compInit tm₁ tm₂,
        pack tm₁ tm₂ (BRQMCExit.haltStacks tm₁ t) (fun _ => []) []⟩) N := by
  have h1 := iterate_cfg₁ (tm₁ := tm₁) (tm₂ := tm₂) (M := M) hM tm₂.initialState
    (none : Option (tm₂.Γ tm₂.k₀)) (fun _ => []) [] h.steps
    (Turing.initList tm₁ l) (Turing.haltList tm₁ t) h.evals_in_steps
  exact ⟨⟨h.steps, h1⟩, h.steps_le_m⟩

noncomputable def phase₂ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₂.Λ, M (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l))
    {S₁ : (k : tm₁.K) → List (tm₁.Γ k)}
    {l : List (tm₂.Γ tm₂.k₀)} {u : List (tm₂.Γ tm₂.k₁)} {M' : ℕ}
    (h : TM2OutputsInTime tm₂ l (some u) M') :
    EvalsToInTime (TM2.step M)
      ⟨some (Sum.inr (Sum.inr tm₂.main)), compInit tm₁ tm₂,
        pack tm₁ tm₂ S₁ (BRQMCExit.initStacks tm₂ l) []⟩
      (some ⟨none, compInit tm₁ tm₂, pack tm₁ tm₂ S₁ (BRQMCExit.haltStacks tm₂ u) []⟩) M' := by
  have h1 := iterate_cfg₂ (tm₁ := tm₁) (tm₂ := tm₂) (M := M) hM tm₁.initialState
    (none : Option (tm₂.Γ tm₂.k₀)) S₁ [] h.steps
    (Turing.initList tm₂ l) (Turing.haltList tm₂ u) h.evals_in_steps
  exact ⟨⟨h.steps, h1⟩, h.steps_le_m⟩

noncomputable def comp_run (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    {l : List (tm₁.Γ tm₁.k₀)} {t : List (tm₁.Γ tm₁.k₁)} {u : List (tm₂.Γ tm₂.k₁)}
    {N M' : ℕ} (h₁ : TM2OutputsInTime tm₁ l (some t) N)
    (h₂ : TM2OutputsInTime tm₂ (t.map (fun x => ia₂.invFun (oa₁ x))) (some u) M') :
    EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
      ⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
        pack tm₁ tm₂ (BRQMCExit.initStacks tm₁ l) (fun _ => []) []⟩
      (some ⟨none, compInit tm₁ tm₂,
        pack tm₁ tm₂ (fun _ => []) (BRQMCExit.haltStacks tm₂ u) []⟩)
      (M' + ((t.length + 1) + ((t.length + 1) + N))) := by
  have hP1 := phase₁ (tm₁ := tm₁) (tm₂ := tm₂) (compProg tm₁ tm₂ oa₁ ia₂) (fun _ => rfl) h₁
  have hC1 := copy₁_trace (tm₁ := tm₁) (tm₂ := tm₂) oa₁ ia₂ t (compInit tm₁ tm₂)
    (BRQMCExit.haltStacks tm₁ t) (fun _ => []) [] (BRQMCExit.haltStacks_k1 tm₁ t)
  have hC2 := copy₂_trace (tm₁ := tm₁) (tm₂ := tm₂) oa₁ ia₂
    ((t.map (fun x => ia₂.invFun (oa₁ x))).reverse) (compInit tm₁ tm₂)
    (Function.update (BRQMCExit.haltStacks tm₁ t) tm₁.k₁ []) (fun _ => [])
  have hP2 := phase₂ (tm₁ := tm₁) (tm₂ := tm₂) (compProg tm₁ tm₂ oa₁ ia₂) (fun _ => rfl)
    (S₁ := Function.update (BRQMCExit.haltStacks tm₁ t) tm₁.k₁ []) h₂

  have hC1' := hC1
  simp only [compInit, List.append_nil] at hC1'

  have hC2' := hC2
  simp only [compInit, ← initStacks_eq_update, List.reverse_reverse, List.append_nil] at hC2'
  have hchain := BRQMCExit.EvalsToInTime.trans'
    (BRQMCExit.EvalsToInTime.trans' (BRQMCExit.EvalsToInTime.trans' hP1 hC1') hC2') hP2
  simpa only [update_haltStacks_self, List.length_reverse, List.length_map] using hchain

noncomputable def tm2OutputsInTime_comp (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ)
    (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    {l : List (tm₁.Γ tm₁.k₀)} {t : List (tm₁.Γ tm₁.k₁)} {u : List (tm₂.Γ tm₂.k₁)}
    {N M' : ℕ} (h₁ : TM2OutputsInTime tm₁ l (some t) N)
    (h₂ : TM2OutputsInTime tm₂ (t.map (fun x => ia₂.invFun (oa₁ x))) (some u) M') :
    TM2OutputsInTime (compTM oa₁ ia₂) l (some u)
      (M' + ((t.length + 1) + ((t.length + 1) + N))) := by
  have hrun := comp_run (tm₁ := tm₁) (tm₂ := tm₂) oa₁ ia₂ h₁ h₂
  have hstart : Turing.initList (compTM oa₁ ia₂) l =
      (⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
        pack tm₁ tm₂ (BRQMCExit.initStacks tm₁ l) (fun _ => []) []⟩ :
        TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := by
    have h1 : Turing.initList (compTM oa₁ ia₂) l =
        (⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
          BRQMCExit.initStacks (compTM oa₁ ia₂) l⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := rfl
    rw [h1, ← pack_initStacks]
  have hend : (⟨none, compInit tm₁ tm₂,
        pack tm₁ tm₂ (fun _ => []) (BRQMCExit.haltStacks tm₂ u) []⟩ :
        TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      = Turing.haltList (compTM oa₁ ia₂) u := by
    have h1 : Turing.haltList (compTM oa₁ ia₂) u =
        (⟨none, compInit tm₁ tm₂, BRQMCExit.haltStacks (compTM oa₁ ia₂) u⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := rfl
    rw [h1, ← pack_haltStacks]
  have h := hrun
  rw [← hstart, hend] at h
  exact BRQMCExit.tm2OutputsInTime_of_cfg h rfl

theorem poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval_add, Polynomial.eval_add]; exact add_le_add hp hq
  | monomial n c =>
      rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem comp_time_le (tm : FinTM2) (p q : Polynomial ℕ) (n Lt N M' : ℕ)
    (hN : N ≤ p.eval n) (hLt : Lt ≤ (tm.sizeBound p).eval n) (hM : M' ≤ q.eval Lt) :
    M' + ((Lt + 1) + ((Lt + 1) + N)) ≤
      (p + C 2 * (tm.sizeBound p + 1) + q.comp (tm.sizeBound p)).eval n := by
  have hSB : (tm.sizeBound p).eval n = n + p.eval n * tm.growth := tm.eval_sizeBound p n
  have h1 : (p + C 2 * (tm.sizeBound p + 1) + q.comp (tm.sizeBound p)).eval n
      = p.eval n + 2 * ((tm.sizeBound p).eval n + 1) + q.eval ((tm.sizeBound p).eval n) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_comp]
  rw [h1, hSB]
  have hmono : q.eval Lt ≤ q.eval (n + p.eval n * tm.growth) := by
    rw [hSB] at hLt
    exact poly_eval_mono q hLt
  omega

end BRCompCore

end Turing
end BRCompSection

namespace BREnc
open Turing OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OnlineCRS.Combine
  ChvatalOneHard398.SAT.Bridge
abbrev K3 := Option Bool
abbrev K3.a : K3 := none
abbrev K3.b : K3 := some false
abbrev K3.c : K3 := some true
abbrev L2 := Bool
abbrev L2.one : L2 := false
abbrev L2.two : L2 := true
def GE : K3 → Type
  | none => Sym
  | some false => Sym
  | some true => Bool
def encCode : L2 → TM2.Stmt GE L2 (Option Sym)
  | false => .pop K3.a (fun _ o => o)
      (.branch (fun v => v.isSome) (.push K3.b (fun v => v.getD 0) (.goto fun _ => L2.one))
        (.goto fun _ => L2.two))
  | true => .pop K3.b (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push K3.c (fun _ => false) (.push K3.c (fun v => decide (2 ≤ (v.getD 0).val))
          (.push K3.c (fun _ => true) (.push K3.c (fun v => decide ((v.getD 0).val % 2 = 1))
            (.push K3.c (fun _ => true) (.goto fun _ => L2.two))))))
        .halt)
def tmEnc : FinTM2 where
  K := K3
  k₀ := K3.a
  k₁ := K3.c
  Γ := GE
  Λ := L2
  main := L2.one
  σ := Option Sym
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Sym)
  m := encCode
def mkE (x y : List Sym) (z : List Bool) : ∀ k, List (GE k)
  | none => x
  | some false => y
  | some true => z
theorem step1_cons (s : Sym) (x y : List Sym) (z : List Bool) (v : Option Sym) :
    TM2.step encCode ⟨some L2.one, v, mkE (s :: x) y z⟩ =
      some ⟨some L2.one, some s, mkE x (s :: y) z⟩ := by
  have hS : (Function.update (Function.update (mkE (s :: x) y z) K3.a x) K3.b (s :: y) :
      ∀ k, List (GE k)) = mkE x (s :: y) z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem step1_nil (y : List Sym) (z : List Bool) (v : Option Sym) :
    TM2.step encCode ⟨some L2.one, v, mkE [] y z⟩ =
      some ⟨some L2.two, none, mkE [] y z⟩ := by
  have hS : (Function.update (mkE [] y z) K3.a [] : ∀ k, List (GE k)) = mkE [] y z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem step2_cons (s : Sym) (y : List Sym) (z : List Bool) (v : Option Sym) :
    TM2.step encCode ⟨some L2.two, v, mkE [] (s :: y) z⟩ =
      some ⟨some L2.two, some s, mkE [] y (quote (symCode s) ++ z)⟩ := by
  have hS : (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (mkE [] (s :: y) z) K3.b y) K3.c (false :: z)) K3.c
        (decide (2 ≤ s.val) :: false :: z)) K3.c (true :: decide (2 ≤ s.val) :: false :: z)) K3.c
          (decide (s.val % 2 = 1) :: true :: decide (2 ≤ s.val) :: false :: z)) K3.c
            (true :: decide (s.val % 2 = 1) :: true :: decide (2 ≤ s.val) :: false :: z) :
      ∀ k, List (GE k)) = mkE [] y (quote (symCode s) ++ z) := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem step2_nil (z : List Bool) (v : Option Sym) :
    TM2.step encCode ⟨some L2.two, v, mkE [] [] z⟩ =
      some ⟨none, none, mkE [] [] z⟩ := by
  have hS : (Function.update (mkE [] [] z) K3.b [] : ∀ k, List (GE k)) = mkE [] [] z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
open StateTransition
def ofStep {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_refl _⟩
def tr' {α : Type} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₂ + m₁) :=
  EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂
def mono' {α : Type} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩
def castE {α : Type} {f : α → Option α} {a a' : α} {b b' : Option α} {m : ℕ}
    (ha : a = a') (hb : b = b') (h : EvalsToInTime f a b m) : EvalsToInTime f a' b' m := by
  subst ha; subst hb; exact h
def castT {tm : FinTM2} {l l' : List (tm.Γ tm.k₀)} {o o' : Option (List (tm.Γ tm.k₁))} {m : ℕ}
    (hl : l = l') (ho : o = o') (h : TM2OutputsInTime tm l o m) : TM2OutputsInTime tm l' o' m := by
  subst hl; subst ho; exact h
theorem encodeList_append (l₁ l₂ : List Sym) :
    encodeList symCode (l₁ ++ l₂) = encodeList symCode l₁ ++ encodeList symCode l₂ := by
  induction l₁ with
  | nil => rfl
  | cons s l ih => simp [encodeList, ih]
def run1 (x y : List Sym) (z : List Bool) (v : Option Sym) :
    EvalsToInTime (TM2.step encCode) ⟨some L2.one, v, mkE x y z⟩
      (some ⟨some L2.two, none, mkE [] (x.reverse ++ y) z⟩) (x.length + 1) := by
  induction x generalizing y v with
  | nil => exact ofStep (step1_nil y z v)
  | cons s x ih =>
    have h := tr' (ofStep (step1_cons s x y z v)) (ih (s :: y) (some s))
    have e : x.reverse ++ s :: y = (s :: x).reverse ++ y := by simp
    rw [e] at h
    exact h
def run2 (y : List Sym) (z : List Bool) (v : Option Sym) :
    EvalsToInTime (TM2.step encCode) ⟨some L2.two, v, mkE [] y z⟩
      (some ⟨none, none, mkE [] [] (encodeList symCode y.reverse ++ z)⟩) (y.length + 1) := by
  induction y generalizing z v with
  | nil => exact ofStep (step2_nil z v)
  | cons s y ih =>
    have h := tr' (ofStep (step2_cons s y z v)) (ih (quote (symCode s) ++ z) (some s))
    have e : encodeList symCode y.reverse ++ (quote (symCode s) ++ z) =
        encodeList symCode (s :: y).reverse ++ z := by
      simp [encodeList_append, encodeList]
    rw [e] at h
    exact h
theorem initE (x : List Sym) : initList tmEnc x = ⟨some L2.one, none, mkE x [] []⟩ := by
  show (⟨_, _, _⟩ : tmEnc.Cfg) = _
  congr 1
  funext k; rcases k with _ | _ | _ <;> rfl
theorem haltE (z : List Bool) : haltList tmEnc z = ⟨none, none, mkE [] [] z⟩ := by
  show (⟨_, _, _⟩ : tmEnc.Cfg) = _
  congr 1
  funext k; rcases k with _ | _ | _ <;> rfl
def encRun (x : List Sym) :
    TM2OutputsInTime tmEnc x (some (encodeList symCode x)) (x.length + 1 + (x.length + 1)) := by
  have h := tr' (run1 x [] [] none) (run2 (x.reverse ++ []) [] none)
  rw [List.append_nil, List.append_nil, List.reverse_reverse, List.length_reverse] at h
  unfold TM2OutputsInTime
  exact castE (initE x).symm (congrArg some (haltE _).symm) h
noncomputable def encComputable {α : Type} (ea : α → List Sym) :
    TM2ComputableInPolyTime ea (Coding.encode : Coded ea → List Bool) (fun a => (⟨a⟩ : Coded ea)) where
  tm := tmEnc
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Bool
  time := 2 * Polynomial.X + 2
  outputsFun a := by
    have h := encRun (ea a)
    have hm : (ea a).length + 1 + ((ea a).length + 1) ≤
        (2 * Polynomial.X + 2 : Polynomial ℕ).eval (ea a).length := by
      simp; omega
    exact castT (List.map_id _).symm (congrArg some (List.map_id _).symm) (mono' h hm)
def GD : K3 → Type
  | none => Bool
  | some false => Sym
  | some true => Sym
def decS (b1 b2 : Option Bool) : Sym :=
  (if b1 = some true then 1 else 0) + (if b2 = some true then 2 else 0)
theorem decS_spec (s : Sym) :
    decS (some (decide (s.val % 2 = 1))) (some (decide (2 ≤ s.val))) = s := by
  revert s; decide
abbrev SD := Option Bool × Option Bool × Option Sym
def decCode : L2 → TM2.Stmt GD L2 SD
  | false => .pop K3.a (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.pop K3.a (fun v o => (o, v.2)) (.pop K3.a (fun v _ => v)
          (.pop K3.a (fun v o => (v.1, o, v.2.2)) (.pop K3.a (fun v _ => v)
            (.push K3.b (fun v => decS v.1 v.2.1)
              (.load (fun _ => (none, none, none)) (.goto fun _ => L2.one)))))))
        (.goto fun _ => L2.two))
  | true => .pop K3.b (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome) (.push K3.c (fun v => v.2.2.getD 0) (.goto fun _ => L2.two))
        .halt)
def tmDec : FinTM2 where
  K := K3
  k₀ := K3.a
  k₁ := K3.c
  Γ := GD
  Λ := L2
  main := L2.one
  σ := SD
  initialState := (none, none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := decCode
def mkD (x : List Bool) (y z : List Sym) : ∀ k, List (GD k)
  | none => x
  | some false => y
  | some true => z
theorem d1_cons (s : Sym) (x y z : List Sym) :
    TM2.step decCode ⟨some L2.one, (none, none, none), mkD (encodeList symCode (s :: x)) y z⟩ =
      some ⟨some L2.one, (none, none, none), mkD (encodeList symCode x) (s :: y) z⟩ := by
  have hS : (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (mkD (encodeList symCode (s :: x)) y z) K3.a
        (decide (s.val % 2 = 1) :: true :: decide (2 ≤ s.val) :: false :: encodeList symCode x))
        K3.a (true :: decide (2 ≤ s.val) :: false :: encodeList symCode x))
        K3.a (decide (2 ≤ s.val) :: false :: encodeList symCode x))
        K3.a (false :: encodeList symCode x)) K3.a (encodeList symCode x)) K3.b
        (decS (some (decide (s.val % 2 = 1))) (some (decide (2 ≤ s.val))) :: y) :
      ∀ k, List (GD k)) = mkD (encodeList symCode x) (s :: y) z := by
    funext k
    rcases k with _ | _ | _
    · rfl
    · exact congrArg (· :: y) (decS_spec s)
    · rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem d1_nil (y z : List Sym) :
    TM2.step decCode ⟨some L2.one, (none, none, none), mkD [] y z⟩ =
      some ⟨some L2.two, (none, none, none), mkD [] y z⟩ := by
  have hS : (Function.update (mkD [] y z) K3.a [] : ∀ k, List (GD k)) = mkD [] y z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem d2_cons (s : Sym) (y z : List Sym) (o : Option Sym) :
    TM2.step decCode ⟨some L2.two, (none, none, o), mkD [] (s :: y) z⟩ =
      some ⟨some L2.two, (none, none, some s), mkD [] y (s :: z)⟩ := by
  have hS : (Function.update (Function.update (mkD [] (s :: y) z) K3.b y) K3.c (s :: z) :
      ∀ k, List (GD k)) = mkD [] y (s :: z) := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
theorem d2_nil (z : List Sym) (o : Option Sym) :
    TM2.step decCode ⟨some L2.two, (none, none, o), mkD [] [] z⟩ =
      some ⟨none, (none, none, none), mkD [] [] z⟩ := by
  have hS : (Function.update (mkD [] [] z) K3.b [] : ∀ k, List (GD k)) = mkD [] [] z := by
    funext k; rcases k with _ | _ | _ <;> rfl
  exact Eq.trans rfl (congrArg (fun S => some (TM2.Cfg.mk _ _ S)) hS)
def drun1 (x y z : List Sym) :
    EvalsToInTime (TM2.step decCode) ⟨some L2.one, (none, none, none), mkD (encodeList symCode x) y z⟩
      (some ⟨some L2.two, (none, none, none), mkD [] (x.reverse ++ y) z⟩) (x.length + 1) := by
  induction x generalizing y with
  | nil => exact ofStep (d1_nil y z)
  | cons s x ih =>
    have h := tr' (ofStep (d1_cons s x y z)) (ih (s :: y))
    have e : x.reverse ++ s :: y = (s :: x).reverse ++ y := by simp
    rw [e] at h
    exact h
def drun2 (y z : List Sym) (o : Option Sym) :
    EvalsToInTime (TM2.step decCode) ⟨some L2.two, (none, none, o), mkD [] y z⟩
      (some ⟨none, (none, none, none), mkD [] [] (y.reverse ++ z)⟩) (y.length + 1) := by
  induction y generalizing z o with
  | nil => exact ofStep (d2_nil z o)
  | cons s y ih =>
    have h := tr' (ofStep (d2_cons s y z o)) (ih (s :: z) (some s))
    have e : y.reverse ++ s :: z = (s :: y).reverse ++ z := by simp
    rw [e] at h
    exact h
theorem initD (x : List Bool) : initList tmDec x = ⟨some L2.one, (none, none, none), mkD x [] []⟩ := by
  show (⟨_, _, _⟩ : tmDec.Cfg) = _
  congr 1
  funext k; rcases k with _ | _ | _ <;> rfl
theorem haltD (z : List Sym) : haltList tmDec z = ⟨none, (none, none, none), mkD [] [] z⟩ := by
  show (⟨_, _, _⟩ : tmDec.Cfg) = _
  congr 1
  funext k; rcases k with _ | _ | _ <;> rfl
def decRun (x : List Sym) :
    TM2OutputsInTime tmDec (encodeList symCode x) (some x) (x.length + 1 + (x.length + 1)) := by
  have h := tr' (drun1 x [] []) (drun2 (x.reverse ++ []) [] none)
  rw [List.append_nil, List.append_nil, List.reverse_reverse, List.length_reverse] at h
  unfold TM2OutputsInTime
  exact castE (initD _).symm (congrArg some (haltD _).symm) h
theorem encodeList_symCode_length (w : List Sym) :
    (encodeList symCode w).length = 5 * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have : (quote (symCode x)).length = 5 := by revert x; decide
    simp only [encodeList, List.length_append, ih, List.length_cons, this]
    omega
noncomputable def decComputable {β : Type} (eb : β → List Sym) :
    TM2ComputableInPolyTime (Coding.encode : Coded eb → List Bool) eb Coded.val where
  tm := tmDec
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Sym
  time := 2 * Polynomial.X + 2
  outputsFun y := by
    have h := decRun (eb y.val)
    have hl : (Coding.encode y).length = 5 * (eb y.val).length :=
      encodeList_symCode_length (eb y.val)
    have hm : (eb y.val).length + 1 + ((eb y.val).length + 1) ≤
        (2 * Polynomial.X + 2 : Polynomial ℕ).eval (Coding.encode y).length := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    exact castT (List.map_id _).symm (congrArg some (List.map_id _).symm) (mono' h hm)
end BREnc

section

namespace BRFpt

open OAI.MetricKMedian.Binary Turing

def fptBound (C k L : ℕ) : ℕ := C * 2 ^ (C * k) * (L + 1) ^ C

theorem fptBound_factor_mono {C D : ℕ} (h : C ≤ D) (k L : ℕ) :
    2 ^ (C * k) * (L + 1) ^ C ≤ 2 ^ (D * k) * (L + 1) ^ D :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right k h))
    (Nat.pow_le_pow_right (by omega) h)

theorem poly_bound (p : Polynomial ℕ) : ∃ c : ℕ, ∀ x : ℕ, p.eval x ≤ c * (x + 1) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨c, hc⟩ := hp
      obtain ⟨d, hd⟩ := hq
      refine ⟨c + d, fun x => ?_⟩
      rw [Polynomial.eval_add]
      have h1 : c * (x + 1) ^ c ≤ c * (x + 1) ^ (c + d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : d * (x + 1) ^ d ≤ d * (x + 1) ^ (c + d) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      calc p.eval x + q.eval x ≤ c * (x + 1) ^ (c + d) + d * (x + 1) ^ (c + d) :=
            Nat.add_le_add ((hc x).trans h1) ((hd x).trans h2)
        _ = (c + d) * (x + 1) ^ (c + d) := by ring
  | monomial n a =>
      refine ⟨a + n, fun x => ?_⟩
      rw [Polynomial.eval_monomial]
      have h1 : x ^ n ≤ (x + 1) ^ (a + n) :=
        (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.mul_le_mul (by omega) h1

def FptBounded {α : Type} (κ L : α → ℕ) (g : α → ℕ) : Prop :=
  ∃ C : ℕ, ∀ a, g a ≤ fptBound C (κ a) (L a)

namespace FptBounded
variable {α : Type} {κ L : α → ℕ} {g h : α → ℕ}

theorem mono (hg : FptBounded κ L g) (hh : ∀ a, h a ≤ g a) : FptBounded κ L h := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun a => (hh a).trans (hC a)⟩

theorem const (c : ℕ) : FptBounded κ L (fun _ => c) := by
  refine ⟨c, fun a => ?_⟩
  unfold fptBound
  have h1 : 1 ≤ 2 ^ (c * κ a) := Nat.one_le_two_pow
  have h2 : 1 ≤ (L a + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  calc c = c * 1 * 1 := by ring
    _ ≤ c * 2 ^ (c * κ a) * (L a + 1) ^ c := Nat.mul_le_mul (Nat.mul_le_mul_left c h1) h2

theorem add (hg : FptBounded κ L g) (hh : FptBounded κ L h) :
    FptBounded κ L (fun a => g a + h a) := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨D, hD⟩ := hh
  refine ⟨C + D, fun a => ?_⟩
  have h1 := fptBound_factor_mono (Nat.le_add_right C D) (κ a) (L a)
  have h2 := fptBound_factor_mono (Nat.le_add_left D C) (κ a) (L a)
  have hC' := hC a
  have hD' := hD a
  unfold fptBound at hC' hD' ⊢
  calc g a + h a ≤ C * (2 ^ (C * κ a) * (L a + 1) ^ C) + D * (2 ^ (D * κ a) * (L a + 1) ^ D) := by
        rw [← mul_assoc, ← mul_assoc]; exact Nat.add_le_add hC' hD'
    _ ≤ C * (2 ^ ((C + D) * κ a) * (L a + 1) ^ (C + D)) +
          D * (2 ^ ((C + D) * κ a) * (L a + 1) ^ (C + D)) :=
        Nat.add_le_add (Nat.mul_le_mul_left C h1) (Nat.mul_le_mul_left D h2)
    _ = (C + D) * 2 ^ ((C + D) * κ a) * (L a + 1) ^ (C + D) := by ring

theorem mul (hg : FptBounded κ L g) (hh : FptBounded κ L h) :
    FptBounded κ L (fun a => g a * h a) := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨D, hD⟩ := hh
  refine ⟨C * D + C + D, fun a => ?_⟩
  refine (Nat.mul_le_mul (hC a) (hD a)).trans ?_
  unfold fptBound
  calc C * 2 ^ (C * κ a) * (L a + 1) ^ C * (D * 2 ^ (D * κ a) * (L a + 1) ^ D)
      = (C * D) * (2 ^ ((C + D) * κ a) * (L a + 1) ^ (C + D)) := by
        rw [add_mul, pow_add, pow_add]; ring
    _ ≤ (C * D + C + D) *
          (2 ^ ((C * D + C + D) * κ a) * (L a + 1) ^ (C * D + C + D)) :=
        Nat.mul_le_mul (by omega) (fptBound_factor_mono (by omega) (κ a) (L a))
    _ = (C * D + C + D) * 2 ^ ((C * D + C + D) * κ a) * (L a + 1) ^ (C * D + C + D) := by
        ring

theorem pow (hg : FptBounded κ L g) (d : ℕ) : FptBounded κ L (fun a => g a ^ d) := by
  induction d with
  | zero => exact (const 1).mono (fun a => by simp)
  | succ d ih => exact (ih.mul hg).mono (fun a => (pow_succ (g a) d).le)

theorem polyEval (hg : FptBounded κ L g) (p : Polynomial ℕ) :
    FptBounded κ L (fun a => p.eval (g a)) := by
  obtain ⟨c, hc⟩ := poly_bound p
  exact ((const c).mul ((hg.add (const 1)).pow c)).mono (fun a => hc (g a))

theorem len : FptBounded κ L L := by
  refine ⟨1, fun a => ?_⟩
  unfold fptBound
  have h1 : 1 ≤ 2 ^ (1 * κ a) := Nat.one_le_two_pow
  calc L a ≤ 1 * 1 * (L a + 1) := by omega
    _ ≤ 1 * 2 ^ (1 * κ a) * (L a + 1) ^ 1 := by
        rw [pow_one]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1 h1)

theorem twoPow : FptBounded κ L (fun a => 2 ^ κ a) := by
  refine ⟨1, fun a => ?_⟩
  unfold fptBound
  simp only [one_mul, pow_one]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem param : FptBounded κ L κ := twoPow.mono (fun _ => Nat.lt_two_pow_self.le)

end FptBounded

abbrev eU : List Unit → List Bool := encodeList (fun _ : Unit => ([] : List Bool))

theorem eU_length (p : List Unit) : (eU p).length = p.length := by
  induction p with
  | nil => rfl
  | cons u p ih =>
      have h := EncodedList.cons_length (fun _ : Unit => ([] : List Bool)) u p
      have ih' : (encodeList (fun _ : Unit => ([] : List Bool)) p).length = p.length := ih
      show (encodeList (fun _ : Unit => ([] : List Bool)) (u :: p)).length = (u :: p).length
      rw [h, ih', List.length_cons, List.length_nil]
      omega

def padList : ℕ → List Unit → List Unit
  | 0, p => p
  | j + 1, p => padList j (p ++ p)

theorem padList_length : ∀ (j : ℕ) (p : List Unit), (padList j p).length = 2 ^ j * p.length
  | 0, p => by simp [padList]
  | j + 1, p => by rw [padList, padList_length j, List.length_append, pow_succ]; ring

theorem padList_eq (j : ℕ) : padList j [()] = List.replicate (2 ^ j) () := by
  rw [List.eq_replicate_iff]
  exact ⟨by simp [padList_length], fun _ _ => Subsingleton.elim _ _⟩

section Pad
variable {α : Type} (ea : α → List Bool)

abbrev encState : (α × ℕ) × List Unit → List Bool := encodePair (encodePair ea Nat.bits) eU

abbrev encPadded : α × List Unit → List Bool := encodePair ea eU

def padStep (s : (α × ℕ) × List Unit) : (α × List Unit) ⊕ ((α × ℕ) × List Unit) :=
  if s.1.2 = 0 then .inl (s.1.1, s.2) else .inr ((s.1.1, s.1.2 - 1), s.2 ++ s.2)

noncomputable def padProgram :
    PolyProgram (encState ea) (encodeLoop (encState ea) (encPadded ea)) (padStep (α := α)) := by
  let p1 := PolyProgram.fst (encodePair ea Nat.bits) eU
  let p2 := PolyProgram.snd (encodePair ea Nat.bits) eU
  let pa := p1.comp (PolyProgram.fst ea Nat.bits)
  let pj := p1.comp (PolyProgram.snd ea Nat.bits)
  let test := pj.comp PolyProgram.natZero
  let done := (pa.fanout p2).comp (PolyProgram.injectLeft (encState ea) (encPadded ea))
  let dec := (pj.fanout (PolyProgram.constant (encState ea) Nat.bits 1)).comp PolyProgram.natSub
  let dbl := (p2.fanout p2).comp (PolyProgram.listAppend (fun _ : Unit => ([] : List Bool)) ())
  let recur := ((pa.fanout dec).fanout dbl).comp
    (PolyProgram.injectRight (encState ea) (encPadded ea))
  exact (PolyProgram.ite test recur done).congr _ (fun s => by
    by_cases h : s.1.2 = 0 <;> simp [padStep, h])

noncomputable def padInit {κ : α → ℕ} (hκ : PolyProgram ea Nat.bits κ) :
    PolyProgram ea (encState ea) (fun a => ((a, κ a), [()])) :=
  (((PolyProgram.identity ea).fanout hκ).fanout (PolyProgram.constant ea eU [()])).congr _
    (fun _ => rfl)

theorem pad_run (a : α) : ∀ (j : ℕ) (p : List Unit) (S : ℕ),
    2 * (2 * (ea a).length + 1 + (Nat.bits j).length) + 1 + 2 ^ j * p.length ≤ S →
    BoundedRun (encState ea) (padStep (α := α)) S (j + 1) ((a, j), p) (a, padList j p)
  | 0, p, S, h => by
      apply BoundedRun.stop
      · simp only [encodePair_length, eU_length]
        simpa using h
      · simp [padStep, padList]
  | j + 1, p, S, h => by
      have hbits : (Nat.bits j).length ≤ (Nat.bits (j + 1)).length := by
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size (Nat.le_succ j)
      have hpow : 2 ^ j * (p ++ p).length = 2 ^ (j + 1) * p.length := by
        rw [List.length_append, pow_succ]; ring
      have hpos : p.length ≤ 2 ^ (j + 1) * p.length :=
        Nat.le_mul_of_pos_left _ (by positivity)
      apply BoundedRun.step (a' := ((a, j), p ++ p))
      · simp only [encodePair_length, eU_length]
        omega
      · simp [padStep]
      · exact pad_run a j (p ++ p) S (by rw [hpow]; omega)

def padSize (κ : α → ℕ) (a : α) : ℕ := 2 * (2 * (ea a).length + 1 + κ a) + 1 + 2 ^ κ a

def paddedLen (κ : α → ℕ) (a : α) : ℕ := 2 * (ea a).length + 1 + 2 ^ κ a

theorem padSize_fpt (κ : α → ℕ) :
    FptBounded κ (fun a => (ea a).length) (padSize ea κ) :=
  ((((FptBounded.const 2).mul
    ((((FptBounded.const 2).mul FptBounded.len).add (FptBounded.const 1)).add
      FptBounded.param)).add (FptBounded.const 1)).add FptBounded.twoPow).mono
    (fun _ => le_of_eq rfl)

theorem paddedLen_fpt (κ : α → ℕ) :
    FptBounded κ (fun a => (ea a).length) (paddedLen ea κ) :=
  ((((FptBounded.const 2).mul FptBounded.len).add (FptBounded.const 1)).add
    FptBounded.twoPow).mono (fun _ => le_of_eq rfl)

end Pad

theorem fpt_trace {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (κ : α → ℕ)
    (F : α × List Unit → β) (hκ : PolyProgram ea Nat.bits κ)
    (hF : PolyProgram (encPadded ea) eb F) :
    ∃ C : ℕ, ∃ M : Machine, ∀ a, ∃ t ≤ fptBound C (κ a) (ea a).length,
      Trace M.step t (M.initialCfg (ea a))
        (M.finalCfg (eb (F (a, List.replicate (2 ^ κ a) ())))) := by
  have hT : FptBounded κ (fun a => (ea a).length) (fun a =>
      (padInit ea hκ).time.eval (ea a).length + 2 * padSize ea κ a + 2 +
        (κ a + 1) * (padProgram ea).passTime (padSize ea κ a) + 2 * paddedLen ea κ a + 2 +
        hF.time.eval (paddedLen ea κ a)) := by
    have hS := padSize_fpt ea κ
    have hP := paddedLen_fpt ea κ
    have hpass : FptBounded κ (fun a => (ea a).length)
        (fun a => (padProgram ea).passTime (padSize ea κ a)) :=
      (((hS.polyEval (padProgram ea).time).add
        ((FptBounded.const 2).mul (hS.polyEval (padProgram ea).sizeBound))).add
        (FptBounded.const 3)).mono (fun _ => le_of_eq rfl)
    exact ((((((FptBounded.len.polyEval (padInit ea hκ).time).add
      ((FptBounded.const 2).mul hS)).add (FptBounded.const 2)).add
      ((FptBounded.param.add (FptBounded.const 1)).mul hpass)).add
      ((FptBounded.const 2).mul hP)).add (FptBounded.const 2)).add (hP.polyEval hF.time)
  obtain ⟨C, hC⟩ := hT
  refine ⟨C, Compose.machine (Compose.machine (padInit ea hκ).machine
    (Loop.machine (padProgram ea).machine)) hF.machine, fun a => ?_⟩

  have hI := (padInit ea hκ).outputs a
  have tI : Trace (padInit ea hκ).machine.step hI.steps
      ((padInit ea hκ).machine.initialCfg (ea a))
      ((padInit ea hκ).machine.finalCfg (encState ea ((a, κ a), [()]))) :=
    Trace.of_iterate hI.evals_in_steps
  have h1 : hI.steps ≤ (padInit ea hκ).time.eval (ea a).length := hI.steps_le_m

  have hbits : (Nat.bits (κ a)).length ≤ κ a := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.2 Nat.lt_two_pow_self
  have hone : 1 ≤ 2 ^ κ a := Nat.one_le_two_pow
  have hrun : BoundedRun (encState ea) (padStep (α := α)) (padSize ea κ a) (κ a + 1)
      ((a, κ a), [()]) (a, padList (κ a) [()]) :=
    pad_run ea a (κ a) [()] _ (by
      simp only [padSize, List.length_singleton, mul_one]; omega)
  rw [padList_eq] at hrun
  obtain ⟨t₂, ht₂, tr₂⟩ := (padProgram ea).run_loop hrun
  have tr₁₂ := Compose.run (padInit ea hκ).machine (Loop.machine (padProgram ea).machine) tI tr₂
  have hlen0 : (encState ea ((a, κ a), [()])).length ≤ padSize ea κ a := by
    simp only [encodePair_length, eU_length, padSize, List.length_singleton]
    omega

  have hF' := hF.outputs (a, List.replicate (2 ^ κ a) ())
  have tF : Trace hF.machine.step hF'.steps
      (hF.machine.initialCfg (encPadded ea (a, List.replicate (2 ^ κ a) ())))
      (hF.machine.finalCfg (eb (F (a, List.replicate (2 ^ κ a) ())))) :=
    Trace.of_iterate hF'.evals_in_steps
  have hlen1 : (encPadded ea (a, List.replicate (2 ^ κ a) ())).length = paddedLen ea κ a := by
    simp only [encodePair_length, eU_length, paddedLen, List.length_replicate]
  have h3 : hF'.steps ≤ hF.time.eval (paddedLen ea κ a) :=
    hF'.steps_le_m.trans (le_of_eq (congrArg (fun x => hF.time.eval x) hlen1))
  have tr := Compose.run (Compose.machine (padInit ea hκ).machine
    (Loop.machine (padProgram ea).machine)) hF.machine tr₁₂ tF
  refine ⟨_, ?_, tr⟩
  have hCa := hC a
  beta_reduce at hCa
  refine le_trans ?_ hCa
  omega

theorem outputsWithin_of_trace (M : Machine) {s u : List Bool} {t T : ℕ}
    (tr : Trace M.step t (M.initialCfg s) (M.finalCfg u)) (ht : t ≤ T) :
    HMBinPacking.OutputsWithin ⟨M.tm, Equiv.refl Bool, Equiv.refl Bool⟩ s u T := by
  have e : TM2OutputsInTime M.tm s (some u) T := ⟨⟨t, tr.iterate_eq⟩, ht⟩
  unfold HMBinPacking.OutputsWithin
  refine ⟨?_⟩
  dsimp only [Machine.tm] at e ⊢
  have hid : ∀ l : List Bool, List.map (⇑(Equiv.refl Bool)) l = l := fun l => by simp
  convert e using 2 <;> exact hid _

theorem fpt_outputsWithin {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (κ : α → ℕ)
    (F : α × List Unit → β) (hκ : PolyProgram ea Nat.bits κ)
    (hF : PolyProgram (encPadded ea) eb F) :
    ∃ C : ℕ, ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ a,
      HMBinPacking.OutputsWithin M (ea a) (eb (F (a, List.replicate (2 ^ κ a) ())))
        (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) := by
  obtain ⟨C, M, h⟩ := fpt_trace ea eb κ F hκ hF
  refine ⟨C, ⟨M.tm, Equiv.refl Bool, Equiv.refl Bool⟩, fun a => ?_⟩
  obtain ⟨t, ht, tr⟩ := h a
  exact outputsWithin_of_trace M tr ht

end BRFpt

end

section

namespace BRFpt

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Turing

theorem fptBound_mono {C D : ℕ} (h : C ≤ D) (k L : ℕ) : fptBound C k L ≤ fptBound D k L := by
  unfold fptBound
  rw [mul_assoc, mul_assoc]
  exact Nat.mul_le_mul h (fptBound_factor_mono h k L)

theorem FptBounded.rebase {α : Type} {κ L L' : α → ℕ} (hL : FptBounded κ L' L) (C : ℕ) :
    FptBounded κ L' (fun a => fptBound C (κ a) (L a)) :=
  (((FptBounded.const C).mul (FptBounded.twoPow.pow C)).mul
    ((hL.add (FptBounded.const 1)).pow C)).mono (fun a => by
      unfold fptBound
      rw [← pow_mul, Nat.mul_comm (κ a) C])

theorem outputsWithin_mono {M : Turing.TM2ComputableAux Bool Bool} {x y : List Bool} {t t' : ℕ}
    (h : HMBinPacking.OutputsWithin M x y t) (ht : t ≤ t') :
    HMBinPacking.OutputsWithin M x y t' := by
  obtain ⟨e⟩ := h
  exact ⟨⟨e.toEvalsTo, e.steps_le_m.trans ht⟩⟩

theorem fpt_of_poly {α : Type} (ea : α → List Bool) (κ : α → ℕ) (out : α → List Bool)
    (kf : List Bool → ℕ) (hk : Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (f : List Bool × List Unit → List Bool) (hf : Poly f)
    (hfa : ∀ a, f (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : Turing.TM2ComputableAux Bool Bool, ∀ a,
      HMBinPacking.OutputsWithin M (ea a) (out a)
        (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) := by

  have Pk : PolyProgram ea Nat.bits κ :=
    (BooleanLists.packProgram.comp hk.program).recode ea (fun _ => rfl)
      (fun a => congrArg Nat.bits (hkf a))

  have Pf : PolyProgram (encPadded ea) id (fun x : α × List Unit => f (ea x.1, x.2)) :=
    (((BooleanLists.packProgram.product (PolyProgram.identity eU)).comp hf.program).comp
      BooleanLists.unpackProgram).recode (fun x : α × List Unit => (ea x.1, x.2))
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨C, M, h⟩ := fpt_outputsWithin ea id κ _ Pk Pf
  refine ⟨C, M, fun a => ?_⟩
  have ha := h a
  simp only [id_eq, hfa a] at ha
  exact ha

theorem fpt_machine {α : Type} (ea : α → List Bool) (κ : α → ℕ) (out : α → List Bool)
    (kf : List Bool → ℕ) (hk : Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (f : List Bool × List Unit → List Bool) (hf : Poly f)
    (hfa : ∀ a, f (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : Machine, ∀ a, ∃ t ≤ fptBound C (κ a) (ea a).length,
      Nonempty (TM2OutputsInTime M.tm (ea a) (some (out a)) t) := by
  have Pk : PolyProgram ea Nat.bits κ :=
    (BooleanLists.packProgram.comp hk.program).recode ea (fun _ => rfl)
      (fun a => congrArg Nat.bits (hkf a))
  have Pf : PolyProgram (encPadded ea) id (fun x : α × List Unit => f (ea x.1, x.2)) :=
    (((BooleanLists.packProgram.product (PolyProgram.identity eU)).comp hf.program).comp
      BooleanLists.unpackProgram).recode (fun x : α × List Unit => (ea x.1, x.2))
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨C, M, h⟩ := fpt_trace ea id κ _ Pk Pf
  refine ⟨C, M, fun a => ?_⟩
  obtain ⟨t, ht, tr⟩ := h a
  refine ⟨t, ht, ⟨⟨⟨t, ?_⟩, le_rfl⟩⟩⟩
  have := tr.iterate_eq
  simp only [id_eq, hfa a] at this
  exact this

end BRFpt

end

namespace MSCAlg
open Turing OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
  ChvatalOneHard398.SAT.Bridge MultiSpinCounting.Positive

theorem br_fpt_machine_sym {α : Type} (ea : α → List Sym) (κ : α → ℕ) (out : α → List Sym)
    (kf : List Sym → ℕ) (hk : Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (g : List Sym × List Unit → List Sym) (hg : Poly g)
    (hga : ∀ a, g (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : Machine, ∀ a,
      ∃ t ≤ BRFpt.fptBound C (κ a) (encodeList symCode (ea a)).length,
      Nonempty (TM2OutputsInTime M.tm (encodeList symCode (ea a))
        (some (encodeList symCode (out a))) t) := by
  have Pk : PolyProgram (fun a => encodeList symCode (ea a)) Nat.bits κ :=
    hk.program.recode ea (fun _ => rfl) (fun a => congrArg Nat.bits (hkf a))
  have Pf : PolyProgram (BRFpt.encPadded (fun a => encodeList symCode (ea a)))
      (encodeList symCode) (fun x : α × List Unit => g (ea x.1, x.2)) :=
    hg.program.recode (fun x : α × List Unit => (ea x.1, x.2)) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨C, M, h⟩ := BRFpt.fpt_trace _ _ κ _ Pk Pf
  refine ⟨C, M, fun a => ?_⟩
  obtain ⟨t, ht, tr⟩ := h a
  refine ⟨t, ht, ⟨⟨⟨t, ?_⟩, le_rfl⟩⟩⟩
  have := tr.iterate_eq
  simp only [hga a] at this
  exact this

theorem sym_fpt_of_poly {α : Type} (ea : α → List Sym) (κ : α → ℕ) (out : α → List Sym)
    (kf : List Sym → ℕ) (hk : Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (g : List Sym × List Unit → List Sym) (hg : Poly g)
    (hga : ∀ a, g (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : BitMachine, ∀ a,
      Runs M (ea a) (out a) (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) := by
  classical
  obtain ⟨C, M, hM⟩ := br_fpt_machine_sym ea κ out kf hk hkf g hg hga
  let tm12 : Turing.FinTM2 := Turing.BRCompCore.compTM (tm₁ := BREnc.tmEnc) (tm₂ := M.tm)
    (βΓ := Bool) (Equiv.refl Bool) (Equiv.refl Bool)
  let tm123 : Turing.FinTM2 := Turing.BRCompCore.compTM (tm₁ := tm12) (tm₂ := BREnc.tmDec)
    (βΓ := Bool) (Equiv.refl Bool) (Equiv.refl Bool)
  have hfin : ∀ k : tm123.K, Finite (tm123.Γ k) := by
    intro k
    rcases k with ((a | b | u) | b | u)
    · rcases a with _ | _ | _
      · exact (inferInstance : Finite Sym)
      · exact (inferInstance : Finite Sym)
      · exact (inferInstance : Finite Bool)
    · exact (inferInstance : Finite Bool)
    · exact (inferInstance : Finite Bool)
    · rcases b with _ | _ | _
      · exact (inferInstance : Finite Bool)
      · exact (inferInstance : Finite Sym)
      · exact (inferInstance : Finite Sym)
    · exact (inferInstance : Finite Bool)
  let BM : BitMachine := ⟨⟨tm123, Equiv.refl Sym, Equiv.refl Sym⟩, hfin⟩

  set G := M.growth
  have hL5 : BRFpt.FptBounded κ (fun a => (ea a).length) (fun a => 5 * (ea a).length) :=
    (BRFpt.FptBounded.const 5).mul BRFpt.FptBounded.len
  have hT : BRFpt.FptBounded κ (fun a => (ea a).length) (fun a =>
      (4 * G + 1) * BRFpt.fptBound C (κ a) (5 * (ea a).length) + 32 * (ea a).length + 8) :=
    (((BRFpt.FptBounded.const (4 * G + 1)).mul (BRFpt.FptBounded.rebase hL5 C)).add
      ((BRFpt.FptBounded.const 32).mul BRFpt.FptBounded.len)).add (BRFpt.FptBounded.const 8)
  obtain ⟨C', hC'⟩ := hT
  refine ⟨C', BM, fun a => ?_⟩
  obtain ⟨tb, htb, ⟨h2⟩⟩ := hM a
  have h1 := BREnc.encRun (ea a)
  have hlen1 := BREnc.encodeList_symCode_length (ea a)
  have hlen2 := BREnc.encodeList_symCode_length (out a)
  have hout := Machine.output_length M h2
  have h2' : TM2OutputsInTime M.tm
      ((encodeList symCode (ea a)).map (fun x => (Equiv.refl Bool).invFun ((Equiv.refl Bool) x)))
      (some (encodeList symCode (out a))) tb :=
    BREnc.castT (List.map_id _).symm rfl h2
  have h12 := Turing.BRCompCore.tm2OutputsInTime_comp (tm₁ := BREnc.tmEnc) (tm₂ := M.tm)
    (Equiv.refl Bool) (Equiv.refl Bool) h1 h2'
  have h3 := BREnc.decRun (out a)
  have h3' : TM2OutputsInTime BREnc.tmDec
      ((encodeList symCode (out a)).map (fun x => (Equiv.refl Bool).invFun ((Equiv.refl Bool) x)))
      (some (out a)) ((out a).length + 1 + ((out a).length + 1)) :=
    BREnc.castT (List.map_id _).symm rfl h3
  have h123 := Turing.BRCompCore.tm2OutputsInTime_comp (tm₁ := tm12) (tm₂ := BREnc.tmDec)
    (Equiv.refl Bool) (Equiv.refl Bool) h12 h3'
  have hCa : (4 * G + 1) * BRFpt.fptBound C (κ a) (5 * (ea a).length) + 32 * (ea a).length + 8
      ≤ C' * 2 ^ (C' * κ a) * ((ea a).length + 1) ^ C' := hC' a
  rw [hlen1] at htb
  rw [hlen1, hlen2] at hout
  refine ⟨BREnc.mono' (BREnc.castT (List.map_id _).symm (congrArg some (List.map_id _).symm) h123) ?_⟩
  erw [hlen1, hlen2]
  generalize BRFpt.fptBound C (κ a) (5 * (ea a).length) = F at htb hCa
  have hG : tb * G ≤ F * G := Nat.mul_le_mul_right _ htb
  have e : (4 * G + 1) * F = 4 * (F * G) + F := by ring
  rw [e] at hCa
  generalize tb * G = X at hG hout
  generalize F * G = Y at hG hCa
  omega

end MSCAlg

open Turing OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic MultiSpinCounting.Positive ChvatalOneHard398.SAT.Bridge in
theorem solution {α : Type} (ea : α → List Sym) (κ : α → ℕ) (out : α → List Sym)
    (kf : List Sym → ℕ) (hk : Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (g : List Sym × List Unit → List Sym) (hg : Poly g)
    (hga : ∀ a, g (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ M : BitMachine, ∀ a,
      Runs M (ea a) (out a) (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) :=
  MSCAlg.sym_fpt_of_poly ea κ out kf hk hkf g hg hga
