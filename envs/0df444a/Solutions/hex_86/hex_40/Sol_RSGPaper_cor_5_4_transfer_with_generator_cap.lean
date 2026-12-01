-- Prove2me | solution 1 for RSGPaper.cor_5_4_transfer_with_generator_cap
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-30T21:13:40.371462+00:00
-- url     : https://prove2.me/submissions/1cc44d2b-0900-4a0c-b53d-8ae0af7a44b8

import Definitions.hex_59.hex_25.Def_rsg_quartic_generator_cap
import Theorems.hex_6f.hex_26.Thm_RSGPaper_QuarticNumericFinish_joint_with_generator_cap
import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib
import Definitions.hex_96.hex_67.Def_QuantumMaxCutEnergyEstimationModel
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent

section

set_option autoImplicit false

namespace RSGPaper.ChartTime

open RSGRecognition

theorem monotone {β : Type} {out : β → Word} {M : Turing.TM2ComputableAux Bool Bool}
    {f : Word → β} {w : Word} {T U : ℝ} (h : RunsWithin out M f w T) (le : T ≤ U) :
    RunsWithin out M f w U := by
  obtain ⟨m, bound, finish⟩ := h
  exact ⟨m, bound.trans le, finish⟩

end RSGPaper.ChartTime

end

section

-- Machine simulation adapted from Prove2me submission 70c7eb16-aa64-45fc-9619-d6fd621972a7.
-- https://prove2.me/theorems/5b3ff7b0-a6cd-4c33-b40a-6fd6334ba249

set_option autoImplicit true

open Turing

/-!
# Core of a general composition lemma for `Turing.TM2ComputableInPolyTime`

Given two machines `tm₁`, `tm₂` we build the stack/key/state packaging in which `tm₁` and `tm₂` can
run inside one machine:

* `Key := tm₁.K ⊕ (tm₂.K ⊕ Unit)` — the two machines' stacks plus one temporary stack (used to
  reverse the copied word, because stacks are LIFO);
* `Gam` — the corresponding (dependent) stack alphabets;
* `Lab := tm₁.Λ ⊕ (Unit ⊕ tm₂.Λ)` — the two label sets plus a copy-phase label;
* `Sta := tm₁.σ × (tm₂.σ × Option (tm₂.Γ tm₂.k₀))` — both internal states plus a one-symbol buffer.

`tr₁`/`tr₂` push each machine's statements through this packaging, and `stepAux_tr₁`/`stepAux_tr₂`
are the exact one-step commutation lemmas: one composite step simulates one step of the machine.
-/

namespace Turing

/-- Once a deterministic step function has halted, iterating it stays at `none`. -/
theorem iterate_none {α : Type*} (f : α → Option α) : ∀ m : ℕ,
    (flip bind f)^[m] (none : Option α) = none
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_none f m

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)

/-- Stack index type of the composite. -/
abbrev Key : Type := tm₁.K ⊕ (tm₂.K ⊕ Unit)

/-- Stack alphabets of the composite. -/
abbrev Gam : Key tm₁ tm₂ → Type
  | .inl a => tm₁.Γ a
  | .inr (.inl b) => tm₂.Γ b
  | .inr (.inr _) => tm₂.Γ tm₂.k₀

/-- Label type of the composite: machine 1's labels, machine 2's labels, and one copy-phase label
(stored as `Unit`). -/
abbrev Lab : Type := tm₁.Λ ⊕ (Fin 2 ⊕ tm₂.Λ)

/-- Internal state of the composite: both machines' states plus a one-symbol buffer. -/
abbrev Sta : Type := tm₁.σ × (tm₂.σ × Option (tm₂.Γ tm₂.k₀))

/-- The stack contents of the composite as a dependent function. -/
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

/-- Label translation for machine 1: its own labels, and its halting label is turned into a jump to
the copy phase. -/
def lab₁ : Option tm₁.Λ → Option (Lab tm₁ tm₂)
  | none => some (Sum.inr (Sum.inl 0))
  | some l => some (Sum.inl l)

/-- Label translation for machine 2: its halting label stays a halting label. -/
def lab₂ : Option tm₂.Λ → Option (Lab tm₁ tm₂)
  | none => none
  | some l => some (Sum.inr (Sum.inr l))

/-- Reindex machine 1's statements into the composite. -/
def tr₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .push k g q => .push (Sum.inl k) (fun s => g s.1) (tr₁ q)
  | .peek k g q => .peek (Sum.inl k) (fun s o => (g s.1 o, s.2)) (tr₁ q)
  | .pop k g q => .pop (Sum.inl k) (fun s o => (g s.1 o, s.2)) (tr₁ q)
  | .load g q => .load (fun s => (g s.1, s.2)) (tr₁ q)
  | .branch g q r => .branch (fun s => g s.1) (tr₁ q) (tr₁ r)
  | .goto g => .goto (fun s => Sum.inl (g s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl 0))

/-- Reindex machine 2's statements into the composite. -/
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
end CompCore

end Turing

namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)

/-- Embed machine 1's configuration into the composite. -/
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

/-- Run lifting for machine 1: any `m`-step run of `tm₁` is an `m`-step run of the composite. -/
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

/-- Embed machine 2's configuration into the composite. -/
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

/-- Run lifting for machine 2. -/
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

end CompCore

end Turing

namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)
variable {βΓ : Type} [Inhabited βΓ]

/-- Copy pass 1: move `tm₁`'s output stack onto the temporary stack, through the two alphabets'
equivalences (this pass reverses the word, since stacks are LIFO). -/
def copyStmt₁ (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  .pop (Sum.inl tm₁.k₁) (fun v o => (v.1, (v.2.1, o.map (fun x => ia₂.invFun (oa₁ x)))))
    (.branch (fun v => v.2.2.isSome)
      (.push (Sum.inr (Sum.inr ()))
        (fun v => (v.2.2).getD (ia₂.invFun default))
        (.goto (fun _ => Sum.inr (Sum.inl 0))))
      (.goto (fun _ => Sum.inr (Sum.inl 1))))

/-- Copy pass 2: move the temporary stack onto `tm₂`'s input stack, restoring the order. -/
def copyStmt₂ (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂) :=
  .pop (Sum.inr (Sum.inr ())) (fun v o => (v.1, (v.2.1, o)))
    (.branch (fun v => v.2.2.isSome)
      (.push (Sum.inr (Sum.inl tm₂.k₀))
        (fun v => (v.2.2).getD (ia₂.invFun default))
        (.goto (fun _ => Sum.inr (Sum.inl 1))))
      (.goto (fun _ => Sum.inr (Sum.inr tm₂.main))))

/-- The composite program: `tm₁`'s code, the two copy passes, `tm₂`'s code. -/
def compProg (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)
  | .inl l => tr₁ tm₁ tm₂ (tm₁.m l)
  | .inr (.inl 0) => copyStmt₁ tm₁ tm₂ oa₁ ia₂
  | .inr (.inl 1) => copyStmt₂ tm₁ tm₂ ia₂
  | .inr (.inr l) => tr₂ tm₁ tm₂ (tm₂.m l)

/-- One step of copy pass 1 on a nonempty source stack. -/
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

/-- One step of copy pass 1 on an empty source stack. -/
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

/-- One step of copy pass 2 on a nonempty temporary stack. -/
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

/-- One step of copy pass 2 on an empty temporary stack: the composite enters `tm₂`. -/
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

end CompCore

end Turing

namespace Turing

namespace CompCore

variable (tm₁ : FinTM2) (tm₂ : FinTM2)
variable {βΓ : Type} [Inhabited βΓ]

end CompCore

end Turing

/-! ## Exit stage (ported verbatim from the swarm's ExitStage.lean) -/

open StateTransition

namespace QMCExit

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ : Type*} {σ : Type*}

open Turing.TM2.Stmt

/-! ### Utilities on `EvalsToInTime` -/

/-- Chaining `EvalsToInTime` steps when the intermediate configuration is given explicitly. -/
def EvalsToInTime.trans' {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b c m₂) :
    EvalsToInTime f a c (m₂ + m₁) :=
  EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂

/-- Weakening the step bound. -/
def EvalsToInTime.mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : EvalsToInTime f a b m) (hm : m ≤ m') : EvalsToInTime f a b m' :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hm⟩

/-- `flip bind` of the step function of a TM2 machine is the step function itself. -/
theorem flip_bind_step (M : Λ → Turing.TM2.Stmt Γ Λ σ) (c : Turing.TM2.Cfg Γ Λ σ) :
    (flip bind (Turing.TM2.step M)) c = Turing.TM2.step M c := by
  rcases c with ⟨l, v, S⟩
  cases l <;> rfl

/-! ### The drain loop -/

variable {M : Λ → Turing.TM2.Stmt Γ Λ σ} {k : K} {A C N : Λ} {flag : σ → Bool}
  {mark : σ → Bool → σ}

/-! ### Rewriting the endpoints of an `EvalsToInTime` -/

/-- Transport an `EvalsToInTime` statement along equalities of its endpoints. -/
def EvalsToInTime.congr_cfg {α : Type*} {f : α → Option α} {a a' : α} {b b' : Option α} {m : ℕ}
    (ha : a = a') (hb : b = b') (h : EvalsToInTime f a b m) : EvalsToInTime f a' b' m := by
  subst ha; subst hb; exact h

/-! ### Bridge to `TM2OutputsInTime` -/

/-- A configuration-level run that ends in the (exact) halting configuration gives
`TM2OutputsInTime`. -/
def tm2OutputsInTime_of_cfg {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {out : List (tm.Γ tm.k₁)} {n : ℕ} {c : tm.Cfg}
    (h : EvalsToInTime (Turing.TM2.step tm.m) (Turing.initList tm l) (some c) n)
    (hc : c = Turing.haltList tm out) : Turing.TM2OutputsInTime tm l (some out) n := by
  subst c
  unfold Turing.TM2OutputsInTime
  exact h

/-- The stack family of the *initial* configuration, written exactly as `initList` writes it. -/
def initStacks (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) : ∀ k, List (tm.Γ k) :=
  fun k => @dite (List (tm.Γ k)) (k = tm.k₀) (tm.kDecidableEq k tm.k₀)
    (fun h => by rw [h]; exact l) fun _ => []

/-- The stack family of the halting configuration, written with an explicit `if` and cast. -/
def haltStacks (tm : Turing.FinTM2) (out : List (tm.Γ tm.k₁)) : ∀ k, List (tm.Γ k) :=
  fun k => @dite (List (tm.Γ k)) (k = tm.k₁) (tm.kDecidableEq k tm.k₁)
    (fun h => by rw [h]; exact out) fun _ => []

/-! ### The final halt step -/

/-! ### End-to-end exit stage for a bundled machine -/

@[simp] theorem haltStacks_k1 (tm : Turing.FinTM2) (out : List (tm.Γ tm.k₁)) :
    haltStacks tm out tm.k₁ = out := by
  simp [haltStacks]

end QMCExit

namespace Turing

namespace CompCore

variable {tm₁ : FinTM2} {tm₂ : FinTM2}
variable {βΓ : Type} [Inhabited βΓ]
/-- **Copy pass 1, whole word** (`EvalsToInTime` form): moves `L` from `tm₁`'s output stack onto the
temporary stack through the two alphabets' equivalences (reversing it) in `|L| + 1` steps. -/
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
      have this := QMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      refine ⟨⟨1, ?_⟩, by simp⟩
      rw [Function.iterate_one, this]
      exact hstep
  | x :: xs, v, S₁, S₂, T, hL => by
      have hstep := step_copy₁_some tm₁ tm₂ oa₁ ia₂ v S₁ S₂ T x xs hL
      have this := QMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      have e1 : EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
          ⟨some (Sum.inr (Sum.inl 0)), v, pack tm₁ tm₂ S₁ S₂ T⟩
          (some ⟨some (Sum.inr (Sum.inl 0)), (v.1, (v.2.1, some (ia₂.invFun (oa₁ x)))),
            pack tm₁ tm₂ (Function.update S₁ tm₁.k₁ xs) S₂ (ia₂.invFun (oa₁ x) :: T)⟩) 1 := by
        refine ⟨⟨1, ?_⟩, by simp⟩
        rw [Function.iterate_one, this]
        exact hstep
      refine (QMCExit.EvalsToInTime.trans' e1 (copy₁_trace oa₁ ia₂ xs (v.1, (v.2.1, some (ia₂.invFun (oa₁ x))))
        (Function.update S₁ tm₁.k₁ xs) S₂ (ia₂.invFun (oa₁ x) :: T) (by simp)))
        |> QMCExit.EvalsToInTime.congr_cfg rfl (by
            simp only [List.map_cons, List.reverse_cons, List.map_append, List.append_assoc,
              List.singleton_append, List.append_nil, List.nil_append, Function.update_idem])
        |> fun h => QMCExit.EvalsToInTime.mono h (by simp only [List.length_cons]; omega)

/-- **Copy pass 2, whole word** (`EvalsToInTime` form). -/
noncomputable def copy₂_trace (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ) :
    ∀ (L : List (tm₂.Γ tm₂.k₀)) (v : Sta tm₁ tm₂)
      (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₂ : (k : tm₂.K) → List (tm₂.Γ k)),
      EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
        ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ L⟩
        (some ⟨some (Sum.inr (Sum.inr tm₂.main)), (v.1, (v.2.1, none)),
          pack tm₁ tm₂ S₁ (Function.update S₂ tm₂.k₀ (L.reverse ++ S₂ tm₂.k₀)) []⟩) (L.length + 1)
  | [], v, S₁, S₂ => by
      have hstep := step_copy₂_nil tm₁ tm₂ oa₁ ia₂ v S₁ S₂ [] rfl
      have this := QMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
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
      have this := QMCExit.flip_bind_step (compProg tm₁ tm₂ oa₁ ia₂)
        (⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ (x :: xs)⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      have e1 : EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
          ⟨some (Sum.inr (Sum.inl 1)), v, pack tm₁ tm₂ S₁ S₂ (x :: xs)⟩
          (some ⟨some (Sum.inr (Sum.inl 1)), (v.1, (v.2.1, some x)),
            pack tm₁ tm₂ S₁ (Function.update S₂ tm₂.k₀ (x :: S₂ tm₂.k₀)) xs⟩) 1 := by
        refine ⟨⟨1, ?_⟩, by simp⟩
        rw [Function.iterate_one, this]
        exact hstep
      refine (QMCExit.EvalsToInTime.trans' e1 (copy₂_trace oa₁ ia₂ xs (v.1, (v.2.1, some x)) S₁
        (Function.update S₂ tm₂.k₀ (x :: S₂ tm₂.k₀))))
        |> QMCExit.EvalsToInTime.congr_cfg rfl (by
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
              Function.update_idem, Function.update_self])
        |> fun h => QMCExit.EvalsToInTime.mono h (by simp only [List.length_cons]; omega)

end CompCore

end Turing

/-! ### Growth and size bounds (from the swarm's `Growth.lean`) -/

attribute [instance] Turing.FinTM2.kDecidableEq Turing.FinTM2.kFin Turing.FinTM2.ΛFin
  Turing.FinTM2.σFin Turing.FinTM2.Γk₀Fin

namespace Turing

namespace TM2

variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}

/-- The number of `push` statements executed inside a single statement chain.

A single `TM2.step` runs a whole chain (`push`/`peek`/`pop`/`load`/`branch` continue within the
same step), ending at `goto` or `halt`; `pushes` therefore bounds the number of symbols that a step
can add to the stacks. -/
def pushes : Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushes q
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ => 0
  | .halt => 0

variable [Fintype K] [DecidableEq K]

/-- Total number of symbols stored on all stacks. -/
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
/-- Number of symbols a machine can add to all of its stacks in one step, summed over its program. -/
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

end StateTransition

namespace Turing

/-- **Output length bound for an arbitrary `FinTM2`.** If `tm` outputs `t` on input `s` within `n`
steps, then `t` has at most `s.length + n * growth` symbols. -/
theorem TM2OutputsInTime.output_length_le {tm : FinTM2} {s : List (tm.Γ tm.k₀)}
    {t : List (tm.Γ tm.k₁)} {n : ℕ}
    (h : TM2OutputsInTime tm s (some t) n) : t.length ≤ s.length + n * tm.growth := by
  have hvol := tm.iterate_volume h.steps (initList tm s) (haltList tm t) h.evals_in_steps
  rw [tm.volume_initList, tm.volume_haltList] at hvol
  exact hvol.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

end Turing

namespace Turing

namespace FinTM2

end FinTM2

end Turing

/-! ## Assembling the composite run

Now the pieces: machine 1's run (`phase₁`), the two copy passes, machine 2's run (`phase₂`).
Note that no exit stage is needed: copy pass 1 *empties* `tm₁`'s output stack, copy pass 2 empties
the temporary stack, and `tm₂`'s halting configuration has every stack but its output stack empty.
So the composite already ends in the exact halting configuration of `compTM`.
-/

namespace Turing

namespace CompCore

open Polynomial

/-- `initStacks` is "put `l` on the input stack, nothing elsewhere". -/
theorem initStacks_eq_update (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    QMCExit.initStacks tm l = Function.update (fun k => ([] : List (tm.Γ k))) tm.k₀ l := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [QMCExit.initStacks]
  · simp [QMCExit.initStacks, Function.update, h]

/-- Internal initial state of the composite. -/
def compInit (tm₁ tm₂ : FinTM2) : Sta tm₁ tm₂ :=
  (tm₁.initialState, (tm₂.initialState, none))

variable {tm₁ : FinTM2} {tm₂ : FinTM2}
variable {βΓ : Type} [Inhabited βΓ]

/-- **The composite machine**: run `tm₁`, copy its output onto `tm₂`'s input, run `tm₂`.
(An `abbrev`, so that its stack indices reduce definitionally.) -/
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

/-- The composite's input stack family is `pack` of `tm₁`'s. -/
theorem pack_initStacks (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (l : List (tm₁.Γ tm₁.k₀)) :
    pack tm₁ tm₂ (QMCExit.initStacks tm₁ l) (fun _ => []) []
      = QMCExit.initStacks (compTM oa₁ ia₂) l := by
  funext k
  rcases k with a | (b | u)
  · show QMCExit.initStacks tm₁ l a = QMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inl a)
    unfold QMCExit.initStacks
    by_cases h : a = tm₁.k₀
    · subst h
      rw [dif_pos rfl, dif_pos rfl]
    · rw [dif_neg h, dif_neg (by simpa using h)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inl b))))
        = QMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inr (Sum.inl b))
    unfold QMCExit.initStacks
    rw [dif_neg (show (Sum.inr (Sum.inl b) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₀ from
      by intro e; cases e)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inr u))))
        = QMCExit.initStacks (compTM oa₁ ia₂) l (Sum.inr (Sum.inr u))
    unfold QMCExit.initStacks
    rw [dif_neg (show (Sum.inr (Sum.inr u) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₀ from
      by intro e; cases e)]

/-- The composite's halting stack family is `pack` of `tm₂`'s. -/
theorem pack_haltStacks (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    (u : List (tm₂.Γ tm₂.k₁)) :
    pack tm₁ tm₂ (fun _ => []) (QMCExit.haltStacks tm₂ u) []
      = QMCExit.haltStacks (compTM oa₁ ia₂) u := by
  funext k
  rcases k with a | (b | uu)
  · show ([] : List (Gam tm₁ tm₂ (Sum.inl a)))
        = QMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inl a)
    unfold QMCExit.haltStacks
    rw [dif_neg (show (Sum.inl a : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₁ from
      by intro e; cases e)]
  · show QMCExit.haltStacks tm₂ u b = QMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inr (Sum.inl b))
    unfold QMCExit.haltStacks
    by_cases h : b = tm₂.k₁
    · subst h
      rw [dif_pos rfl, dif_pos rfl]
    · rw [dif_neg h, dif_neg (by simpa using h)]
  · show ([] : List (Gam tm₁ tm₂ (Sum.inr (Sum.inr uu))))
        = QMCExit.haltStacks (compTM oa₁ ia₂) u (Sum.inr (Sum.inr uu))
    unfold QMCExit.haltStacks
    rw [dif_neg (show (Sum.inr (Sum.inr uu) : Key tm₁ tm₂) ≠ (compTM oa₁ ia₂).k₁ from
      by intro e; cases e)]

/-- The stack that copy pass 1 leaves behind is empty. -/
theorem update_haltStacks_self (t : List (tm₁.Γ tm₁.k₁)) :
    Function.update (QMCExit.haltStacks tm₁ t) tm₁.k₁ [] = fun _ => [] := by
  funext k
  by_cases h : k = tm₁.k₁
  · subst h; simp
  · rw [Function.update_of_ne h]
    simp [QMCExit.haltStacks, h]

/-- **Phase 1**: machine 1's run, lifted into the composite. -/
noncomputable def phase₁ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₁.Λ, M (Sum.inl l) = tr₁ tm₁ tm₂ (tm₁.m l))
    {l : List (tm₁.Γ tm₁.k₀)} {t : List (tm₁.Γ tm₁.k₁)} {N : ℕ}
    (h : TM2OutputsInTime tm₁ l (some t) N) :
    EvalsToInTime (TM2.step M)
      ⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
        pack tm₁ tm₂ (QMCExit.initStacks tm₁ l) (fun _ => []) []⟩
      (some ⟨some (Sum.inr (Sum.inl 0)), compInit tm₁ tm₂,
        pack tm₁ tm₂ (QMCExit.haltStacks tm₁ t) (fun _ => []) []⟩) N := by
  have h1 := iterate_cfg₁ (tm₁ := tm₁) (tm₂ := tm₂) (M := M) hM tm₂.initialState
    (none : Option (tm₂.Γ tm₂.k₀)) (fun _ => []) [] h.steps
    (Turing.initList tm₁ l) (Turing.haltList tm₁ t) h.evals_in_steps
  exact ⟨⟨h.steps, h1⟩, h.steps_le_m⟩

/-- **Phase 2**: machine 2's run, lifted into the composite. -/
noncomputable def phase₂ (M : Lab tm₁ tm₂ → TM2.Stmt (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
    (hM : ∀ l : tm₂.Λ, M (Sum.inr (Sum.inr l)) = tr₂ tm₁ tm₂ (tm₂.m l))
    {S₁ : (k : tm₁.K) → List (tm₁.Γ k)}
    {l : List (tm₂.Γ tm₂.k₀)} {u : List (tm₂.Γ tm₂.k₁)} {M' : ℕ}
    (h : TM2OutputsInTime tm₂ l (some u) M') :
    EvalsToInTime (TM2.step M)
      ⟨some (Sum.inr (Sum.inr tm₂.main)), compInit tm₁ tm₂,
        pack tm₁ tm₂ S₁ (QMCExit.initStacks tm₂ l) []⟩
      (some ⟨none, compInit tm₁ tm₂, pack tm₁ tm₂ S₁ (QMCExit.haltStacks tm₂ u) []⟩) M' := by
  have h1 := iterate_cfg₂ (tm₁ := tm₁) (tm₂ := tm₂) (M := M) hM tm₁.initialState
    (none : Option (tm₂.Γ tm₂.k₀)) S₁ [] h.steps
    (Turing.initList tm₂ l) (Turing.haltList tm₂ u) h.evals_in_steps
  exact ⟨⟨h.steps, h1⟩, h.steps_le_m⟩

/-- **The composite run**: machine 1, the two copy passes, machine 2. -/
noncomputable def comp_run (oa₁ : tm₁.Γ tm₁.k₁ ≃ βΓ) (ia₂ : tm₂.Γ tm₂.k₀ ≃ βΓ)
    {l : List (tm₁.Γ tm₁.k₀)} {t : List (tm₁.Γ tm₁.k₁)} {u : List (tm₂.Γ tm₂.k₁)}
    {N M' : ℕ} (h₁ : TM2OutputsInTime tm₁ l (some t) N)
    (h₂ : TM2OutputsInTime tm₂ (t.map (fun x => ia₂.invFun (oa₁ x))) (some u) M') :
    EvalsToInTime (TM2.step (compProg tm₁ tm₂ oa₁ ia₂))
      ⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
        pack tm₁ tm₂ (QMCExit.initStacks tm₁ l) (fun _ => []) []⟩
      (some ⟨none, compInit tm₁ tm₂,
        pack tm₁ tm₂ (fun _ => []) (QMCExit.haltStacks tm₂ u) []⟩)
      (M' + ((t.length + 1) + ((t.length + 1) + N))) := by
  have hP1 := phase₁ (tm₁ := tm₁) (tm₂ := tm₂) (compProg tm₁ tm₂ oa₁ ia₂) (fun _ => rfl) h₁
  have hC1 := copy₁_trace (tm₁ := tm₁) (tm₂ := tm₂) oa₁ ia₂ t (compInit tm₁ tm₂)
    (QMCExit.haltStacks tm₁ t) (fun _ => []) [] (QMCExit.haltStacks_k1 tm₁ t)
  have hC2 := copy₂_trace (tm₁ := tm₁) (tm₂ := tm₂) oa₁ ia₂
    ((t.map (fun x => ia₂.invFun (oa₁ x))).reverse) (compInit tm₁ tm₂)
    (Function.update (QMCExit.haltStacks tm₁ t) tm₁.k₁ []) (fun _ => [])
  have hP2 := phase₂ (tm₁ := tm₁) (tm₂ := tm₂) (compProg tm₁ tm₂ oa₁ ia₂) (fun _ => rfl)
    (S₁ := Function.update (QMCExit.haltStacks tm₁ t) tm₁.k₁ []) h₂
  -- copy pass 1, with its endpoint written for copy pass 2
  have hC1' := hC1
  simp only [compInit, List.append_nil] at hC1'
  -- copy pass 2, with its endpoint written for machine 2
  have hC2' := hC2
  simp only [compInit, ← initStacks_eq_update, List.reverse_reverse, List.append_nil] at hC2'
  have hchain := QMCExit.EvalsToInTime.trans'
    (QMCExit.EvalsToInTime.trans' (QMCExit.EvalsToInTime.trans' hP1 hC1') hC2') hP2
  simpa only [update_haltStacks_self, List.length_reverse, List.length_map] using hchain

/-- The composite run, packaged as `TM2OutputsInTime` for `compTM`. -/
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
        pack tm₁ tm₂ (QMCExit.initStacks tm₁ l) (fun _ => []) []⟩ :
        TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := by
    have h1 : Turing.initList (compTM oa₁ ia₂) l =
        (⟨some (Sum.inl tm₁.main), compInit tm₁ tm₂,
          QMCExit.initStacks (compTM oa₁ ia₂) l⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := rfl
    rw [h1, ← pack_initStacks]
  have hend : (⟨none, compInit tm₁ tm₂,
        pack tm₁ tm₂ (fun _ => []) (QMCExit.haltStacks tm₂ u) []⟩ :
        TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂))
      = Turing.haltList (compTM oa₁ ia₂) u := by
    have h1 : Turing.haltList (compTM oa₁ ia₂) u =
        (⟨none, compInit tm₁ tm₂, QMCExit.haltStacks (compTM oa₁ ia₂) u⟩ :
          TM2.Cfg (Gam tm₁ tm₂) (Lab tm₁ tm₂) (Sta tm₁ tm₂)) := rfl
    rw [h1, ← pack_haltStacks]
  have h := hrun
  rw [← hstart, hend] at h
  exact QMCExit.tm2OutputsInTime_of_cfg h rfl

end CompCore

end Turing

namespace RSGPaper.ExactTM2Compose

open RSGRecognition
open Turing

/-- Run the two finite machines in sequence, passing the Boolean output across their alphabets. -/
noncomputable def machine (first second : TM2ComputableAux Bool Bool) : TM2ComputableAux Bool Bool :=
  ⟨CompCore.compTM first.outputAlphabet second.inputAlphabet, first.inputAlphabet, second.outputAlphabet⟩

theorem run {B : Type} {out : B → Word} {first second : TM2ComputableAux Bool Bool}
    {f : Word → Word} {g : Word → B} {w : Word} {t u : ℝ}
    (hf : RunsWithin id first f w t) (hg : RunsWithin out second g (f w) u) :
    RunsWithin out (machine first second) (g ∘ f) w
      (t + 2 * (((f w).length : ℝ) + 1) + u) := by
  obtain ⟨m, before, ⟨h₁⟩⟩ := hf
  obtain ⟨n, after, ⟨h₂⟩⟩ := hg
  let result := (f w).map first.outputAlphabet.invFun
  have transfer : result.map (fun x => second.inputAlphabet.invFun (first.outputAlphabet x)) =
      (f w).map second.inputAlphabet.invFun := by
    simp only [result, List.map_map, Function.comp_def]
    congr 1
    funext b
    rw [show first.outputAlphabet (first.outputAlphabet.invFun b) = b from first.outputAlphabet.apply_symm_apply b]
  have h₂' : TM2OutputsInTime second.tm
      (result.map (fun x => second.inputAlphabet.invFun (first.outputAlphabet x)))
      (some ((out (g (f w))).map second.outputAlphabet.invFun)) n := by
    rw [transfer]
    exact h₂
  refine ⟨n + ((result.length + 1) + ((result.length + 1) + m)), ?_, ⟨?_⟩⟩
  · simp only [result, List.length_map, Nat.cast_add, Nat.cast_one]
    linarith
  · exact CompCore.tm2OutputsInTime_comp first.outputAlphabet second.inputAlphabet h₁ h₂'

theorem output_length {B : Type} {out : B → Word} {M : TM2ComputableAux Bool Bool}
    {f : Word → B} {w : Word} {t : ℝ}
    (h : RunsWithin out M f w t) : ((out (f w)).length : ℝ) ≤ (w.length : ℝ) + t * M.tm.growth := by
  obtain ⟨steps, bound, ⟨finished⟩⟩ := h
  have size := TM2OutputsInTime.output_length_le finished
  simp only [List.length_map] at size
  have real : ((out (f w)).length : ℝ) ≤ (w.length : ℝ) + (steps : ℝ) * M.tm.growth := by exact_mod_cast size
  exact real.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _)))

end RSGPaper.ExactTM2Compose

end

section

set_option autoImplicit false

namespace RSGRecognition.FormulaEncoding

def literalWord (literal : Literal) : Word :=
  literal.2 :: frame literal.1.bits

theorem formulaWord_cons (clause : Clause) (rest : Formula) :
    formulaWord (clause :: rest) =
      literalWord (clause 0) ++ literalWord (clause 1) ++
        literalWord (clause 2) ++ formulaWord rest := by
  simp [formulaWord, literalWord, List.ofFn_succ, List.append_assoc]

private theorem encodePosNum_bits (n : PosNum) :
    Computability.encodePosNum n = Nat.bits (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
      change false :: Computability.encodePosNum n = Nat.bits ((n : ℕ) + (n : ℕ))
      rw [← two_mul, Nat.bit0_bits n (Nat.ne_of_gt (PosNum.cast_pos n)), ih]
  | bit1 n ih =>
      change true :: Computability.encodePosNum n = Nat.bits ((n : ℕ) + (n : ℕ) + 1)
      rw [← two_mul, Nat.bit1_bits, ih]

private theorem encodeNat_bits (n : ℕ) : Computability.encodeNat n = n.bits := by
  change Computability.encodeNum (n : Num) = Nat.bits n
  generalize h : (n : Num) = numeral
  have hn : (numeral : ℕ) = n := by
    rw [← h]
    exact Num.to_of_nat n
  cases numeral with
  | zero =>
      have zero : n = 0 := by simpa using hn.symm
      subst n
      rfl
  | pos n' =>
      change Computability.encodePosNum n' = Nat.bits n
      rw [← hn]
      exact encodePosNum_bits n'

private theorem firstFalse (n : ℕ) (rest : Word) :
    (List.replicate n true ++ false :: rest).findIdx (!·) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.findIdx_cons, ih]

private def readFrame (word : Word) : Word × Word :=
  let n := word.findIdx (!·)
  let rest := word.drop (n + 1)
  (rest.take n, rest.drop n)

private theorem readFrame_append (bits suffix : Word) :
    readFrame (frame bits ++ suffix) = (bits, suffix) := by
  have shaped : frame bits ++ suffix = List.replicate bits.length true ++ false :: (bits ++ suffix) := by
    simp [frame, List.append_assoc]
  rw [shaped, readFrame, firstFalse]
  have discardPrefix : (List.replicate bits.length true ++ false :: (bits ++ suffix)).drop
      (bits.length + 1) = bits ++ suffix := by
    rw [List.drop_append]
    simp
  simp only [discardPrefix, List.take_left, List.drop_left]

private def readLiteral : Word → Option (Literal × Word)
  | [] => none
  | sign :: word =>
      let (bits, rest) := readFrame word
      some ((Computability.decodeNat bits, sign), rest)

private theorem readLiteral_append (literal : Literal) (suffix : Word) :
    readLiteral (literalWord literal ++ suffix) = some (literal, suffix) := by
  rcases literal with ⟨index, sign⟩
  simp [literalWord, readLiteral, readFrame_append, ← encodeNat_bits]

private def readClause (word : Word) : Option (Clause × Word) := do
  let (a, rest) ← readLiteral word
  let (b, rest) ← readLiteral rest
  let (c, rest) ← readLiteral rest
  return (![a, b, c], rest)

private theorem readClause_append (clause : Clause) (suffix : Word) :
    readClause
        (literalWord (clause 0) ++ literalWord (clause 1) ++
          literalWord (clause 2) ++ suffix) =
      some (clause, suffix) := by
  have hclause : ![clause 0, clause 1, clause 2] = clause := by
    funext i
    fin_cases i <;> rfl
  simp [readClause, List.append_assoc, readLiteral_append, hclause]

private def readFormula : ℕ → Word → Option Formula
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bit :: word => do
      let (clause, suffix) ← readClause (bit :: word)
      (readFormula fuel suffix).map (clause :: ·)

private theorem readFormula_cons (fuel : ℕ) (clause : Clause) (rest : Formula) :
    readFormula (fuel + 1) (formulaWord (clause :: rest)) =
      (readFormula fuel (formulaWord rest)).map (clause :: ·) := by
  rw [formulaWord_cons]
  have hread := readClause_append clause (formulaWord rest)
  cases hword : literalWord (clause 0) ++ literalWord (clause 1) ++
      literalWord (clause 2) ++ formulaWord rest with
  | nil =>
      simp [literalWord] at hword
  | cons bit word =>
      rw [hword] at hread
      simp [readFormula, hread]

private theorem readFormula_formulaWord (formula : Formula) (fuel : ℕ)
    (enough : formula.length ≤ fuel) :
    readFormula fuel (formulaWord formula) = some formula := by
  induction formula generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons clause rest ih =>
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
          rw [readFormula_cons, ih fuel (by simpa using enough)]
          rfl

theorem formulaWord_injective : Function.Injective formulaWord := by
  intro a b equal
  have ha := readFormula_formulaWord a (a.length + b.length) (by omega)
  have hb := readFormula_formulaWord b (a.length + b.length) (by omega)
  rw [equal, hb] at ha
  exact (Option.some.inj ha).symm

end RSGRecognition.FormulaEncoding

end

section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace RSGPaper.VIGSATParser

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

def toClause (t : Triple) : Clause := ![t.1, t.2.1, t.2.2]
def toFormula (cs : Clauses) : Formula := cs.map toClause

@[simp] theorem toClause_fromClause (c : Clause) : toClause (fromClause c) = c := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem toFormula_fromFormula (F : Formula) : toFormula (fromFormula F) = F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change toClause (fromClause c) :: toFormula (fromFormula cs) = c :: cs
    rw [toClause_fromClause, ih]

theorem renderLiteral_eq (l : Literal) :
    renderLiteral l = RSGRecognition.FormulaEncoding.literalWord l := by
  simp [renderLiteral, RSGRecognition.FormulaEncoding.literalWord, RSGRecognition.frame]

theorem renderFormula_eq (cs : Clauses) : renderFormula cs = formulaWord (toFormula cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change renderClause c ++ renderFormula cs = formulaWord (toClause c :: toFormula cs)
    rw [ih, RSGRecognition.FormulaEncoding.formulaWord_cons]
    simp only [renderClause, renderLiteral_eq, List.append_assoc]
    rfl

private theorem readLiteral_append (l : Literal) (tail : RSGRecognition.Word) :
    readLiteral (renderLiteral l ++ tail) = (l, tail) := by
  rcases l with ⟨n, sign⟩
  have numberFrame : (n.bits.map (fun _ => true) ++ false :: n.bits) =
      QuantumMaxCutEnergy.encodeNumber n := by
    simp [QuantumMaxCutEnergy.encodeNumber, QMCNumericRuntime.encodeNat_eq_bits]
  change readLiteral (sign :: ((n.bits.map (fun _ => true) ++ false :: n.bits) ++ tail)) = _
  rw [numberFrame]
  simp [readLiteral, QMCNumericRuntime.readNat_append]

private theorem readClause_append (c : Triple) (tail : RSGRecognition.Word) :
    readClause (renderClause c ++ tail) = (c, tail) := by
  rcases c with ⟨a, b, c⟩
  simp [readClause, renderClause, List.append_assoc, readLiteral_append]

private theorem fold_empty (fuel : RSGRecognition.Word) (cs : Clauses) :
    fuel.foldl step ([], cs) = ([], cs) := by
  induction fuel with
  | nil => rfl
  | cons b fuel ih => simpa only [List.foldl_cons, step, List.isEmpty_nil, if_true] using ih

private theorem fold_render (cs : Clauses) (fuel : RSGRecognition.Word) (acc : Clauses)
    (enough : cs.length ≤ fuel.length) :
    fuel.foldl step (renderFormula cs, acc) = ([], cs.reverse ++ acc) := by
  induction cs generalizing fuel acc with
  | nil => simpa [renderFormula] using fold_empty fuel acc
  | cons c cs ih =>
    cases fuel with
    | nil => simp at enough
    | cons b fuel =>
      have rest : cs.length ≤ fuel.length := by simpa using enough
      have next : renderFormula (c :: cs) = renderClause c ++ renderFormula cs := rfl
      have nonempty : (renderFormula (c :: cs)).isEmpty = false := by
        simp [next, renderClause, renderLiteral]
      change fuel.foldl step (step (renderFormula (c :: cs), acc) b) = _
      rw [show step (renderFormula (c :: cs), acc) b = (renderFormula cs, c :: acc) by
        unfold step
        change (if (renderFormula (c :: cs)).isEmpty then _ else _) = _
        rw [nonempty]
        simp [next, readClause_append]]
      rw [ih fuel (c :: acc) rest]
      simp [List.reverse_cons, List.append_assoc]

private theorem length_render (cs : Clauses) : cs.length ≤ (renderFormula cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change cs.length + 1 ≤ (renderClause c ++ renderFormula cs).length
    rw [List.length_append]
    have nonempty : 1 ≤ (renderClause c).length := by
      simp [renderClause, renderLiteral]
    omega

@[simp] theorem parse_render (cs : Clauses) : parse (renderFormula cs) = cs := by
  simp [parse, fold_render cs _ [] (length_render cs)]

theorem threeSAT_iff_canonical (w : RSGRecognition.Word) :
    threeSAT w ↔ canonical w = true ∧ Satisfiable (toFormula (parse w)) := by
  constructor
  · rintro ⟨F, rfl, satisfiable⟩
    have rendering : renderFormula (fromFormula F) = formulaWord F := by simp [renderFormula_eq]
    rw [← rendering]
    simp [canonical, satisfiable]
  · rintro ⟨encoded, satisfiable⟩
    exact ⟨toFormula (parse w), (beq_iff_eq.mp encoded).symm.trans (renderFormula_eq _), satisfiable⟩

/-! The computation certificate for the parser and validity check. -/

section Runtime

open QMCNumericRuntime

end Runtime
end RSGPaper.VIGSATParser

end

section

set_option autoImplicit false

namespace RSGPaper.SATNormalize

open RSGRecognition
open OAI.MetricKMedian.Binary.Automatic

theorem reject_unsatisfiable : ¬ Satisfiable reject := by
  rintro ⟨f, truth⟩
  obtain ⟨_, no⟩ := truth (unit false) (by simp [reject])
  obtain ⟨_, yes⟩ := truth (unit true) (by simp [reject])
  exact Bool.false_ne_true (no.symm.trans yes)

theorem size_of_formula (φ : Formula) : threeSATSize (formulaWord φ) = formulaSize φ := by
  classical
  unfold threeSATSize
  split
  · rename_i member
    exact congrArg formulaSize (FormulaEncoding.formulaWord_injective member.choose_spec).symm
  · rename_i absent
    exact (absent ⟨φ,rfl⟩).elim

theorem normalize_spec (w : Word) :
    ∃ φ : Formula, normalize w = formulaWord φ ∧ (threeSAT w ↔ Satisfiable φ) ∧
      formulaSize φ ≤ threeSATSize w + formulaSize reject ∧
      (normalize w).length ≤ w.length + (formulaWord reject).length := by
  by_cases valid : VIGSATParser.canonical w = true
  · let φ := VIGSATParser.toFormula (VIGSATParser.parse w)
    have word : w = formulaWord φ :=
      (beq_iff_eq.mp valid).symm.trans (VIGSATParser.renderFormula_eq _)
    refine ⟨φ, (if_pos valid).trans word, ?_, ?_, ?_⟩
    · rw [VIGSATParser.threeSAT_iff_canonical, valid]
      simp [φ]
    · rw [word, size_of_formula]
      exact Nat.le_add_right _ _
    · rw [normalize, if_pos valid]
      exact Nat.le_add_right _ _
  · refine ⟨reject, if_neg valid, ?_, Nat.le_add_left _ _, ?_⟩
    · rw [VIGSATParser.threeSAT_iff_canonical]
      simp [valid, reject_unsatisfiable]
    · rw [normalize, if_neg valid]
      exact Nat.le_add_left _ _

end RSGPaper.SATNormalize

end

section

set_option autoImplicit false

namespace RSGPaper.TimedMachine

open RSGRecognition
open OAI.MetricKMedian.Binary
open Turing

structure Program {A B : Type} (ea : A → Word) (eb : B → Word) (f : A → B) (time : A → ℕ) where
  machine : Machine
  outputs : ∀ a, TM2OutputsInTime machine.tm (ea a) (some (eb (f a))) (time a)

variable {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
  {f : A → B} {g : B → C} {T : A → ℕ} {U : B → ℕ}

def ofPoly (p : PolyProgram ea eb f) : Program ea eb f (fun a => p.time.eval (ea a).length) :=
  ⟨p.machine, p.outputs⟩

def aux (p : Program ea eb f T) : TM2ComputableAux Bool Bool where
  tm := p.machine.tm
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _

theorem runsWithin {B : Type} {f : Word → B} {out : B → Word} {T : Word → ℕ}
    (p : Program id out f T) (w : Word) :
    RunsWithin out (aux p) f w (T w) := by
  refine ⟨T w, le_rfl, ?_⟩
  constructor
  have h := p.outputs w
  dsimp only [aux, Machine.tm, Equiv.refl] at h ⊢
  simpa only [List.map_id, id_eq] using h

end RSGPaper.TimedMachine

end

section

set_option autoImplicit false

namespace RSGPaper.SearchBound

open RSGRecognition
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open TimedMachine
open Polynomial

variable {A : Type} [Coding A] [Inhabited A]

theorem poly_power (p : ℕ[X]) : ∃ C : ℕ, ∀ x : ℕ, p.eval x ≤ (x + 2) ^ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hp⟩ := hp
    obtain ⟨D, hq⟩ := hq
    let E := max C D
    refine ⟨E + 1, fun x => ?_⟩
    have left := (hp x).trans (Nat.pow_le_pow_right (by omega : 0 < x + 2) (le_max_left C D))
    have right := (hq x).trans (Nat.pow_le_pow_right (by omega : 0 < x + 2) (le_max_right C D))
    rw [eval_add, pow_succ]
    calc
      _ ≤ (x + 2) ^ E + (x + 2) ^ E := Nat.add_le_add left right
      _ = (x + 2) ^ E * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  | monomial d a =>
    refine ⟨a + d, fun x => ?_⟩
    rw [eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) a))
      (Nat.pow_le_pow_left (by omega) d)

end RSGPaper.SearchBound

end

section

set_option autoImplicit false

namespace RSGPaper.TimeEnvelope

open RSGRecognition

theorem exponent_one {e : ℝ} (nonnegative : 0 ≤ e) (w : Word) : 1 ≤ ((threeSATSize w : ℝ) + 1) ^ e := by
  have size : (1 : ℝ) ≤ (threeSATSize w : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (threeSATSize w)]
  simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) size nonnegative

theorem two_le_base {e : ℝ} (nonnegative : 0 ≤ e) (w : Word) : 2 ≤ base e w := by
  have rate : 2 ≤ (2 : ℝ) ^ ((threeSATSize w : ℝ) + 1) ^ e := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (exponent_one nonnegative w)
  have nonneg : 0 ≤ (2 : ℝ) ^ ((threeSATSize w : ℝ) + 1) ^ e := by positivity
  calc
    _ ≤ _ := rate
    _ = (2 : ℝ) ^ ((threeSATSize w : ℝ) + 1) ^ e * 1 := (mul_one _).symm
    _ ≤ base e w := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) w.length]) nonneg

theorem pow_eq (e : ℝ) (w : Word) (C : ℕ) : base e w ^ C = satTimeBound C e w := by
  let q := ((threeSATSize w : ℝ) + 1) ^ e
  have power : ((2 : ℝ) ^ q) ^ C = (2 : ℝ) ^ ((C : ℝ) * q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm q]
  simp only [base, satTimeBound, mul_pow, ← power, q]

theorem smaller {e : ℝ} {a b : Word → ℝ} (h : Bounded e b) (le : ∀ w, a w ≤ b w) :
    Bounded e a := by
  obtain ⟨C, bound⟩ := h
  exact ⟨C, fun w => (le w).trans (bound w)⟩

theorem const {e : ℝ} (nonnegative : 0 ≤ e) (k : ℕ) : Bounded e (fun _ => (k : ℝ)) := by
  refine ⟨k, fun w => ?_⟩
  have le2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  exact le2.trans (pow_le_pow_left₀ (by norm_num) (two_le_base nonnegative w) _)

theorem length {e : ℝ} (nonnegative : 0 ≤ e) : Bounded e (fun w => (w.length : ℝ)) := by
  refine ⟨1, fun w => ?_⟩
  have rate : 1 ≤ (2 : ℝ) ^ ((threeSATSize w : ℝ) + 1) ^ e :=
    Real.one_le_rpow (by norm_num) ((exponent_one nonnegative w).trans' (by norm_num))
  rw [pow_one, base]
  calc
    _ ≤ (w.length : ℝ) + 1 := by norm_num
    _ ≤ _ := le_mul_of_one_le_left (by positivity) rate

theorem add {e : ℝ} (nonnegative : 0 ≤ e) {a b : Word → ℝ}
    (ha : Bounded e a) (hb : Bounded e b) : Bounded e (fun w => a w + b w) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  let K := max A B
  refine ⟨K + 1, fun w => ?_⟩
  have two := two_le_base nonnegative w
  have one : 1 ≤ base e w := by linarith
  have left := (ha w).trans (pow_le_pow_right₀ one (le_max_left A B))
  have right := (hb w).trans (pow_le_pow_right₀ one (le_max_right A B))
  rw [pow_succ]
  calc
    _ ≤ base e w ^ K + base e w ^ K := add_le_add left right
    _ = base e w ^ K * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left two (pow_nonneg (by linarith) _)

theorem mul {e : ℝ} (nonnegative : 0 ≤ e) {a b : Word → ℝ} (bNonnegative : ∀ w, 0 ≤ b w)
    (ha : Bounded e a) (hb : Bounded e b) : Bounded e (fun w => a w * b w) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  refine ⟨A+B, fun w => ?_⟩
  have pos := two_le_base nonnegative w
  rw [pow_add]
  exact mul_le_mul (ha w) (hb w) (bNonnegative w) (pow_nonneg (by linarith) _)

theorem pow {e : ℝ} (nonnegative : 0 ≤ e) {a : Word → ℝ} (an : ∀ w, 0 ≤ a w)
    (bound : Bounded e a) (k : ℕ) : Bounded e (fun w => a w ^ k) := by
  obtain ⟨C,bound⟩ := bound
  refine ⟨C*k, fun w => ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (an w) (bound w) k

theorem polynomial {e : ℝ} (nonnegative : 0 ≤ e) (p : Polynomial ℕ) {n : Word → ℕ}
    (bounded : Bounded e (fun w => (n w : ℝ))) : Bounded e (fun w => ((p.eval (n w) : ℕ) : ℝ)) := by
  obtain ⟨k, bounds⟩ := SearchBound.poly_power p
  have sum : Bounded e (fun w => (n w : ℝ) + 2) := add nonnegative bounded (const nonnegative 2)
  apply smaller (pow nonnegative (by intro w; positivity) sum k)
  intro w
  exact_mod_cast bounds (n w)

theorem exponent {e : ℝ} {z : Word → ℝ} (K : ℕ)
    (bound : ∀ w, z w ≤ (K : ℝ) * ((threeSATSize w : ℝ) + 1) ^ e) :
    Bounded e (fun w => (2 : ℝ) ^ z w) := by
  refine ⟨K, fun w => ?_⟩
  have first := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (bound w)
  refine first.trans ?_
  rw [pow_eq, satTimeBound]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (show (1 : ℝ) ≤ (w.length : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) w.length]))

theorem scaled_power {e : ℝ} (nonnegative : 0 ≤ e) (small : e ≤ 1)
    {κ x y : ℝ} (κOne : 1 ≤ κ) (xNonnegative : 0 ≤ x) (yNonnegative : 0 ≤ y)
    (bounded : x ≤ κ * y) : x ^ e ≤ κ * y ^ e := by
  have κNonnegative : 0 ≤ κ := by linarith
  calc
    _ ≤ (κ * y) ^ e := Real.rpow_le_rpow xNonnegative bounded nonnegative
    _ = κ ^ e * y ^ e := Real.mul_rpow κNonnegative yNonnegative
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg yNonnegative _)
      simpa using Real.rpow_le_rpow_of_exponent_le κOne small

end RSGPaper.TimeEnvelope

end

section

set_option autoImplicit false

namespace RSGPaper.TransferArithmetic

theorem log_and_power (ε x n : ℝ) (hε₀ : 0 < ε) (hε₄ : ε < 4)
    (hx : 1 ≤ x) (hn : 1 ≤ n) (K C : ℕ)
    (size : n ≤ (2 : ℝ) ^ ((K : ℝ) * x ^ (1 / 4 : ℝ))) :
    let e : ℝ := max (1 / 4) (1 - ε / 4)
    (2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ (4 - ε)) * (n + 1) ^ C ≤
      (2 : ℝ) ^ (((C * ((K + 1) ^ 4 + (K + 1)) : ℕ) : ℝ) * x ^ e) := by
  dsimp only
  let e : ℝ := max (1 / 4) (1 - ε / 4)
  let q : ℝ := (K : ℝ) + 1
  have baseTwo : (1 : ℝ) < 2 := by norm_num
  have h0x : 0 ≤ x := by linarith
  have h0ε : 0 ≤ 4 - ε := by linarith
  have he₁ : (1 / 4 : ℝ) ≤ e := le_max_left _ _
  have he₂ : 1 - ε / 4 ≤ e := le_max_right _ _
  have he : 0 ≤ e := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans he₁
  have log0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg baseTwo hn
  have logBound : Real.logb 2 n ≤ (K : ℝ) * x ^ (1 / 4 : ℝ) :=
    (Real.logb_le_iff_le_rpow baseTwo (by linarith)).mpr size
  have q1 : 1 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) K]
  have kq : (K : ℝ) ≤ q := by dsimp [q]; linarith
  have qpow : (K : ℝ) ^ (4 - ε) ≤ q ^ (4 : ℕ) := by
    calc
      _ ≤ q ^ (4 - ε) := Real.rpow_le_rpow (Nat.cast_nonneg _) kq h0ε
      _ ≤ q ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le q1 (by linarith)
      _ = _ := by norm_num
  have logs : Real.logb 2 n ^ (4 - ε) ≤ q ^ (4 : ℕ) * x ^ e := by
    calc
      _ ≤ ((K : ℝ) * x ^ (1 / 4 : ℝ)) ^ (4 - ε) := Real.rpow_le_rpow log0 logBound h0ε
      _ = (K : ℝ) ^ (4 - ε) * x ^ (1 - ε / 4) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg h0x _), ← Real.rpow_mul h0x]
        ring_nf
      _ ≤ _ := mul_le_mul qpow (Real.rpow_le_rpow_of_exponent_le hx he₂)
        (Real.rpow_nonneg h0x _) (pow_nonneg (by linarith) _)
  have power : (n + 1) ^ C ≤ (2 : ℝ) ^ ((C : ℝ) * q * x ^ e) := by
    have nonnegative : 0 ≤ (K : ℝ) * x ^ (1 / 4 : ℝ) := by positivity
    have positive : 1 ≤ (2 : ℝ) ^ ((K : ℝ) * x ^ (1 / 4 : ℝ)) :=
      Real.one_le_rpow baseTwo.le nonnegative
    have xBound : x ^ (1 / 4 : ℝ) ≤ x ^ e := Real.rpow_le_rpow_of_exponent_le hx he₁
    have xPowOne : 1 ≤ x ^ e := Real.one_le_rpow hx he
    have sumBound : (K : ℝ) * x ^ (1 / 4 : ℝ) + 1 ≤ q * x ^ e := by
      dsimp [q]
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left xBound (Nat.cast_nonneg _)) xPowOne
    have bigger : n + 1 ≤ (2 : ℝ) ^ (q * x ^ e) := by
      calc
        _ ≤ (2 : ℝ) ^ ((K : ℝ) * x ^ (1 / 4 : ℝ)) + (2 : ℝ) ^ ((K : ℝ) * x ^ (1 / 4 : ℝ)) :=
          add_le_add size positive
        _ = (2 : ℝ) ^ ((K : ℝ) * x ^ (1 / 4 : ℝ) + 1) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le baseTwo.le sumBound
    calc
      _ ≤ ((2 : ℝ) ^ (q * x ^ e)) ^ C := pow_le_pow_left₀ (by linarith) bigger _
      _ = _ := by rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have exponentBound : (C : ℝ) * Real.logb 2 n ^ (4 - ε) ≤ (C : ℝ) * (q ^ (4 : ℕ) * x ^ e) :=
    mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg _)
  calc
    _ ≤ (2 : ℝ) ^ ((C : ℝ) * (q ^ (4 : ℕ) * x ^ e)) *
        (2 : ℝ) ^ ((C : ℝ) * q * x ^ e) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le baseTwo.le exponentBound) power (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      dsimp [q,e]
      ring

end RSGPaper.TransferArithmetic

end

section

set_option autoImplicit false

namespace RSGPaper.SubexpTransfer

open RSGRecognition
open Turing
open SATNormalize
open TimeEnvelope
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped commutatorElement

private noncomputable def normalizeProgram : PolyProgram id id SATNormalize.normalize :=
  (BooleanLists.packProgram.comp normalize_poly.program).comp BooleanLists.unpackProgram

theorem from_joint_with_generator_cap (joint : JointFourthRootReductionWithGeneratorCap)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₄ : ε < 4)
    (improved : FasterRecognitionWithGeneratorCap ε) :
    ThreeSATInTimeExp (max (1 / 4) (1 - ε / 4)) := by
  classical
  let e : ℝ := max (1 / 4) (1 - ε / 4)
  have minimum : (1 / 4 : ℝ) ≤ e := le_max_left _ _
  have nonneg : 0 ≤ e := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans minimum
  have small : e ≤ 1 := max_le (by norm_num) (by linarith)
  obtain ⟨K, reductionMachine, reduce, reduction⟩ := joint
  obtain ⟨J, recognizer, dec, recognizes⟩ := improved
  let φ (w : Word) := (normalize_spec w).choose
  have spec (w : Word) := (normalize_spec w).choose_spec
  have input (w : Word) : SATNormalize.normalize w = formulaWord (φ w) := (spec w).1
  let size (w : Word) : ℝ := (formulaSize (φ w) : ℝ) + 1
  have scale (w : Word) : size w ^ e ≤
      ((formulaSize reject + 1 : ℕ) : ℝ) * ((threeSATSize w : ℝ) + 1) ^ e := by
    have one : (1 : ℝ) ≤ ((formulaSize reject + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_pos (formulaSize reject))
    apply scaled_power nonneg small one (by dsimp [size]; positivity) (by positivity)
    dsimp [size]
    have relation : formulaSize (φ w) + 1 ≤ (formulaSize reject + 1) * (threeSATSize w + 1) := by
      have h : formulaSize (φ w) ≤ threeSATSize w + formulaSize reject := (spec w).2.2.1
      calc
        _ ≤ threeSATSize w + formulaSize reject + 1 := Nat.add_le_add_right h 1
        _ ≤ _ := by nlinarith [Nat.zero_le (formulaSize reject * threeSATSize w)]
    exact_mod_cast relation
  have expBound (A : ℕ) : Bounded e (fun w => (2 : ℝ) ^ ((A : ℝ) * size w ^ e)) := by
    apply exponent (A * (formulaSize reject + 1))
    intro w
    have h := mul_le_mul_of_nonneg_left (scale w) (Nat.cast_nonneg A)
    push_cast
    simpa [mul_assoc] using h
  have normalizeLen : Bounded e (fun w => ((SATNormalize.normalize w).length : ℝ)) :=
    smaller (add nonneg (length nonneg) (const nonneg ((formulaWord reject).length)))
      (fun w => by exact_mod_cast (spec w).2.2.2)
  have oneBound : Bounded e (fun _ => (1 : ℝ)) := by simpa using const nonneg (1 : ℕ)
  have normPlus : Bounded e (fun w => ((SATNormalize.normalize w).length : ℝ) + 1) :=
    add nonneg normalizeLen oneBound
  let reduceTime (w : Word) : ℝ :=
    (2 : ℝ) ^ ((K : ℝ) * size w ^ e) * (((SATNormalize.normalize w).length : ℝ) + 1) ^ K
  have reduceBound : Bounded e reduceTime :=
    TimeEnvelope.mul nonneg (by intro w; positivity) (expBound K)
      (TimeEnvelope.pow nonneg (by intro w; positivity) normPlus K)
  have reducer (w : Word) : RunsWithin id reductionMachine reduce (SATNormalize.normalize w) (reduceTime w) := by
    rw [input]
    apply ChartTime.monotone (reduction (φ w)).1
    have large : 1 ≤ size w := by dsimp [size]; linarith [Nat.cast_nonneg (α := ℝ) (formulaSize (φ w))]
    have rate : (K : ℝ) * size w ^ (1 / 4 : ℝ) ≤ (K : ℝ) * size w ^ e :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le large minimum) (Nat.cast_nonneg _)
    simpa [reduceTime, input, size] using mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) rate)
      (by positivity : 0 ≤ (((formulaWord (φ w)).length : ℝ) + 1) ^ K)
  let coeff := J * ((K + 1) ^ 4 + (K + 1))
  let decideTime (w : Word) := (2 : ℝ) ^ ((coeff : ℝ) * size w ^ e)
  have decideBound : Bounded e decideTime := expBound coeff
  have decision (w : Word) :
      (dec (reduce (SATNormalize.normalize w)) = true ↔ threeSAT w) ∧
      RunsWithin Computability.encodeBool recognizer dec (reduce (SATNormalize.normalize w)) (decideTime w) := by
    obtain ⟨n,G,adj,ch,gens,equal,large,cap,sizeBound,conn,trans,bip,prime,two,nil,vertex,edge,inChart,generated,sat⟩ :=
      (reduction (φ w)).2
    obtain ⟨specDec, runDec⟩ :=
      recognizes n G adj ch gens large cap conn trans bip prime two nil vertex edge inChart generated
    rw [input, equal]
    refine ⟨specDec.trans (sat.trans (spec w).2.1.symm), ChartTime.monotone runDec ?_⟩
    have pos : 1 ≤ size w := by dsimp [size]; linarith [Nat.cast_nonneg (α := ℝ) (formulaSize (φ w))]
    have order : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact TransferArithmetic.log_and_power ε (size w) n hε₀ hε₄ pos order K J sizeBound
  let normMachine := TimedMachine.aux (TimedMachine.ofPoly normalizeProgram)
  let normalizedTime (w : Word) : ℝ := ((normalizeProgram.time.eval w.length : ℕ) : ℝ)
  have normRun (w : Word) : RunsWithin id normMachine SATNormalize.normalize w (normalizedTime w) :=
    TimedMachine.runsWithin (TimedMachine.ofPoly normalizeProgram) w
  have normBound : Bounded e normalizedTime := polynomial nonneg normalizeProgram.time (length nonneg)
  have normCopy : Bounded e (fun w => 2 * (((SATNormalize.normalize w).length : ℝ) + 1)) :=
    TimeEnvelope.mul nonneg (by intro w; positivity) (const nonneg 2) normPlus
  let builder := ExactTM2Compose.machine normMachine reductionMachine
  let buildWord := reduce ∘ SATNormalize.normalize
  let buildTime (w : Word) : ℝ :=
    normalizedTime w + 2 * (((SATNormalize.normalize w).length : ℝ) + 1) + reduceTime w
  have built (w : Word) : RunsWithin id builder buildWord w (buildTime w) :=
    ExactTM2Compose.run (normRun w) (reducer w)
  have buildBound : Bounded e buildTime := add nonneg (add nonneg normBound normCopy) reduceBound
  have buildLen : Bounded e (fun w => ((buildWord w).length : ℝ)) :=
    smaller (add nonneg (length nonneg)
      (TimeEnvelope.mul nonneg (by intro; positivity) buildBound (const nonneg builder.tm.growth)))
      (fun w => ExactTM2Compose.output_length (built w))
  have buildCopy : Bounded e (fun w => 2 * (((buildWord w).length : ℝ) + 1)) :=
    TimeEnvelope.mul nonneg (by intro w; positivity) (const nonneg 2) (add nonneg buildLen oneBound)
  obtain ⟨C, time⟩ := add nonneg (add nonneg buildBound buildCopy) decideBound
  refine ⟨C, ExactTM2Compose.machine builder recognizer, dec ∘ buildWord, ?_⟩
  intro w _
  refine ⟨(decision w).1, ChartTime.monotone (ExactTM2Compose.run (built w) (decision w).2) ?_⟩
  exact (time w).trans_eq (pow_eq e w C)

end RSGPaper.SubexpTransfer

end

open RSGPaper RSGRecognition


theorem solution (ε : ℝ) (hε₀ : 0 < ε) (hε₄ : ε < 4) :
    (∃ (C : ℕ) (M : Turing.TM2ComputableAux Bool Bool) (dec : Word → Bool),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
        (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
        2 ≤ n → gens.length ≤ n → G.Connected → IsVertexTransitive G → G.IsBipartite → NoNontrivialModule G →
        IsPGroup 2 (GraphAut G) → upperCentralSeries (GraphAut G) 4 = ⊤ →
        HasSystem G IndexKind.vertex → HasSystem G IndexKind.edge →
        (∀ g ∈ GraphAut G, InChart ch g) → Subgroup.closure {g | g ∈ gens} = GraphAut G →
          (dec (chartInstanceWord G adj ch ++ permsWord gens) = true ↔ IsRSG G) ∧
          RunsWithin Computability.encodeBool M dec (chartInstanceWord G adj ch ++ permsWord gens)
            ((2 : ℝ) ^ ((C : ℝ) * Real.logb 2 n ^ (4 - ε)) * ((n : ℝ) + 1) ^ C)) →
      ThreeSATInTimeExp (max (1 / 4) (1 - ε / 4)) := by
  exact SubexpTransfer.from_joint_with_generator_cap QuarticNumericFinish.joint_with_generator_cap ε hε₀ hε₄

