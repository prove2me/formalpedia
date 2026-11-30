-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.coin_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:22:32.637822+00:00
-- url     : https://prove2.me/submissions/38f879df-24ff-438a-8afc-7f3f8bd224fa

import Mathlib
import Definitions.hex_54.hex_a8.Def_HypergraphUnreliability_FPRAS_Machine
import Definitions.hex_4a.hex_23.Def_HypergraphUnreliability_FPRAS_CoinBridge
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Theorems.hex_ac.hex_e2.Thm_HypergraphUnreliability_FPRAS_finite_tm2_of_polyTime

set_option linter.unusedVariables false

open Turing

namespace HypergraphUnreliability.FPRAS.BridgeC

variable (tm₁ tm₃ : FinTM2)

abbrev Key : Type := tm₁.K ⊕ (tm₃.K ⊕ Fin 4)

abbrev Gam : Key tm₁ tm₃ → Type
  | .inl a => tm₁.Γ a
  | .inr (.inl b) => tm₃.Γ b
  | .inr (.inr _) => Bool

abbrev Lab : Type := tm₁.Λ ⊕ (tm₃.Λ ⊕ Fin 8)

abbrev Sta : Type := tm₁.σ × tm₃.σ × Option Bool

def pack (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) : (k : Key tm₁ tm₃) → List (Gam tm₁ tm₃ k)
  | .inl a => S₁ a
  | .inr (.inl b) => S₃ b
  | .inr (.inr j) => A j

variable {tm₁ tm₃}

@[simp] theorem pack_inl (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (a : tm₁.K) : pack tm₁ tm₃ S₁ S₃ A (.inl a) = S₁ a := rfl
@[simp] theorem pack_inrl (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (b : tm₃.K) : pack tm₁ tm₃ S₁ S₃ A (.inr (.inl b)) = S₃ b := rfl
@[simp] theorem pack_inrr (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (j : Fin 4) : pack tm₁ tm₃ S₁ S₃ A (.inr (.inr j)) = A j := rfl

theorem pack_update_inl (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (k : tm₁.K) (x : List (tm₁.Γ k)) :
    Function.update (pack tm₁ tm₃ S₁ S₃ A) (Sum.inl k) x
      = pack tm₁ tm₃ (Function.update S₁ k x) S₃ A := by
  funext j
  rcases j with a | (b | u)
  · by_cases h : a = k
    · subst h; simp [pack]
    · rw [Function.update_of_ne (by simp [h]), pack, pack, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl

theorem pack_update_inrl (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (k : tm₃.K) (x : List (tm₃.Γ k)) :
    Function.update (pack tm₁ tm₃ S₁ S₃ A) (Sum.inr (Sum.inl k)) x
      = pack tm₁ tm₃ S₁ (Function.update S₃ k x) A := by
  funext j
  rcases j with a | (b | u)
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : b = k
    · subst h; simp [pack]
    · rw [Function.update_of_ne (by simp [h]), pack, pack, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; rfl

theorem pack_update_inrr (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (k : Fin 4) (x : List Bool) :
    Function.update (pack tm₁ tm₃ S₁ S₃ A) (Sum.inr (Sum.inr k)) x
      = pack tm₁ tm₃ S₁ S₃ (Function.update A k x) := by
  funext j
  rcases j with a | (b | u)
  · rw [Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp)]; rfl
  · by_cases h : u = k
    · subst h; simp [pack]
    · rw [Function.update_of_ne (by simp [h]), pack, pack, Function.update_of_ne h]

variable (tm₁ tm₃)

/-- Labels of the middle phase. -/
abbrev mid (j : Fin 8) : Lab tm₁ tm₃ := Sum.inr (Sum.inr j)

def tr₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ → TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)
  | .push k g q => .push (Sum.inl k) (fun s => g s.1) (tr₁ q)
  | .peek k g q => .peek (Sum.inl k) (fun s o => (g s.1 o, s.2)) (tr₁ q)
  | .pop k g q => .pop (Sum.inl k) (fun s o => (g s.1 o, s.2)) (tr₁ q)
  | .load g q => .load (fun s => (g s.1, s.2)) (tr₁ q)
  | .branch g q r => .branch (fun s => g s.1) (tr₁ q) (tr₁ r)
  | .goto g => .goto (fun s => Sum.inl (g s.1))
  | .halt => .goto (fun _ => mid tm₁ tm₃ 0)

def tr₃ : TM2.Stmt tm₃.Γ tm₃.Λ tm₃.σ → TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)
  | .push k g q => .push (Sum.inr (Sum.inl k)) (fun s => g s.2.1) (tr₃ q)
  | .peek k g q => .peek (Sum.inr (Sum.inl k)) (fun s o => (s.1, g s.2.1 o, s.2.2)) (tr₃ q)
  | .pop k g q => .pop (Sum.inr (Sum.inl k)) (fun s o => (s.1, g s.2.1 o, s.2.2)) (tr₃ q)
  | .load g q => .load (fun s => (s.1, g s.2.1, s.2.2)) (tr₃ q)
  | .branch g q r => .branch (fun s => g s.2.1) (tr₃ q) (tr₃ r)
  | .goto g => .goto (fun s => Sum.inr (Sum.inl (g s.2.1)))
  | .halt => .halt

def lab₁ : Option tm₁.Λ → Option (Lab tm₁ tm₃)
  | none => some (mid tm₁ tm₃ 0)
  | some l => some (Sum.inl l)

def lab₃ : Option tm₃.Λ → Option (Lab tm₁ tm₃)
  | none => none
  | some l => some (Sum.inr (Sum.inl l))

theorem stepAux_tr₁ (q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v₁ : tm₁.σ) (v₃ : tm₃.σ) (b : Option Bool)
    (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k)) (A : Fin 4 → List Bool) :
    TM2.stepAux (tr₁ tm₁ tm₃ q) (v₁, v₃, b) (pack tm₁ tm₃ S₁ S₃ A)
      = ⟨lab₁ tm₁ tm₃ (TM2.stepAux q v₁ S₁).l, ((TM2.stepAux q v₁ S₁).var, v₃, b),
          pack tm₁ tm₃ (TM2.stepAux q v₁ S₁).stk S₃ A⟩ := by
  induction q generalizing v₁ S₁ with
  | push k g q ih => simp only [tr₁, TM2.stepAux, pack_inl, pack_update_inl]; exact ih _ _
  | peek k g q ih => simp only [tr₁, TM2.stepAux, pack_inl]; exact ih _ _
  | pop k g q ih => simp only [tr₁, TM2.stepAux, pack_inl, pack_update_inl]; exact ih _ _
  | load g q ih => simp only [tr₁, TM2.stepAux]; exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v₁
      · simp only [tr₁, TM2.stepAux, hg, Bool.cond_false]; exact ihr _ _
      · simp only [tr₁, TM2.stepAux, hg, Bool.cond_true]; exact ihq _ _
  | goto g => simp only [tr₁, TM2.stepAux, lab₁]
  | halt => simp only [tr₁, TM2.stepAux, lab₁]

theorem stepAux_tr₃ (q : TM2.Stmt tm₃.Γ tm₃.Λ tm₃.σ) (v₁ : tm₁.σ) (v₃ : tm₃.σ) (b : Option Bool)
    (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k)) (A : Fin 4 → List Bool) :
    TM2.stepAux (tr₃ tm₁ tm₃ q) (v₁, v₃, b) (pack tm₁ tm₃ S₁ S₃ A)
      = ⟨lab₃ tm₁ tm₃ (TM2.stepAux q v₃ S₃).l, (v₁, (TM2.stepAux q v₃ S₃).var, b),
          pack tm₁ tm₃ S₁ (TM2.stepAux q v₃ S₃).stk A⟩ := by
  induction q generalizing v₃ S₃ with
  | push k g q ih => simp only [tr₃, TM2.stepAux, pack_inrl, pack_update_inrl]; exact ih _ _
  | peek k g q ih => simp only [tr₃, TM2.stepAux, pack_inrl]; exact ih _ _
  | pop k g q ih => simp only [tr₃, TM2.stepAux, pack_inrl, pack_update_inrl]; exact ih _ _
  | load g q ih => simp only [tr₃, TM2.stepAux]; exact ih _ _
  | branch g q r ihq ihr =>
      cases hg : g v₃
      · simp only [tr₃, TM2.stepAux, hg, Bool.cond_false]; exact ihr _ _
      · simp only [tr₃, TM2.stepAux, hg, Bool.cond_true]; exact ihq _ _
  | goto g => simp only [tr₃, TM2.stepAux, lab₃]
  | halt => simp only [tr₃, TM2.stepAux, lab₃]


section Prog

variable (oa₁ : tm₁.Γ tm₁.k₁ ≃ Bool) (ia₃ : tm₃.Γ tm₃.k₀ ≃ Bool)

abbrev auxK (j : Fin 4) : Key tm₁ tm₃ := Sum.inr (Sum.inr j)
abbrev outK : Key tm₁ tm₃ := Sum.inl tm₁.k₁
abbrev inK : Key tm₁ tm₃ := Sum.inr (Sum.inl tm₃.k₀)

/-- Pop from machine 1's output stack into the buffer (as a bit). -/
abbrev popOut (q : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)) :
    TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) :=
  .pop (outK tm₁ tm₃) (fun v o => (v.1, v.2.1, o.map oa₁)) q

abbrev popAux (j : Fin 4) (q : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)) :
    TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) :=
  .pop (auxK tm₁ tm₃ j) (fun v o => (v.1, v.2.1, o)) q

abbrev pushAux (j : Fin 4) (f : Sta tm₁ tm₃ → Bool)
    (q : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)) :
    TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) :=
  .push (auxK tm₁ tm₃ j) f q

abbrev pushIn (f : Sta tm₁ tm₃ → Bool)
    (q : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)) :
    TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) :=
  .push (inK tm₁ tm₃) (fun v => ia₃.symm (f v)) q

abbrev go (j : Fin 8) : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) :=
  .goto (fun _ => mid tm₁ tm₃ j)

/-- The middle phase: 0 parse, 1 digit, 2 decrement, 3 restore, 4 coin, 5 separator,
6 move the word, 7 emit the doubled word. Aux stacks: 0 coins, 1 counter, 2 borrow, 3 word. -/
def midProg : Fin 8 → TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)
  | 0 => popOut tm₁ tm₃ oa₁ (.branch (fun v => v.2.2 == some true) (go tm₁ tm₃ 1) (go tm₁ tm₃ 2))
  | 1 => popOut tm₁ tm₃ oa₁ (pushAux tm₁ tm₃ 1 (fun v => v.2.2.getD false) (go tm₁ tm₃ 0))
  | 2 => popAux tm₁ tm₃ 1 (.branch (fun v => v.2.2.isNone) (go tm₁ tm₃ 5)
          (.branch (fun v => v.2.2 == some true)
            (pushAux tm₁ tm₃ 1 (fun _ => false) (go tm₁ tm₃ 3))
            (pushAux tm₁ tm₃ 2 (fun _ => true) (go tm₁ tm₃ 2))))
  | 3 => popAux tm₁ tm₃ 2 (.branch (fun v => v.2.2.isSome)
          (pushAux tm₁ tm₃ 1 (fun _ => true) (go tm₁ tm₃ 3)) (go tm₁ tm₃ 4))
  | 4 => popAux tm₁ tm₃ 0 (pushIn tm₁ tm₃ ia₃ (fun v => v.2.2.getD false) (go tm₁ tm₃ 2))
  | 5 => pushIn tm₁ tm₃ ia₃ (fun _ => false) (go tm₁ tm₃ 6)
  | 6 => popOut tm₁ tm₃ oa₁ (.branch (fun v => v.2.2.isSome)
          (pushAux tm₁ tm₃ 3 (fun v => v.2.2.getD false) (go tm₁ tm₃ 6)) (go tm₁ tm₃ 7))
  | 7 => popAux tm₁ tm₃ 3 (.branch (fun v => v.2.2.isSome)
          (pushIn tm₁ tm₃ ia₃ (fun v => v.2.2.getD false)
            (pushIn tm₁ tm₃ ia₃ (fun _ => true) (go tm₁ tm₃ 7)))
          (.goto (fun _ => Sum.inr (Sum.inl tm₃.main))))

def prog : Lab tm₁ tm₃ → TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)
  | .inl l => tr₁ tm₁ tm₃ (tm₁.m l)
  | .inr (.inl l) => tr₃ tm₁ tm₃ (tm₃.m l)
  | .inr (.inr j) => midProg tm₁ tm₃ oa₁ ia₃ j

/-- `n` steps of the program lead from `a` to `b`. -/
def Reach (a b : TM2.Cfg (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)) (n : ℕ) : Prop :=
  (flip bind (TM2.step (prog tm₁ tm₃ oa₁ ia₃)))^[n] (some a) = some b

variable {tm₁ tm₃ oa₁ ia₃}

theorem Reach.refl (a : TM2.Cfg (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)) :
    Reach tm₁ tm₃ oa₁ ia₃ a a 0 := rfl

theorem Reach.trans {a b c : TM2.Cfg (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)} {n m : ℕ}
    (h₁ : Reach tm₁ tm₃ oa₁ ia₃ a b n) (h₂ : Reach tm₁ tm₃ oa₁ ia₃ b c m) :
    Reach tm₁ tm₃ oa₁ ia₃ a c (n + m) := by
  unfold Reach at *
  rw [add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Reach.single {a b : TM2.Cfg (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)}
    (h : TM2.step (prog tm₁ tm₃ oa₁ ia₃) a = some b) : Reach tm₁ tm₃ oa₁ ia₃ a b 1 := by
  unfold Reach
  rw [Function.iterate_one]
  exact h

end Prog


section Steps

variable {tm₁ tm₃ : FinTM2} {oa₁ : tm₁.Γ tm₁.k₁ ≃ Bool} {ia₃ : tm₃.Γ tm₃.k₀ ≃ Bool}
variable (v₁ : tm₁.σ) (v₃ : tm₃.σ) (b : Option Bool)
  (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (S₃ : (k : tm₃.K) → List (tm₃.Γ k)) (A : Fin 4 → List Bool)

theorem step_parse_true (x : tm₁.Γ tm₁.k₁) (xs : List (tm₁.Γ tm₁.k₁)) (hS : S₁ tm₁.k₁ = x :: xs)
    (hx : oa₁ x = true) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 0), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 1), (v₁, v₃, some true), pack tm₁ tm₃ (Function.update S₁ tm₁.k₁ xs) S₃ A⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hS, hx, pack_update_inl]

theorem step_parse_false (x : tm₁.Γ tm₁.k₁) (xs : List (tm₁.Γ tm₁.k₁)) (hS : S₁ tm₁.k₁ = x :: xs)
    (hx : oa₁ x = false) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 0), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, some false), pack tm₁ tm₃ (Function.update S₁ tm₁.k₁ xs) S₃ A⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hS, hx, pack_update_inl]

theorem step_digit (x : tm₁.Γ tm₁.k₁) (xs : List (tm₁.Γ tm₁.k₁)) (hS : S₁ tm₁.k₁ = x :: xs) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 1), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 0), (v₁, v₃, some (oa₁ x)),
        pack tm₁ tm₃ (Function.update S₁ tm₁.k₁ xs) S₃ (Function.update A 1 (oa₁ x :: A 1))⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hS, pack_update_inl, pack_update_inrr]

theorem step_dec_nil (hA : A 1 = []) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 5), (v₁, v₃, none), pack tm₁ tm₃ S₁ S₃ A⟩ 1 := by
  apply Reach.single
  have : Function.update A 1 [] = A := by rw [← hA]; exact Function.update_eq_self _ _
  simp [TM2.step, prog, midProg, TM2.stepAux, hA, pack_update_inrr, this]

theorem step_dec_true (l : List Bool) (hA : A 1 = true :: l) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 3), (v₁, v₃, some true), pack tm₁ tm₃ S₁ S₃ (Function.update A 1 (false :: l))⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hA, pack_update_inrr]

theorem step_dec_false (l : List Bool) (hA : A 1 = false :: l) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, some false),
        pack tm₁ tm₃ S₁ S₃ (Function.update (Function.update A 1 l) 2 (true :: A 2))⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hA, pack_update_inrr]

theorem step_restore_cons (x : Bool) (t : List Bool) (hA : A 2 = x :: t) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 3), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 3), (v₁, v₃, some x),
        pack tm₁ tm₃ S₁ S₃ (Function.update (Function.update A 2 t) 1 (true :: A 1))⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hA, pack_update_inrr]

theorem step_restore_nil (hA : A 2 = []) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 3), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 4), (v₁, v₃, none), pack tm₁ tm₃ S₁ S₃ A⟩ 1 := by
  apply Reach.single
  have : Function.update A 2 [] = A := by rw [← hA]; exact Function.update_eq_self _ _
  simp [TM2.step, prog, midProg, TM2.stepAux, hA, pack_update_inrr, this]

theorem step_coin (c : Bool) (cs : List Bool) (hA : A 0 = c :: cs) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 4), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, some c),
        pack tm₁ tm₃ S₁ (Function.update S₃ tm₃.k₀ (ia₃.symm c :: S₃ tm₃.k₀)) (Function.update A 0 cs)⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hA, pack_update_inrr, pack_update_inrl]

theorem step_sep :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 5), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 6), (v₁, v₃, b),
        pack tm₁ tm₃ S₁ (Function.update S₃ tm₃.k₀ (ia₃.symm false :: S₃ tm₃.k₀)) A⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, pack_update_inrl]

theorem step_movew_cons (x : tm₁.Γ tm₁.k₁) (xs : List (tm₁.Γ tm₁.k₁)) (hS : S₁ tm₁.k₁ = x :: xs) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 6), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 6), (v₁, v₃, some (oa₁ x)),
        pack tm₁ tm₃ (Function.update S₁ tm₁.k₁ xs) S₃ (Function.update A 3 (oa₁ x :: A 3))⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hS, pack_update_inl, pack_update_inrr]

theorem step_movew_nil (hS : S₁ tm₁.k₁ = []) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 6), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 7), (v₁, v₃, none), pack tm₁ tm₃ S₁ S₃ A⟩ 1 := by
  apply Reach.single
  have : Function.update S₁ tm₁.k₁ [] = S₁ := by rw [← hS]; exact Function.update_eq_self _ _
  simp [TM2.step, prog, midProg, TM2.stepAux, hS, pack_update_inl, this]

theorem step_emit_cons (c : Bool) (t : List Bool) (hA : A 3 = c :: t) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 7), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 7), (v₁, v₃, some c),
        pack tm₁ tm₃ S₁ (Function.update S₃ tm₃.k₀ (ia₃.symm true :: ia₃.symm c :: S₃ tm₃.k₀))
          (Function.update A 3 t)⟩ 1 := by
  apply Reach.single
  simp [TM2.step, prog, midProg, TM2.stepAux, hA, pack_update_inrr, pack_update_inrl]

theorem step_emit_nil (hA : A 3 = []) :
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 7), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (Sum.inr (Sum.inl tm₃.main)), (v₁, v₃, none), pack tm₁ tm₃ S₁ S₃ A⟩ 1 := by
  apply Reach.single
  have : Function.update A 3 [] = A := by rw [← hA]; exact Function.update_eq_self _ _
  simp [TM2.step, prog, midProg, TM2.stepAux, hA, pack_update_inrr, this]

end Steps


section Loops

variable {tm₁ tm₃ : FinTM2} {oa₁ : tm₁.Γ tm₁.k₁ ≃ Bool} {ia₃ : tm₃.Γ tm₃.k₀ ≃ Bool}
variable (v₁ : tm₁.σ) (v₃ : tm₃.σ)

theorem parse_loop (rest : List Bool) (S₃ : (k : tm₃.K) → List (tm₃.Γ k)) :
    ∀ (ds : List Bool) (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (A : Fin 4 → List Bool) (b : Option Bool),
      S₁ tm₁.k₁ = ((ds.flatMap fun c => [true, c]) ++ false :: rest).map oa₁.symm →
      Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 0), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
        ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, some false),
          pack tm₁ tm₃ (Function.update S₁ tm₁.k₁ (rest.map oa₁.symm)) S₃
            (Function.update A 1 (ds.reverse ++ A 1))⟩ (2 * ds.length + 1)
  | [], S₁, A, b, hS => by
      have h := step_parse_false (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b S₁ S₃ A (oa₁.symm false)
        (rest.map oa₁.symm) (by simpa using hS) (by simp)
      have hA : Function.update A 1 ([].reverse ++ A 1) = A := by simp
      simpa [hA] using h
  | d :: ds, S₁, A, b, hS => by
      set L := ((ds.flatMap fun c => [true, c]) ++ false :: rest).map oa₁.symm with hL
      have h1 := step_parse_true (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b S₁ S₃ A (oa₁.symm true)
        (oa₁.symm d :: L) (by rw [hS, hL]; simp) (by simp)
      have h2 := step_digit (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ (some true)
        (Function.update S₁ tm₁.k₁ (oa₁.symm d :: L)) S₃ A (oa₁.symm d) L (by simp)
      have h3 := parse_loop rest S₃ ds
        (Function.update (Function.update S₁ tm₁.k₁ (oa₁.symm d :: L)) tm₁.k₁ L)
        (Function.update A 1 (oa₁ (oa₁.symm d) :: A 1)) (some (oa₁ (oa₁.symm d))) (by simp [hL])
      have h := (h1.trans h2).trans h3
      simp only [Function.update_idem, Function.update_self, Equiv.apply_symm_apply] at h
      have hlen : 1 + 1 + (2 * ds.length + 1) = 2 * (d :: ds).length + 1 := by simp; ring
      rw [hlen] at h
      simpa using h

/-- Value of a list of bits, least significant first. -/
def bval : List Bool → ℕ
  | [] => 0
  | c :: l => c.toNat + 2 * bval l

theorem bval_replicate_false (k : ℕ) (m : List Bool) :
    bval (List.replicate k false ++ m) = 2 ^ k * bval m := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, bval, ih, pow_succ]; ring

theorem bval_replicate_true (k : ℕ) (m : List Bool) :
    bval (List.replicate k true ++ m) + 1 = 2 ^ k * (bval m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, bval, Bool.toNat_true, pow_succ]
      have : 1 + 2 * bval (List.replicate k true ++ m) + 1 = 2 * (bval (List.replicate k true ++ m) + 1) := by ring
      rw [this, ih]; ring

theorem bval_all_false : ∀ l : List Bool, (∀ x ∈ l, x = false) → bval l = 0
  | [], _ => rfl
  | c :: l, h => by
      have hc := h c (by simp)
      subst hc
      simp [bval, bval_all_false l (fun x hx => h x (by simp [hx]))]

theorem split_first_true : ∀ l : List Bool,
    (∀ x ∈ l, x = false) ∨ ∃ k r, l = List.replicate k false ++ true :: r
  | [] => Or.inl (by simp)
  | true :: l => Or.inr ⟨0, l, rfl⟩
  | false :: l => by
      rcases split_first_true l with h | ⟨k, r, h⟩
      · exact Or.inl (by simpa using h)
      · exact Or.inr ⟨k + 1, r, by simp [h, List.replicate_succ]⟩

theorem all_false_eq_replicate : ∀ l : List Bool, (∀ x ∈ l, x = false) →
    l = List.replicate l.length false
  | [], _ => rfl
  | c :: l, h => by
      have hc := h c (by simp)
      subst hc
      simp [List.replicate_succ, ← all_false_eq_replicate l (fun x hx => h x (by simp [hx]))]

variable (S₁ : (k : tm₁.K) → List (tm₁.Γ k))

theorem dec_zeros : ∀ (k : ℕ) (l' : List Bool) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (b : Option Bool), A 1 = List.replicate k false ++ l' →
    ∃ b', Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, b'),
        pack tm₁ tm₃ S₁ S₃ (Function.update (Function.update A 1 l') 2
          (List.replicate k true ++ A 2))⟩ k
  | 0, l', S₃, A, b, hA => ⟨b, by
      have : Function.update (Function.update A 1 l') 2 (List.replicate 0 true ++ A 2) = A := by
        simp only [List.replicate_zero, List.nil_append] at hA ⊢
        rw [← hA]; simp
      rw [this]; exact Reach.refl _⟩
  | k + 1, l', S₃, A, b, hA => by
      have h1 := step_dec_false (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b S₁ S₃ A
        (List.replicate k false ++ l') (by simpa [List.replicate_succ] using hA)
      obtain ⟨b', h2⟩ := dec_zeros k l' S₃
        (Function.update (Function.update A 1 (List.replicate k false ++ l')) 2 (true :: A 2))
        (some false) (by simp)
      refine ⟨b', ?_⟩
      have h := h1.trans h2
      have e : Function.update (Function.update (Function.update (Function.update A 1
          (List.replicate k false ++ l')) 2 (true :: A 2)) 1 l') 2
          (List.replicate k true ++ (Function.update (Function.update A 1
            (List.replicate k false ++ l')) 2 (true :: A 2)) 2)
          = Function.update (Function.update A 1 l') 2 (List.replicate (k + 1) true ++ A 2) := by
        funext i
        by_cases h2 : i = 2
        · subst h2; simp [List.replicate_succ']
        · by_cases h1 : i = 1
          · subst h1; simp
          · simp [Function.update_of_ne h1, Function.update_of_ne h2]
      rw [e] at h
      rwa [show 1 + k = k + 1 from add_comm _ _] at h

theorem restore_loop : ∀ (k : ℕ) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (b : Option Bool), A 2 = List.replicate k true →
    ∃ b', Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 3), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 3), (v₁, v₃, b'),
        pack tm₁ tm₃ S₁ S₃ (Function.update (Function.update A 2 []) 1
          (List.replicate k true ++ A 1))⟩ k
  | 0, S₃, A, b, hA => ⟨b, by
      have : Function.update (Function.update A 2 []) 1 (List.replicate 0 true ++ A 1) = A := by
        simp only [List.replicate_zero, List.nil_append] at hA ⊢
        rw [← hA]; simp
      rw [this]; exact Reach.refl _⟩
  | k + 1, S₃, A, b, hA => by
      have h1 := step_restore_cons (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b S₁ S₃ A true
        (List.replicate k true) (by simpa [List.replicate_succ] using hA)
      obtain ⟨b', h2⟩ := restore_loop k S₃
        (Function.update (Function.update A 2 (List.replicate k true)) 1 (true :: A 1))
        (some true) (by simp)
      refine ⟨b', ?_⟩
      have h := h1.trans h2
      have e : Function.update (Function.update (Function.update (Function.update A 2
          (List.replicate k true)) 1 (true :: A 1)) 2 []) 1
          (List.replicate k true ++ (Function.update (Function.update A 2
            (List.replicate k true)) 1 (true :: A 1)) 1)
          = Function.update (Function.update A 2 []) 1 (List.replicate (k + 1) true ++ A 1) := by
        funext i
        by_cases h1 : i = 1
        · subst h1; simp [List.replicate_succ']
        · by_cases h2 : i = 2
          · subst h2; simp
          · simp [Function.update_of_ne h1, Function.update_of_ne h2]
      rw [e] at h
      rwa [show 1 + k = k + 1 from add_comm _ _] at h


theorem dec_loop : ∀ (j : ℕ) (l : List Bool) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (b : Option Bool), bval l = j → A 1 = l → A 2 = [] →
    j ≤ (A 0).length →
    ∃ n A', n ≤ (j + 1) * (2 * l.length + 3) ∧ A' 0 = (A 0).drop j ∧ A' 3 = A 3 ∧
      Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 2), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
        ⟨some (mid tm₁ tm₃ 5), (v₁, v₃, none),
          pack tm₁ tm₃ S₁ (Function.update S₃ tm₃.k₀
            ((((A 0).take j).reverse.map ia₃.symm) ++ S₃ tm₃.k₀)) A'⟩ n := by
  intro j
  induction j with
  | zero =>
    intro l S₃ A b hv h1 h2 _
    rcases split_first_true l with hf | ⟨k, r, hl⟩
    · have hl := all_false_eq_replicate l hf
      obtain ⟨b', hz⟩ := dec_zeros (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ S₁ l.length [] S₃ A b
        (by rw [h1, List.append_nil]; exact hl)
      set A₁ := Function.update (Function.update A 1 []) 2 (List.replicate l.length true ++ A 2)
      have hn := step_dec_nil (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b' S₁ S₃ A₁ (by simp [A₁])
      refine ⟨l.length + 1, A₁, by nlinarith, by simp [A₁], by simp [A₁], ?_⟩
      have := hz.trans hn
      simpa using this
    · exfalso
      rw [hl, bval_replicate_false] at hv
      simp [bval] at hv
  | succ j ih =>
    intro l S₃ A b hv h1 h2 hlen
    rcases split_first_true l with hf | ⟨k, r, hl⟩
    · rw [bval_all_false l hf] at hv; omega
    · obtain ⟨c, cs, hA0⟩ : ∃ c cs, A 0 = c :: cs := by
        cases h : A 0 with
        | nil => rw [h] at hlen; simp at hlen
        | cons c cs => exact ⟨c, cs, rfl⟩
      -- zeros
      obtain ⟨b₁, hz⟩ := dec_zeros (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ S₁ k (true :: r) S₃ A b
        (by rw [h1, hl])
      set A₁ := Function.update (Function.update A 1 (true :: r)) 2 (List.replicate k true ++ A 2)
        with hA₁
      have ht := step_dec_true (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b₁ S₁ S₃ A₁ r (by simp [A₁])
      set A₂ := Function.update A₁ 1 (false :: r) with hA₂
      obtain ⟨b₃, hr⟩ := restore_loop (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ S₁ k S₃ A₂ (some true)
        (by simp [A₂, A₁, h2])
      set A₃ := Function.update (Function.update A₂ 2 []) 1 (List.replicate k true ++ A₂ 1)
        with hA₃
      have hrn := step_restore_nil (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b₃ S₁ S₃ A₃ (by simp [A₃])
      have hc := step_coin (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ none S₁ S₃ A₃ c cs
        (by simp [A₃, A₂, A₁, hA0])
      set S₃' := Function.update S₃ tm₃.k₀ (ia₃.symm c :: S₃ tm₃.k₀) with hS₃'
      set A₄ := Function.update A₃ 0 cs with hA₄
      have hbv : bval (List.replicate k true ++ false :: r) = j := by
        have e1 := bval_replicate_true k (false :: r)
        have e2 := bval_replicate_false k (true :: r)
        rw [← hl] at e2
        simp only [bval, Bool.toNat_false, Bool.toNat_true, zero_add] at e1 e2
        have : bval l = bval (List.replicate k true ++ false :: r) + 1 := by
          rw [e1, e2]; ring
        omega
      obtain ⟨n', A', hn', hA'0, hA'3, hrest⟩ := ih (List.replicate k true ++ false :: r) S₃' A₄
        (some c) hbv (by simp [A₄, A₃, A₂]) (by simp [A₄, A₃]) (by simp [A₄, A₃, A₂, A₁, hA0] at hlen ⊢; omega)
      have hlenl : (List.replicate k true ++ false :: r).length = l.length := by simp [hl]
      refine ⟨k + 1 + k + 1 + 1 + n', A', ?_, ?_, ?_, ?_⟩
      · rw [hlenl] at hn'
        have hk : k ≤ l.length := by rw [hl]; simp
        nlinarith
      · rw [hA'0]; simp [A₄, hA0]
      · rw [hA'3]; simp [A₄, A₃, A₂, A₁]
      · have := ((((hz.trans ht).trans hr).trans hrn).trans hc).trans hrest
        have eS : Function.update S₃' tm₃.k₀
            (List.map (⇑ia₃.symm) (List.take j (A₄ 0)).reverse ++ S₃' tm₃.k₀) =
            Function.update S₃ tm₃.k₀
            (List.map (⇑ia₃.symm) (List.take (j + 1) (A 0)).reverse ++ S₃ tm₃.k₀) := by
          simp [S₃', A₄, A₃, A₂, A₁, hA0, List.take_succ_cons]
        rw [eS] at this
        exact this


theorem movew_loop (S₃ : (k : tm₃.K) → List (tm₃.Γ k)) : ∀ (u : List Bool)
    (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (A : Fin 4 → List Bool) (b : Option Bool),
    S₁ tm₁.k₁ = u.map oa₁.symm →
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 6), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (mid tm₁ tm₃ 7), (v₁, v₃, none),
        pack tm₁ tm₃ (Function.update S₁ tm₁.k₁ []) S₃ (Function.update A 3 (u.reverse ++ A 3))⟩
      (u.length + 1)
  | [], S₁, A, b, hS => by
      have h := step_movew_nil (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b S₁ S₃ A (by simpa using hS)
      have e1 : Function.update S₁ tm₁.k₁ [] = S₁ := by
        rw [show ([] : List (tm₁.Γ tm₁.k₁)) = S₁ tm₁.k₁ by simpa using hS.symm]
        exact Function.update_eq_self _ _
      simpa [e1] using h
  | c :: u, S₁, A, b, hS => by
      have h1 := step_movew_cons (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b S₁ S₃ A (oa₁.symm c)
        (u.map oa₁.symm) (by simpa using hS)
      have h2 := movew_loop S₃ u (Function.update S₁ tm₁.k₁ (u.map oa₁.symm))
        (Function.update A 3 (oa₁ (oa₁.symm c) :: A 3)) (some (oa₁ (oa₁.symm c))) (by simp)
      have h := h1.trans h2
      simp only [Function.update_idem, Function.update_self, Equiv.apply_symm_apply] at h
      have hl : 1 + (u.length + 1) = (c :: u).length + 1 := by simp; ring
      rw [hl] at h
      simpa using h

theorem emit_loop : ∀ (t : List Bool) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) (b : Option Bool), A 3 = t →
    Reach tm₁ tm₃ oa₁ ia₃ ⟨some (mid tm₁ tm₃ 7), (v₁, v₃, b), pack tm₁ tm₃ S₁ S₃ A⟩
      ⟨some (Sum.inr (Sum.inl tm₃.main)), (v₁, v₃, none),
        pack tm₁ tm₃ S₁ (Function.update S₃ tm₃.k₀
          ((doubledCode t.reverse).map ia₃.symm ++ S₃ tm₃.k₀)) (Function.update A 3 [])⟩
      (t.length + 1)
  | [], S₃, A, b, hA => by
      have h := step_emit_nil (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b S₁ S₃ A hA
      have e1 : Function.update A 3 [] = A := by rw [← hA]; exact Function.update_eq_self _ _
      simpa [e1, doubledCode] using h
  | c :: t, S₃, A, b, hA => by
      have h1 := step_emit_cons (oa₁ := oa₁) (ia₃ := ia₃) v₁ v₃ b S₁ S₃ A c t hA
      have h2 := emit_loop t (Function.update S₃ tm₃.k₀ (ia₃.symm true :: ia₃.symm c :: S₃ tm₃.k₀))
        (Function.update A 3 t) (some c) (by simp)
      have h := h1.trans h2
      simp only [Function.update_idem, Function.update_self] at h
      have hl : 1 + (t.length + 1) = (c :: t).length + 1 := by simp; ring
      rw [hl] at h
      have e : (doubledCode t.reverse).map ia₃.symm ++ ia₃.symm true :: ia₃.symm c :: S₃ tm₃.k₀
          = (doubledCode (c :: t).reverse).map ia₃.symm ++ S₃ tm₃.k₀ := by
        simp [doubledCode]
      rw [e] at h
      exact h

end Loops

section Lift

variable {tm₁ tm₃ : FinTM2} {oa₁ : tm₁.Γ tm₁.k₁ ≃ Bool} {ia₃ : tm₃.Γ tm₃.k₀ ≃ Bool}

theorem iterate_none' {α : Type*} (f : α → Option α) : ∀ m : ℕ,
    (flip bind f)^[m] (none : Option α) = none
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply]; exact iterate_none' f m

def cfg₁ (c : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) (v₃ : tm₃.σ) (b : Option Bool)
    (S₃ : (k : tm₃.K) → List (tm₃.Γ k)) (A : Fin 4 → List Bool) :
    TM2.Cfg (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) :=
  ⟨lab₁ tm₁ tm₃ c.l, (c.var, v₃, b), pack tm₁ tm₃ c.stk S₃ A⟩

def cfg₃ (c : TM2.Cfg tm₃.Γ tm₃.Λ tm₃.σ) (v₁ : tm₁.σ) (b : Option Bool)
    (S₁ : (k : tm₁.K) → List (tm₁.Γ k)) (A : Fin 4 → List Bool) :
    TM2.Cfg (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) :=
  ⟨lab₃ tm₁ tm₃ c.l, (v₁, c.var, b), pack tm₁ tm₃ S₁ c.stk A⟩

theorem iterate_cfg₁ (v₃ : tm₃.σ) (b : Option Bool) (S₃ : (k : tm₃.K) → List (tm₃.Γ k))
    (A : Fin 4 → List Bool) : ∀ (m : ℕ) (c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ),
      (flip bind tm₁.step)^[m] (some c) = some c' →
      Reach tm₁ tm₃ oa₁ ia₃ (cfg₁ c v₃ b S₃ A) (cfg₁ c' v₃ b S₃ A) m
  | 0, c, c', h => by
      simp only [Function.iterate_zero, id_eq] at h
      cases Option.some.inj h; exact Reach.refl _
  | m + 1, c, c', h => by
      rw [Function.iterate_succ_apply] at h
      rw [show (flip bind tm₁.step) (some c) = tm₁.step c from rfl] at h
      cases hstep : tm₁.step c with
      | none => rw [hstep, iterate_none'] at h; cases h
      | some d =>
          rw [hstep] at h
          have h1 : Reach tm₁ tm₃ oa₁ ia₃ (cfg₁ c v₃ b S₃ A) (cfg₁ d v₃ b S₃ A) 1 := by
            apply Reach.single
            obtain ⟨l, v, S⟩ := c
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hstep
            | some l =>
                have hh : d = TM2.stepAux (tm₁.m l) v S := (Option.some.inj hstep).symm
                subst hh
                simp only [cfg₁, lab₁, TM2.step, prog, stepAux_tr₁]
          have := h1.trans (iterate_cfg₁ v₃ b S₃ A m d c' h)
          rwa [add_comm] at this

theorem iterate_cfg₃ (v₁ : tm₁.σ) (b : Option Bool) (S₁ : (k : tm₁.K) → List (tm₁.Γ k))
    (A : Fin 4 → List Bool) : ∀ (m : ℕ) (c c' : TM2.Cfg tm₃.Γ tm₃.Λ tm₃.σ),
      (flip bind tm₃.step)^[m] (some c) = some c' →
      Reach tm₁ tm₃ oa₁ ia₃ (cfg₃ c v₁ b S₁ A) (cfg₃ c' v₁ b S₁ A) m
  | 0, c, c', h => by
      simp only [Function.iterate_zero, id_eq] at h
      cases Option.some.inj h; exact Reach.refl _
  | m + 1, c, c', h => by
      rw [Function.iterate_succ_apply] at h
      rw [show (flip bind tm₃.step) (some c) = tm₃.step c from rfl] at h
      cases hstep : tm₃.step c with
      | none => rw [hstep, iterate_none'] at h; cases h
      | some d =>
          rw [hstep] at h
          have h1 : Reach tm₁ tm₃ oa₁ ia₃ (cfg₃ c v₁ b S₁ A) (cfg₃ d v₁ b S₁ A) 1 := by
            apply Reach.single
            obtain ⟨l, v, S⟩ := c
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hstep
            | some l =>
                have hh : d = TM2.stepAux (tm₃.m l) v S := (Option.some.inj hstep).symm
                subst hh
                simp only [cfg₃, lab₃, TM2.step, prog, stepAux_tr₃]
          have := h1.trans (iterate_cfg₃ v₁ b S₁ A m d c' h)
          rwa [add_comm] at this

end Lift

section Coin

variable {tm₁ tm₃ : FinTM2}

abbrev coinK : Key tm₁ tm₃ := Sum.inr (Sum.inr 0)

def NoCoin : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) → Prop
  | .push k _ q => k ≠ coinK ∧ NoCoin q
  | .peek _ _ q => NoCoin q
  | .pop k _ q => k ≠ coinK ∧ NoCoin q
  | .load _ q => NoCoin q
  | .branch _ q r => NoCoin q ∧ NoCoin r
  | .goto _ => True
  | .halt => True

def CoinOK : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃) → Prop
  | .push k _ q => k ≠ coinK ∧ CoinOK q
  | .peek _ _ q => CoinOK q
  | .pop k _ q => (k = coinK → NoCoin q) ∧ (k ≠ coinK → CoinOK q)
  | .load _ q => CoinOK q
  | .branch _ q r => CoinOK q ∧ CoinOK r
  | .goto _ => True
  | .halt => True

theorem noCoin_stepAux : ∀ (q : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃))
    (v : Sta tm₁ tm₃) (S : (k : Key tm₁ tm₃) → List (Gam tm₁ tm₃ k)), NoCoin q →
    (TM2.stepAux q v S).stk coinK = S coinK
  | .push k f q, v, S, h => by
      simp only [TM2.stepAux]
      rw [noCoin_stepAux q _ _ h.2, Function.update_of_ne (Ne.symm h.1)]
  | .peek k f q, v, S, h => by simp only [TM2.stepAux]; exact noCoin_stepAux q _ _ h
  | .pop k f q, v, S, h => by
      simp only [TM2.stepAux]
      rw [noCoin_stepAux q _ _ h.2, Function.update_of_ne (Ne.symm h.1)]
  | .load f q, v, S, h => by simp only [TM2.stepAux]; exact noCoin_stepAux q _ _ h
  | .branch f q r, v, S, h => by
      simp only [TM2.stepAux]
      cases f v
      · exact noCoin_stepAux r _ _ h.2
      · exact noCoin_stepAux q _ _ h.1
  | .goto f, v, S, _ => rfl
  | .halt, v, S, _ => rfl

theorem coinOK_stepAux : ∀ (q : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃))
    (v : Sta tm₁ tm₃) (S : (k : Key tm₁ tm₃) → List (Gam tm₁ tm₃ k)), CoinOK q →
    (S coinK).length ≤ ((TM2.stepAux q v S).stk coinK).length + 1
  | .push k f q, v, S, h => by
      simp only [TM2.stepAux]
      have := coinOK_stepAux q (v) (Function.update S k (f v :: S k)) h.2
      rwa [Function.update_of_ne (Ne.symm h.1)] at this
  | .peek k f q, v, S, h => by simp only [TM2.stepAux]; exact coinOK_stepAux q _ _ h
  | .pop k f q, v, S, h => by
      simp only [TM2.stepAux]
      by_cases hk : k = coinK
      · subst hk
        rw [noCoin_stepAux q _ _ (h.1 rfl), Function.update_self, List.length_tail]
        omega
      · have := coinOK_stepAux q (f v (S k).head?) (Function.update S k (S k).tail) (h.2 hk)
        rwa [Function.update_of_ne (Ne.symm hk)] at this
  | .load f q, v, S, h => by simp only [TM2.stepAux]; exact coinOK_stepAux q _ _ h
  | .branch f q r, v, S, h => by
      simp only [TM2.stepAux]
      cases f v
      · exact coinOK_stepAux r _ _ h.2
      · exact coinOK_stepAux q _ _ h.1
  | .goto f, v, S, _ => by simp [TM2.stepAux]
  | .halt, v, S, _ => by simp [TM2.stepAux]

theorem noCoin_coinOK : ∀ (q : TM2.Stmt (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)),
    NoCoin q → CoinOK q
  | .push k f q, h => ⟨h.1, noCoin_coinOK q h.2⟩
  | .peek k f q, h => noCoin_coinOK q h
  | .pop k f q, h => ⟨fun hk => absurd hk h.1, fun _ => noCoin_coinOK q h.2⟩
  | .load f q, h => noCoin_coinOK q h
  | .branch f q r, h => ⟨noCoin_coinOK q h.1, noCoin_coinOK r h.2⟩
  | .goto f, _ => trivial
  | .halt, _ => trivial

theorem noCoin_tr₁ : ∀ q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ, NoCoin (tr₁ tm₁ tm₃ q)
  | .push k f q => ⟨by simp, noCoin_tr₁ q⟩
  | .peek k f q => noCoin_tr₁ q
  | .pop k f q => ⟨by simp, noCoin_tr₁ q⟩
  | .load f q => noCoin_tr₁ q
  | .branch f q r => ⟨noCoin_tr₁ q, noCoin_tr₁ r⟩
  | .goto f => trivial
  | .halt => trivial

theorem noCoin_tr₃ : ∀ q : TM2.Stmt tm₃.Γ tm₃.Λ tm₃.σ, NoCoin (tr₃ tm₁ tm₃ q)
  | .push k f q => ⟨by simp, noCoin_tr₃ q⟩
  | .peek k f q => noCoin_tr₃ q
  | .pop k f q => ⟨by simp, noCoin_tr₃ q⟩
  | .load f q => noCoin_tr₃ q
  | .branch f q r => ⟨noCoin_tr₃ q, noCoin_tr₃ r⟩
  | .goto f => trivial
  | .halt => trivial

theorem coinOK_prog (oa₁ : tm₁.Γ tm₁.k₁ ≃ Bool) (ia₃ : tm₃.Γ tm₃.k₀ ≃ Bool) :
    ∀ L : Lab tm₁ tm₃, CoinOK (prog tm₁ tm₃ oa₁ ia₃ L)
  | .inl l => noCoin_coinOK _ (noCoin_tr₁ _)
  | .inr (.inl l) => noCoin_coinOK _ (noCoin_tr₃ _)
  | .inr (.inr j) => by
      fin_cases j <;> simp [prog, midProg, CoinOK, NoCoin]

end Coin

section Machine

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (tm₁ tm₃ : FinTM2) (oa₁ : tm₁.Γ tm₁.k₁ ≃ Bool) (ia₃ : tm₃.Γ tm₃.k₀ ≃ Bool)

def bridgeTM : FinTM2 where
  K := Key tm₁ tm₃
  k₀ := Sum.inl tm₁.k₀
  k₁ := Sum.inr (Sum.inl tm₃.k₁)
  Γ := Gam tm₁ tm₃
  Λ := Lab tm₁ tm₃
  main := Sum.inl tm₁.main
  σ := Sta tm₁ tm₃
  initialState := (tm₁.initialState, tm₃.initialState, none)
  m := prog tm₁ tm₃ oa₁ ia₃

def bridgeCM (ia₁ : tm₁.Γ tm₁.k₀ ≃ Bool) (oa₃ : tm₃.Γ tm₃.k₁ ≃ Bool)
    (h₁ : ∀ k, Finite (tm₁.Γ k)) (h₃ : ∀ k, Finite (tm₃.Γ k)) : CoinMachine where
  tm := bridgeTM tm₁ tm₃ oa₁ ia₃
  finiteAlphabet := fun k => match k with
    | .inl a => h₁ a
    | .inr (.inl b) => h₃ b
    | .inr (.inr _) => (inferInstance : Finite Bool)
  inputAlphabet := ia₁
  outputAlphabet := oa₃
  kCoin := Sum.inr (Sum.inr 0)
  coin_ne_input := by simp [bridgeTM]
  coin_ne_output := by simp [bridgeTM]
  coinAlphabet := Equiv.refl Bool

end Machine

section Run

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

theorem bval_bits (n : ℕ) : bval n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bval]
  | bit b n h ih =>
      rw [Nat.bits_append_bit _ _ h]
      simp [bval, ih, Nat.bit_val]; ring

theorem bits_len_le (n : ℕ) : n.bits.length ≤ n := by
  rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem initList_stk_eq (tm : FinTM2) (l : List (tm.Γ tm.k₀)) :
    (initList tm l).stk = Function.update (fun k => ([] : List (tm.Γ k))) tm.k₀ l := by
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp [initList]
  · simp [initList, Function.update, h]

theorem haltList_stk_eq (tm : FinTM2) (l : List (tm.Γ tm.k₁)) :
    (haltList tm l).stk = Function.update (fun k => ([] : List (tm.Γ k))) tm.k₁ l := by
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp [haltList]
  · simp [haltList, Function.update, h]

variable {tm₁ tm₃ : FinTM2} {oa₁ : tm₁.Γ tm₁.k₁ ≃ Bool} {ia₃ : tm₃.Γ tm₃.k₀ ≃ Bool}
  {ia₁ : tm₁.Γ tm₁.k₀ ≃ Bool} {oa₃ : tm₃.Γ tm₃.k₁ ≃ Bool}
  {h₁ : ∀ k, Finite (tm₁.Γ k)} {h₃ : ∀ k, Finite (tm₃.Γ k)}

theorem initCfg_eq (w tape : List Bool) :
    (bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).initCfg w tape =
      cfg₁ (initList tm₁ (w.map ia₁.symm)) tm₃.initialState none (fun _ => [])
        (Function.update (fun _ => []) 0 tape) := by
  simp only [CoinMachine.initCfg, cfg₁, initList_stk_eq]
  congr 1
  funext k
  rcases k with a | (b | j)
  · by_cases ha : a = tm₁.k₀
    · subst ha; simp [bridgeCM, bridgeTM, pack]
      constructor <;> intro _ <;> rfl
    · simp [bridgeCM, bridgeTM, pack, ha, Function.update]
  · simp [bridgeCM, bridgeTM, pack]
  · by_cases hj : j = 0
    · subst hj; simp [bridgeCM, bridgeTM, pack]
      exact List.map_id _
    · simp [bridgeCM, bridgeTM, pack, hj, Function.update]

theorem cfgAt_eq_reach (w tape : List Bool) (s : ℕ)
    (c : TM2.Cfg (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃))
    (h : Reach tm₁ tm₃ oa₁ ia₃ ((bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).initCfg w tape) c s) :
    (bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).cfgAt w tape s = some c := h

theorem coin_usage (w tape : List Bool) : ∀ (s : ℕ) (c : (bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).tm.Cfg),
    (bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).cfgAt w tape s = some c →
    tape.length ≤ (c.stk (bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).kCoin).length + s
  | 0, c, h => by
      simp only [CoinMachine.cfgAt, Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h
      simp [CoinMachine.initCfg, bridgeCM, bridgeTM]
  | s + 1, c, h => by
      simp only [CoinMachine.cfgAt, Function.iterate_succ_apply'] at h
      cases hs : (fun o => o.bind (bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).tm.step)^[s]
          (some ((bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).initCfg w tape)) with
      | none => rw [hs] at h; simp [Option.bind] at h
      | some d =>
          rw [hs] at h
          have ih := coin_usage w tape s d hs
          obtain ⟨l, v, S⟩ := d
          cases l with
          | none => simp [Option.bind, FinTM2.step, TM2.step] at h
          | some L =>
              have h' : c = TM2.stepAux ((bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).tm.m L) v S :=
                (Option.some.inj h).symm
              subst h'
              have := coinOK_stepAux (tm₁ := tm₁) (tm₃ := tm₃) _ v S (coinOK_prog oa₁ ia₃ L)
              simp only [bridgeCM] at ih ⊢
              change tape.length ≤ (S coinK).length + s at ih
              change tape.length ≤ ((TM2.stepAux (prog tm₁ tm₃ oa₁ ia₃ L) v S).stk coinK).length + (s + 1)
              have key : (S coinK).length ≤
                  ((TM2.stepAux (prog tm₁ tm₃ oa₁ ia₃ L) v S).stk coinK).length + 1 := this
              omega


theorem main_run (w tape : List Bool) (b : ℕ) (hb : b ≤ tape.length) (s₁ : ℕ)
    (hr₁ : (flip bind tm₁.step)^[s₁] (some (initList tm₁ (w.map ia₁.symm))) =
      some (haltList tm₁ ((bridgeCountCode b ++ w).map oa₁.symm)))
    (s₃ : ℕ) (out : List (tm₃.Γ tm₃.k₁))
    (hr₃ : (flip bind tm₃.step)^[s₃] (some (initList tm₃ ((bridgeInput w (tape.take b)).map ia₃.symm))) =
      some (haltList tm₃ out)) :
    ∃ s c, s ≤ s₁ + (2 * b + 1) + (b + 1) * (2 * b + 3) + 1 + (w.length + 1) + (w.length + 1) + s₃ ∧
      (bridgeCM tm₁ tm₃ oa₁ ia₃ ia₁ oa₃ h₁ h₃).cfgAt w tape s = some c ∧ c.l = none ∧
      c.stk (Sum.inr (Sum.inl tm₃.k₁)) = out := by
  set E : (k : tm₃.K) → List (tm₃.Γ k) := fun _ => [] with hE
  set A₀ : Fin 4 → List Bool := Function.update (fun _ => []) 0 tape with hA₀
  -- phase 1
  have P1 := iterate_cfg₁ (oa₁ := oa₁) (ia₃ := ia₃) tm₃.initialState none E A₀ s₁ _ _ hr₁
  set H₁ := (haltList tm₁ ((bridgeCountCode b ++ w).map oa₁.symm)).stk with hH₁
  have e1 : cfg₁ (haltList tm₁ ((bridgeCountCode b ++ w).map oa₁.symm)) tm₃.initialState none E A₀
      = ⟨some (mid tm₁ tm₃ 0), (tm₁.initialState, tm₃.initialState, none), pack tm₁ tm₃ H₁ E A₀⟩ := rfl
  rw [e1] at P1
  -- parse
  set ds := (Nat.bits b).reverse with hds
  have P2 := parse_loop (oa₁ := oa₁) (ia₃ := ia₃) tm₁.initialState tm₃.initialState w E ds H₁ A₀ none
    (by simp [H₁, haltList_stk_eq, bridgeCountCode, ds])
  set S₁₂ := Function.update H₁ tm₁.k₁ (w.map oa₁.symm) with hS₁₂
  set A₁ := Function.update A₀ 1 (ds.reverse ++ A₀ 1) with hA₁
  -- decrement loop
  obtain ⟨n, A', hn, hA'0, hA'3, P3⟩ := dec_loop (oa₁ := oa₁) (ia₃ := ia₃) tm₁.initialState
    tm₃.initialState S₁₂ b (Nat.bits b) E A₁ (some false) (bval_bits b)
    (by simp [A₁, A₀, ds]) (by simp [A₁, A₀]) (by simp [A₁, A₀]; exact hb)
  set E₃ := Function.update E tm₃.k₀ ((((A₁ 0).take b).reverse.map ia₃.symm) ++ E tm₃.k₀) with hE₃
  -- separator
  have P4 := step_sep (oa₁ := oa₁) (ia₃ := ia₃) tm₁.initialState tm₃.initialState none S₁₂ E₃ A'
  set E₄ := Function.update E₃ tm₃.k₀ (ia₃.symm false :: E₃ tm₃.k₀) with hE₄
  -- move the word
  have P5 := movew_loop (oa₁ := oa₁) (ia₃ := ia₃) tm₁.initialState tm₃.initialState E₄ w S₁₂ A' none
    (by simp [S₁₂])
  set S₁₃ := Function.update S₁₂ tm₁.k₁ [] with hS₁₃
  set Amv := Function.update A' 3 (w.reverse ++ A' 3) with hAmv
  -- emit
  have P6 := emit_loop (oa₁ := oa₁) (ia₃ := ia₃) tm₁.initialState tm₃.initialState S₁₃ w.reverse E₄ Amv
    none (by simp [Amv, hA'3, A₁, A₀])
  set Aem := Function.update Amv 3 [] with hAem
  have e6 : (⟨some (Sum.inr (Sum.inl tm₃.main)), (tm₁.initialState, tm₃.initialState, none),
      pack tm₁ tm₃ S₁₃ (Function.update E₄ tm₃.k₀
        ((doubledCode w.reverse.reverse).map ia₃.symm ++ E₄ tm₃.k₀)) Aem⟩ :
        TM2.Cfg (Gam tm₁ tm₃) (Lab tm₁ tm₃) (Sta tm₁ tm₃)) =
      cfg₃ (initList tm₃ ((bridgeInput w (tape.take b)).map ia₃.symm)) tm₁.initialState none S₁₃ Aem := by
    simp only [cfg₃]
    congr 2
    rw [initList_stk_eq]
    simp only [E₄, E₃, E, Function.update_idem, Function.update_self, A₁, A₀]
    congr 1
    simp [bridgeInput, doubledCode]
  rw [e6] at P6
  -- phase 3
  have P7 := iterate_cfg₃ (oa₁ := oa₁) (ia₃ := ia₃) tm₁.initialState none S₁₃ Aem s₃ _ _ hr₃
  have P := (((((P1.trans P2).trans P3).trans P4).trans P5).trans P6).trans P7
  rw [← initCfg_eq (h₁ := h₁) (h₃ := h₃) (ia₁ := ia₁) (oa₃ := oa₃)] at P
  refine ⟨_, _, ?_, cfgAt_eq_reach w tape _ _ P, rfl, ?_⟩
  · have hds : ds.length ≤ b := by simp [ds]; exact bits_len_le b
    simp only [List.length_reverse]
    have := Nat.mul_le_mul (le_refl (b + 1)) (show 2 * (Nat.bits b).length + 3 ≤ 2 * b + 3 by
      have := bits_len_le b; omega)
    omega
  · simp [cfg₃, lab₃, haltList_stk_eq]; rfl

end Run

end HypergraphUnreliability.FPRAS.BridgeC

namespace HypergraphUnreliability.FPRAS.BridgeC

theorem poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end HypergraphUnreliability.FPRAS.BridgeC

open HypergraphUnreliability.FPRAS HypergraphUnreliability.FPRAS.BridgeC in
theorem solution (B : List Bool → ℕ) (F : List Bool → List Bool)
    (h1 : Turing.MultiTapeTM.ComputableInPolyTime (fun w => bridgeCountCode (B w) ++ w)
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool)))
    (h3 : Turing.MultiTapeTM.ComputableInPolyTime F
      (Function.Embedding.refl (List Bool)) (Function.Embedding.refl (List Bool))) :
    ∃ (M : CoinMachine) (p : Polynomial ℕ), ∀ (w tape : List Bool), B w ≤ tape.length →
      M.RunsWithin w tape (p.eval (w.length + B w)) (F (bridgeInput w (tape.take (B w)))) := by
  obtain ⟨c₁, hf₁⟩ := finite_tm2_of_polyTime h1
  obtain ⟨c₃, hf₃⟩ := finite_tm2_of_polyTime h3
  refine ⟨bridgeCM c₁.tm c₃.tm c₁.outputAlphabet c₃.inputAlphabet c₁.inputAlphabet
    c₃.outputAlphabet hf₁ hf₃,
    c₁.time + c₃.time.comp (Polynomial.C 2 * Polynomial.X + 1) +
      (Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) +
      Polynomial.C 4 * Polynomial.X + Polynomial.C 4, ?_⟩
  intro w tape hB
  set v := bridgeInput w (tape.take (B w)) with hv
  have o₁ := c₁.outputsFun w
  have o₃ := c₃.outputsFun v
  have e₁ := o₁.evals_in_steps
  have l₁ := o₁.steps_le_m
  have e₃ := o₃.evals_in_steps
  have l₃ := o₃.steps_le_m
  simp only [Function.Embedding.refl_apply, Equiv.invFun_as_coe, Option.map_some] at e₁ l₁ e₃ l₃
  obtain ⟨s, c, hs, hc, hl, hout⟩ := main_run (h₁ := hf₁) (h₃ := hf₃) w tape (B w) hB
    o₁.steps e₁ o₃.steps _ e₃
  have hvlen : v.length = 2 * w.length + 1 + B w := by
    simp [hv, bridgeInput, doubledCode, List.length_flatMap, hB]; ring
  have hbound : s ≤ (c₁.time + c₃.time.comp (Polynomial.C 2 * Polynomial.X + 1) +
      (Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) +
      Polynomial.C 4 * Polynomial.X + Polynomial.C 4).eval (w.length + B w) := by
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have m1 := poly_eval_mono c₁.time (show w.length ≤ w.length + B w by omega)
    have m3 := poly_eval_mono c₃.time (show v.length ≤ 2 * (w.length + B w) + 1 by omega)
    have mm : (B w + 1) * (2 * B w + 3) ≤ (w.length + B w + 1) * (2 * (w.length + B w) + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨s, c, hbound, hc, hl, ?_, ?_⟩
  · show (c.stk (Sum.inr (Sum.inl c₃.tm.k₁))).map c₃.outputAlphabet = F v
    rw [hout]; simp
  · intro s' hs' c' hc'
    have := coin_usage w tape s' c' hc'
    omega
