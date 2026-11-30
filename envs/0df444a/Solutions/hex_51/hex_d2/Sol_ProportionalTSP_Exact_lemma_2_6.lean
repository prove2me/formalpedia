-- Prove2me | solution 1 for ProportionalTSP.Exact.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:32:03.289169+00:00
-- url     : https://prove2.me/submissions/6ffdfcc9-7fe7-4464-8b2e-9c3d260cfe77

import Definitions.hex_fd.hex_a9.Def_ProportionalTSP_Exact_RAM
import Definitions.hex_50.hex_63.Def_ProportionalTSP_Exact_Symbolic
section
namespace PTSP
open ProportionalTSP.Exact
def arrAddr (A i : ℕ) : ℕ := 1024 + 64 * i + A
structure HState where
  nat : ℕ → ℕ
  reg : ℕ → ℝ
  wt : ℕ → ℕ
  out : List ℕ
  clk : ℕ
structure Ctx where
  I : RAM.Input ℝ
  M : ℕ
  W : ℕ
namespace HState
def setN (σ : HState) (x v : ℕ) : HState := { σ with nat := Function.update σ.nat x v }
def setR (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : HState :=
  { σ with reg := Function.update σ.reg x v, wt := Function.update σ.wt x w }
def tick (σ : HState) : HState := { σ with clk := σ.clk + 1 }
def arr (σ : HState) (A i : ℕ) : ℕ := σ.nat (arrAddr A i)
def init : HState := ⟨fun _ => 0, fun _ => 0, fun _ => 0, [], 0⟩
end HState
inductive Cond where
  | nle (a b : ℕ)
  | nlt (a b : ℕ)
  | rle (a b : ℕ)
  | rlt (a b : ℕ)
namespace Cond
def eval : Cond → HState → Prop
  | nle a b, σ => σ.nat a ≤ σ.nat b
  | nlt a b, σ => σ.nat a < σ.nat b
  | rle a b, σ => σ.reg a ≤ σ.reg b
  | rlt a b, σ => σ.reg a < σ.reg b
def wf : Cond → Prop
  | nle a b | nlt a b | rle a b | rlt a b => a < 1000 ∧ b < 1000
noncomputable instance (c : Cond) (σ : HState) : Decidable (c.eval σ) := by
  cases c <;> simp only [eval] <;> infer_instance
end Cond
inductive Stmt where
  | skip
  | nconst (x v : ℕ)
  | nadd (x y z : ℕ)
  | naddi (x y c : ℕ)   
  | nsub (x y z : ℕ)    
  | nsubi (x y c : ℕ)   
  | nhalf (x y : ℕ)
  | ncopy (x y : ℕ)
  | nget (x A i : ℕ)    
  | nset (A i y : ℕ)    
  | nin (x i : ℕ)       
  | rzero (x : ℕ)
  | radd (x y z : ℕ)
  | rcopy (x y : ℕ)
  | rin (x i : ℕ)       
  | emit (x : ℕ)
  | seq (s t : Stmt)
  | ite (c : Cond) (s t : Stmt)
  | loop (c : Cond) (s : Stmt)
open HState
inductive Exec (ctx : Ctx) : Stmt → HState → HState → Prop
  | skip (σ) : Exec ctx .skip σ σ
  | nconst (σ x v) (hx : x < 1000) (hv : v ≤ ctx.M) :
      Exec ctx (.nconst x v) σ (σ.setN x v).tick
  | nadd (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
      (hb : σ.nat y + σ.nat z ≤ ctx.M) :
      Exec ctx (.nadd x y z) σ (σ.setN x (σ.nat y + σ.nat z)).tick
  | naddi (σ x y c) (hx : x < 1000) (hy : y < 1000) (hb : σ.nat y + c ≤ ctx.M) :
      Exec ctx (.naddi x y c) σ (σ.setN x (σ.nat y + c)).tick
  | nsub (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000) :
      Exec ctx (.nsub x y z) σ (σ.setN x (σ.nat y - σ.nat z)).tick
  | nsubi (σ x y c) (hx : x < 1000) (hy : y < 1000) (hc : c ≤ ctx.M) :
      Exec ctx (.nsubi x y c) σ (σ.setN x (σ.nat y - c)).tick
  | nhalf (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.nhalf x y) σ (σ.setN x (σ.nat y / 2)).tick
  | ncopy (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.ncopy x y) σ (σ.setN x (σ.nat y)).tick
  | nget (σ x A i) (hx : x < 1000) (hA : A < 64) (hi : i < 1000) :
      Exec ctx (.nget x A i) σ (σ.setN x (σ.arr A (σ.nat i))).tick
  | nset (σ A i y) (hA : A < 64) (hi : i < 1000) (hy : y < 1000) :
      Exec ctx (.nset A i y) σ (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick
  | nin (σ x i) (hx : x < 1000) (hi : i < 1000)
      (hb : ctx.I.naturals.getD (σ.nat i) 0 ≤ ctx.M) :
      Exec ctx (.nin x i) σ (σ.setN x (ctx.I.naturals.getD (σ.nat i) 0)).tick
  | rzero (σ x) (hx : x < 1000) : Exec ctx (.rzero x) σ (σ.setR x 0 0).tick
  | radd (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
      (hb : σ.wt y + σ.wt z ≤ ctx.W) :
      Exec ctx (.radd x y z) σ (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick
  | rcopy (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.rcopy x y) σ (σ.setR x (σ.reg y) (σ.wt y)).tick
  | rin (σ x i) (hx : x < 1000) (hi : i < 1000) (hW : 1 ≤ ctx.W) :
      Exec ctx (.rin x i) σ (σ.setR x (ctx.I.values.getD (σ.nat i) 0) 1).tick
  | emit (σ x) (hx : x < 1000) :
      Exec ctx (.emit x) σ { σ.tick with out := σ.nat x :: σ.out }
  | seq (σ σ₁ σ₂ s t) : Exec ctx s σ σ₁ → Exec ctx t σ₁ σ₂ → Exec ctx (.seq s t) σ σ₂
  | iteT (σ σ' c s t) (hc : c.wf) (h : c.eval σ) :
      Exec ctx s σ.tick σ' → Exec ctx (.ite c s t) σ σ'
  | iteF (σ σ' c s t) (hc : c.wf) (h : ¬ c.eval σ) :
      Exec ctx t σ.tick σ' → Exec ctx (.ite c s t) σ σ'
  | loopT (σ σ₁ σ₂ c s) (hc : c.wf) (h : c.eval σ) :
      Exec ctx s σ.tick σ₁ → Exec ctx (.loop c s) σ₁ σ₂ → Exec ctx (.loop c s) σ σ₂
  | loopF (σ c s) (hc : c.wf) (h : ¬ c.eval σ) : Exec ctx (.loop c s) σ σ.tick
def HT (ctx : Ctx) (P : HState → Prop) (s : Stmt) (Q : HState → Prop) : Prop :=
  ∀ σ, P σ → ∃ σ', Exec ctx s σ σ' ∧ Q σ'
section rules
variable {ctx : Ctx}
theorem Exec.det {s : Stmt} {σ σ₁ σ₂ : HState} (h₁ : Exec ctx s σ σ₁) (h₂ : Exec ctx s σ σ₂) :
    σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | seq σ σ₁ σ₂' s t _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq _ τ₁ _ _ _ a b => cases ih₁ a; exact ih₂ b
  | iteT σ σ' c s t hc h _ ih =>
    cases h₂ with
    | iteT _ _ _ _ _ _ _ a => exact ih a
    | iteF _ _ _ _ _ _ h' _ => exact absurd h h'
  | iteF σ σ' c s t hc h _ ih =>
    cases h₂ with
    | iteT _ _ _ _ _ _ h' _ => exact absurd h' h
    | iteF _ _ _ _ _ _ _ a => exact ih a
  | loopT σ σ₁ σ₂' c s hc h _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopT _ τ₁ _ _ _ _ _ a b => cases ih₁ a; exact ih₂ b
    | loopF _ _ _ _ h' => exact absurd h h'
  | loopF σ c s hc h =>
    cases h₂ with
    | loopT _ _ _ _ _ _ h' _ _ => exact absurd h' h
    | loopF => rfl
  | _ => cases h₂; rfl
theorem HT.conseq {P P' Q Q' : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hp : ∀ σ, P' σ → P σ) (hq : ∀ σ, Q σ → Q' σ) : HT ctx P' s Q' := by
  intro σ hσ
  obtain ⟨σ', h1, h2⟩ := h σ (hp σ hσ)
  exact ⟨σ', h1, hq σ' h2⟩
theorem HT.pre {P P' Q : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hp : ∀ σ, P' σ → P σ) : HT ctx P' s Q := h.conseq hp (fun _ h => h)
theorem HT.post {P Q Q' : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hq : ∀ σ, Q σ → Q' σ) : HT ctx P s Q' := h.conseq (fun _ h => h) hq
theorem HT.seq {P Q R : HState → Prop} {s t : Stmt} (h₁ : HT ctx P s Q) (h₂ : HT ctx Q t R) :
    HT ctx P (.seq s t) R := by
  intro σ hσ
  obtain ⟨σ₁, e₁, q₁⟩ := h₁ σ hσ
  obtain ⟨σ₂, e₂, q₂⟩ := h₂ σ₁ q₁
  exact ⟨σ₂, .seq _ _ _ _ _ e₁ e₂, q₂⟩
theorem HT.skip {P : HState → Prop} : HT ctx P .skip P := fun σ h => ⟨σ, .skip σ, h⟩
theorem HT.ite {P Q : HState → Prop} {c : Cond} {s t : Stmt} (hc : c.wf)
    (h₁ : HT ctx (fun σ => ∃ τ, P τ ∧ c.eval τ ∧ σ = τ.tick) s Q)
    (h₂ : HT ctx (fun σ => ∃ τ, P τ ∧ ¬ c.eval τ ∧ σ = τ.tick) t Q) :
    HT ctx P (.ite c s t) Q := by
  intro σ hσ
  by_cases hce : c.eval σ
  · obtain ⟨σ', e, q⟩ := h₁ σ.tick ⟨σ, hσ, hce, rfl⟩
    exact ⟨σ', .iteT _ _ _ _ _ hc hce e, q⟩
  · obtain ⟨σ', e, q⟩ := h₂ σ.tick ⟨σ, hσ, hce, rfl⟩
    exact ⟨σ', .iteF _ _ _ _ _ hc hce e, q⟩
theorem HT.loop {Inv : HState → Prop} {c : Cond} {s : Stmt} (V : HState → ℕ) (hc : c.wf)
    (hbody : ∀ τ, Inv τ → c.eval τ →
      HT ctx (fun σ => σ = τ.tick) s (fun σ => Inv σ ∧ V σ < V τ)) :
    HT ctx Inv (.loop c s) (fun σ => ∃ τ, Inv τ ∧ ¬ c.eval τ ∧ σ = τ.tick) := by
  intro σ hσ
  induction hV : V σ using Nat.strong_induction_on generalizing σ with
  | _ v ih =>
    by_cases hce : c.eval σ
    · obtain ⟨σ₁, e₁, i₁, d₁⟩ := hbody σ hσ hce σ.tick rfl
      obtain ⟨σ₂, e₂, q₂⟩ := ih (V σ₁) (hV ▸ d₁) σ₁ i₁ rfl
      exact ⟨σ₂, .loopT _ _ _ _ _ hc hce e₁ e₂, q₂⟩
    · exact ⟨σ.tick, .loopF _ _ _ hc hce, σ, hσ, hce, rfl⟩
theorem HT.nconst {Q : HState → Prop} {x v : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ v ≤ ctx.M ∧ Q (σ.setN x v).tick) (.nconst x v) Q :=
  fun σ ⟨hx, hv, hq⟩ => ⟨_, .nconst σ x v hx hv, hq⟩
theorem HT.nadd {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧ σ.nat y + σ.nat z ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y + σ.nat z)).tick) (.nadd x y z) Q :=
  fun σ ⟨hx, hy, hz, hb, hq⟩ => ⟨_, .nadd σ x y z hx hy hz hb, hq⟩
theorem HT.naddi {Q : HState → Prop} {x y c : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ σ.nat y + c ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y + c)).tick) (.naddi x y c) Q :=
  fun σ ⟨hx, hy, hb, hq⟩ => ⟨_, .naddi σ x y c hx hy hb, hq⟩
theorem HT.nsub {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧
      Q (σ.setN x (σ.nat y - σ.nat z)).tick) (.nsub x y z) Q :=
  fun σ ⟨hx, hy, hz, hq⟩ => ⟨_, .nsub σ x y z hx hy hz, hq⟩
theorem HT.nsubi {Q : HState → Prop} {x y c : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ c ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y - c)).tick) (.nsubi x y c) Q :=
  fun σ ⟨hx, hy, hc, hq⟩ => ⟨_, .nsubi σ x y c hx hy hc, hq⟩
theorem HT.nhalf {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setN x (σ.nat y / 2)).tick) (.nhalf x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .nhalf σ x y hx hy, hq⟩
theorem HT.ncopy {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setN x (σ.nat y)).tick) (.ncopy x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .ncopy σ x y hx hy, hq⟩
theorem HT.nget {Q : HState → Prop} {x A i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ A < 64 ∧ i < 1000 ∧
      Q (σ.setN x (σ.arr A (σ.nat i))).tick) (.nget x A i) Q :=
  fun σ ⟨hx, hA, hi, hq⟩ => ⟨_, .nget σ x A i hx hA hi, hq⟩
theorem HT.nset {Q : HState → Prop} {A i y : ℕ} :
    HT ctx (fun σ => A < 64 ∧ i < 1000 ∧ y < 1000 ∧
      Q (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick) (.nset A i y) Q :=
  fun σ ⟨hA, hi, hy, hq⟩ => ⟨_, .nset σ A i y hA hi hy, hq⟩
theorem HT.nin {Q : HState → Prop} {x i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ i < 1000 ∧ ctx.I.naturals.getD (σ.nat i) 0 ≤ ctx.M ∧
      Q (σ.setN x (ctx.I.naturals.getD (σ.nat i) 0)).tick) (.nin x i) Q :=
  fun σ ⟨hx, hi, hb, hq⟩ => ⟨_, .nin σ x i hx hi hb, hq⟩
theorem HT.rzero {Q : HState → Prop} {x : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ Q (σ.setR x 0 0).tick) (.rzero x) Q :=
  fun σ ⟨hx, hq⟩ => ⟨_, .rzero σ x hx, hq⟩
theorem HT.radd {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧ σ.wt y + σ.wt z ≤ ctx.W ∧
      Q (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick) (.radd x y z) Q :=
  fun σ ⟨hx, hy, hz, hb, hq⟩ => ⟨_, .radd σ x y z hx hy hz hb, hq⟩
theorem HT.rcopy {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setR x (σ.reg y) (σ.wt y)).tick) (.rcopy x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .rcopy σ x y hx hy, hq⟩
theorem HT.rin {Q : HState → Prop} {x i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ i < 1000 ∧ 1 ≤ ctx.W ∧
      Q (σ.setR x (ctx.I.values.getD (σ.nat i) 0) 1).tick) (.rin x i) Q :=
  fun σ ⟨hx, hi, hW, hq⟩ => ⟨_, .rin σ x i hx hi hW, hq⟩
theorem HT.emit {Q : HState → Prop} {x : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ Q { σ.tick with out := σ.nat x :: σ.out }) (.emit x) Q :=
  fun σ ⟨hx, hq⟩ => ⟨_, .emit σ x hx, hq⟩
end rules
section simps
@[simp] theorem setN_nat (σ : HState) (x v a : ℕ) :
    (σ.setN x v).nat a = if a = x then v else σ.nat a := by
  simp [HState.setN, Function.update_apply]
@[simp] theorem setN_reg (σ : HState) (x v : ℕ) : (σ.setN x v).reg = σ.reg := rfl
@[simp] theorem setN_wt (σ : HState) (x v : ℕ) : (σ.setN x v).wt = σ.wt := rfl
@[simp] theorem setN_out (σ : HState) (x v : ℕ) : (σ.setN x v).out = σ.out := rfl
@[simp] theorem setN_clk (σ : HState) (x v : ℕ) : (σ.setN x v).clk = σ.clk := rfl
@[simp] theorem setR_nat (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).nat = σ.nat := rfl
@[simp] theorem setR_reg (σ : HState) (x : ℕ) (v : ℝ) (w a : ℕ) :
    (σ.setR x v w).reg a = if a = x then v else σ.reg a := by
  simp [HState.setR, Function.update_apply]
@[simp] theorem setR_wt (σ : HState) (x : ℕ) (v : ℝ) (w a : ℕ) :
    (σ.setR x v w).wt a = if a = x then w else σ.wt a := by
  simp [HState.setR, Function.update_apply]
@[simp] theorem setR_out (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).out = σ.out := rfl
@[simp] theorem setR_clk (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).clk = σ.clk := rfl
@[simp] theorem tick_nat (σ : HState) : σ.tick.nat = σ.nat := rfl
@[simp] theorem tick_reg (σ : HState) : σ.tick.reg = σ.reg := rfl
@[simp] theorem tick_wt (σ : HState) : σ.tick.wt = σ.wt := rfl
@[simp] theorem tick_out (σ : HState) : σ.tick.out = σ.out := rfl
@[simp] theorem tick_clk (σ : HState) : σ.tick.clk = σ.clk + 1 := rfl
@[simp] theorem arr_def (σ : HState) (A i : ℕ) : σ.arr A i = σ.nat (arrAddr A i) := rfl
theorem arrAddr_ne_var {A i x : ℕ} (hx : x < 1024) : arrAddr A i ≠ x := by
  unfold arrAddr; omega
theorem arrAddr_inj {A i A' i' : ℕ} (hA : A < 64) (hA' : A' < 64) :
    arrAddr A i = arrAddr A' i' ↔ A = A' ∧ i = i' := by
  unfold arrAddr; omega
end simps
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def Mb (n : ℕ) : ℕ := 2 ^ (8 * (n + 4) ^ 2)
def Wb (n : ℕ) : ℕ := 4 * n + 16
def ctxOf {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) : Ctx :=
  ⟨graphInput G w, Mb n, Wb n⟩
def pf (n : ℕ) : ℕ := 2 ^ 30 * (n + 1) ^ 12
def InArr (A a : ℕ) : Prop := ∃ i, a = arrAddr A i
def Frame (S : ℕ → Prop) (σ σ' : HState) : Prop := ∀ a, ¬ S a → σ'.nat a = σ.nat a
def ZeroArr (σ : HState) (A : ℕ) : Prop := ∀ i, σ.arr A i = 0
def Writes (lo hi : ℕ) (As : List ℕ) (a : ℕ) : Prop :=
  (lo ≤ a ∧ a < hi) ∨ ∃ A ∈ As, InArr A a
def code {n : ℕ} (U : Finset (Fin n)) : ℕ := ∑ v ∈ U, 2 ^ (v : ℕ)
def IsMIS {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : Prop :=
  Independent G R ∧ ∀ S : Finset (Fin n), Independent G S → S.card ≤ R.card
def rSet {n : ℕ} (σ : HState) : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => σ.arr 1 v = 1)
def Post1 {n : ℕ} (G : SimpleGraph (Fin n)) (σ : HState) : Prop :=
  σ.nat 0 = n ∧ σ.out = [] ∧
  (∀ v, σ.arr 1 v ≤ 1) ∧ (∀ v, n ≤ v → σ.arr 1 v = 0) ∧
  IsMIS G (rSet σ) ∧ σ.nat 1 = (rSet (n := n) σ).card ∧
  (∀ A, A < 64 → (A = 2 ∨ A = 3 ∨ A = 4 ∨ 10 ≤ A) → ZeroArr σ A)
def Enc {n m k : ℕ} (σ : HState) (ρ : Vertex m k ≃ Fin n) : Prop :=
  σ.nat 0 = n ∧ σ.nat 1 = k ∧ σ.nat 2 = m ∧
  (∀ l : Fin m, σ.arr 3 l = ρ (.inl l)) ∧ (∀ r : Fin k, σ.arr 2 r = ρ (.inr r)) ∧
  (∀ l : Fin m, σ.arr 4 (ρ (.inl l)) = l) ∧ (∀ r : Fin k, σ.arr 4 (ρ (.inr r)) = r)
def Post2 {n : ℕ} (G : SimpleGraph (Fin n)) (σ : HState) : Prop :=
  ∃ (m k : ℕ) (ρ : Vertex m k ≃ Fin n), Enc σ ρ ∧
    IsMIS G (Finset.univ.image (fun r : Fin k => ρ (.inr r))) ∧
    σ.out.reverse = k :: (List.finRange k).map (fun r => (ρ (.inr r) : ℕ)) ∧
    (∀ A, A < 64 → 10 ≤ A → ZeroArr σ A)
def G' {n m k : ℕ} (G : SimpleGraph (Fin n)) (ρ : Vertex m k ≃ Fin n) : SimpleGraph (Vertex m k) :=
  G.comap ρ
def w' {n m k : ℕ} (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) : Sym2 (Vertex m k) → ℝ :=
  fun e => w (e.map ρ)
def symCross {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) :
    Fin m → Fin k → SymbolicCost :=
  cross (symbolicCosts (G' G ρ) (w' w ρ))
def Canon {n m k : ℕ} [NeZero m] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (d : Load m) : Assignment m k :=
  canonicalBy lexLE (symCross G w ρ) d
def loadCode {m : ℕ} (d : Load m) : ℕ := ∑ l : Fin m, d l * 4 ^ (l : ℕ)
def FeasBal {m : ℕ} (k : ℕ) (d : Load m) : Prop := (∑ l, d l = k) ∧ ∀ l, d l ≤ 2
section family
variable {m k : ℕ} [NeZero m] [NeZero k] (Ad : Load m → Assignment m k)
def inJ (d : Load m) (j : Fin m) : Prop := firstPositive d < j ∧ d j ≤ 1
def rootList (d : Load m) : List (Fin m) := (List.finRange m).filter (fun l => ¬ inJ d l)
def dj (d : Load m) (j : Fin m) : Load m := plusUnit (removeFirst d) j
def rj (d : Load m) (j : Fin m) : Fin k := newVertex (Ad d) (Ad (dj d j)) j
def par (d : Load m) (j : Fin m) : Fin m := Ad d (rj Ad d j)
def climb (d : Load m) : ℕ → Fin m → Fin m × Bool
  | 0, l => (l, false)
  | t + 1, l => let p := climb d t l
      if inJ d p.1 then (par Ad d p.1, !p.2) else p
def color (d : Load m) (mask : ℕ) (l : Fin m) : Bool :=
  let p := climb Ad d m l
  xor (Nat.testBit mask ((rootList d).idxOf p.1)) p.2
def genSet (d : Load m) (mask : ℕ) : Finset (Vertex m k) :=
  Finset.univ.filter (fun v => match v with
    | .inl l => color Ad d mask l = true
    | .inr r => color Ad d mask (Ad d r) = true)
def balLoads (m k : ℕ) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter (fun e => ∑ l, (e l : ℕ) = k)
def toLoad {m : ℕ} (e : Fin m → Fin 3) : Load m := fun l => (e l : ℕ)
def family : Finset (Finset (Vertex m k)) :=
  (balLoads m k).biUnion (fun e =>
    (Finset.range (2 ^ (rootList (toLoad e)).length)).image (genSet Ad (toLoad e)))
def famBound (m k : ℕ) [NeZero m] : ℕ :=
  ∑ e ∈ balLoads m k, 2 ^ (rootList (toLoad e)).length
end family
def TabCell (a : ℕ) : Prop := a < 10 ∨ (300 ≤ a ∧ a < 400) ∨ ∃ A, 10 ≤ A ∧ A < 15 ∧ InArr A a
def btCost (n : ℕ) : ℕ := 2 ^ 20 * (n + 1) ^ 8
def Post3 {n m k : ℕ} [NeZero m] (ctx : Ctx) (bt : Stmt) (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) (σ : HState) : Prop :=
  ∀ d : Load m, FeasBal k d → ∀ σ₁ : HState, (∀ a, TabCell a → σ₁.nat a = σ.nat a) →
    σ₁.nat 400 = loadCode d →
    ∃ σ₂, Exec ctx bt σ₁ σ₂ ∧ (∀ r : Fin k, σ₂.arr 15 r = Canon G w ρ d r) ∧
      Frame (Writes 400 450 [15]) σ₁ σ₂ ∧ σ₂.out = σ₁.out ∧ σ₂.clk ≤ σ₁.clk + btCost n
def famN {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) : Finset (Finset (Fin n)) :=
  (family (Canon G w ρ)).image (fun U => U.map ρ.toEmbedding)
def Post4 {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (σ : HState) : Prop :=
  (∀ c, σ.arr 16 c ≤ 1) ∧
  (∀ U : Finset (Fin n), σ.arr 16 (code U) = 1 ↔ U ∈ famN G w ρ) ∧
  (∀ c, 2 ^ n ≤ c → σ.arr 16 c = 0) ∧
  σ.nat 450 = (famN G w ρ).card ∧
  ((List.range (famN G w ρ).card).map (fun i => σ.arr 17 i)).Nodup ∧
  (∀ i < (famN G w ρ).card, ∃ U ∈ famN G w ρ, σ.arr 17 i = code U)
def IsTourList {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin n)) : Prop :=
  3 ≤ xs.length ∧ xs.Nodup ∧ xs.toFinset = Finset.univ ∧ ∀ e ∈ cycleEdges xs, e ∈ G.edgeSet
def Admissible {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Finset (Fin n))) (s : Fin n)
    (xs : List (Fin n)) : Prop :=
  IsTourList G xs ∧ xs.head? = some s ∧
  ∃ bl : List ℕ, (∀ b ∈ bl, 1 ≤ b ∧ b ≤ 3) ∧ 1 + bl.sum = xs.length ∧
    ∀ j, 1 ≤ j → j ≤ bl.length → (xs.take (1 + (bl.take j).sum)).toFinset ∈ F
def DPAnswer {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (F : Finset (Finset (Fin n))) (s : Fin n) (ans : List ℕ) : Prop :=
  (ans = [0] ∧ ∀ xs, ¬ Admissible G F s xs) ∨
  ∃ xs : List (Fin n), ans = 1 :: xs.map Fin.val ∧ IsTourList G xs ∧
    ∀ ys, Admissible G F s ys → tourCost w (cycleEdges xs) ≤ tourCost w (cycleEdges ys)
end
end PTSP

end
section
namespace PTSP.B
open ProportionalTSP.Exact
open scoped Classical
section argmin
variable {X K : Type} (le : K → K → Prop) [DecidableRel le]
  (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ a b c, le a b → le b c → le a c) (cost : X → K)
def stepF : Option X → X → Option X := fun best x => match best with
  | none => some x
  | some y => if le (cost y) (cost x) then some y else some x
include htot htrans in
theorem foldl_aux (xs : List X) : ∀ o : Option X, (o.isSome ∨ xs ≠ []) →
    ∃ y, xs.foldl (stepF le cost) o = some y ∧
      (y ∈ xs ∨ o = some y) ∧ (∀ x ∈ xs, le (cost y) (cost x)) ∧
      (∀ z, o = some z → le (cost y) (cost z)) := by
  have hrefl : ∀ a, le a a := fun a => (htot a a).elim id id
  induction xs with
  | nil =>
    intro o ho
    simp only [ne_eq, not_true_eq_false, or_false] at ho
    obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp ho
    exact ⟨y, rfl, Or.inr rfl, by simp, fun z hz => by cases hz; exact hrefl _⟩
  | cons x xs ih =>
    intro o _
    simp only [List.foldl_cons]
    set o' : Option X := stepF le cost o x with ho'
    have hval : ∃ v, o' = some v ∧ (v = x ∨ o = some v) ∧ le (cost v) (cost x) ∧
        (∀ z, o = some z → le (cost v) (cost z)) := by
      cases o with
      | none => exact ⟨x, by simp [ho', stepF], Or.inl rfl, hrefl _, fun z hz => by cases hz⟩
      | some y =>
        by_cases hyx : le (cost y) (cost x)
        · refine ⟨y, by simp [ho', stepF, hyx], Or.inr rfl, hyx, fun z hz => ?_⟩
          cases hz; exact hrefl _
        · refine ⟨x, by simp [ho', stepF, hyx], Or.inl rfl, hrefl _, fun z hz => ?_⟩
          cases hz
          exact (htot (cost x) (cost y)).resolve_right hyx
    obtain ⟨v, hv, hvx, hvle, hvz⟩ := hval
    obtain ⟨y, hy, hymem, hyall, hyo⟩ := ih o' (Or.inl (by simp [hv]))
    have hyv : le (cost y) (cost v) := hyo v hv
    refine ⟨y, hy, ?_, ?_, ?_⟩
    · rcases hymem with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rw [hv] at h; cases h
        rcases hvx with h | h
        · exact Or.inl (h ▸ List.mem_cons_self)
        · exact Or.inr h
    · intro x' hx'
      rcases List.mem_cons.mp hx' with h | h
      · subst h; exact htrans _ _ _ hyv hvle
      · exact hyall x' h
    · intro z hz
      exact htrans _ _ _ hyv (hvz z hz)
include htot htrans in
theorem argminList_spec (xs : List X) (hne : xs ≠ []) :
    ∃ y, argminList le cost xs = some y ∧ y ∈ xs ∧ ∀ x ∈ xs, le (cost y) (cost x) := by
  obtain ⟨y, hy, hmem, hall, -⟩ := foldl_aux le htot htrans cost xs none (Or.inr hne)
  refine ⟨y, (by rw [← hy]; rfl), ?_, hall⟩
  rcases hmem with h | h
  · exact h
  · cases h
end argmin
variable {m k : ℕ}
theorem load_eq_sum (A : Assignment m k) (l : Fin m) :
    load A l = ∑ r, if A r = l then 1 else 0 := by
  unfold load; rw [Finset.card_filter]
theorem sum_load (A : Assignment m k) : ∑ l, load A l = k := by
  simp only [load]
  rw [← Finset.card_eq_sum_card_fiberwise (f := A) (fun _ _ => Finset.mem_univ _)]
  simp
theorem load_update (A : Assignment m k) (r : Fin k) (j l : Fin m) :
    load (Function.update A r j) l + (if A r = l then 1 else 0) =
      load A l + (if j = l then 1 else 0) := by
  rw [load_eq_sum, load_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have : ∑ x ∈ Finset.univ.erase r, (if Function.update A r j x = l then 1 else 0) =
      ∑ x ∈ Finset.univ.erase r, (if A x = l then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; simp only [Function.update_self]; omega
theorem cost_update (w : Fin m → Fin k → ℝ) (A : Assignment m k) (r : Fin k) (j : Fin m) :
    assignmentCost w (Function.update A r j) + w (A r) r = assignmentCost w A + w j r := by
  unfold assignmentCost
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
  have : ∑ x ∈ Finset.univ.erase r, w (Function.update A r j x) x =
      ∑ x ∈ Finset.univ.erase r, w (A x) x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; simp only [Function.update_self]; ring
theorem exists_assignment (d : Load m) (hd : ∑ l, d l = k) : ∃ A : Assignment m k, load A = d := by
  have hc : Fintype.card (Fin k) = Fintype.card (Σ l : Fin m, Fin (d l)) := by simp [hd]
  let e : Fin k ≃ Σ l : Fin m, Fin (d l) := Fintype.equivOfCardEq hc
  refine ⟨fun r => (e r).1, ?_⟩
  funext l
  simp only [load]
  have h1 : (Finset.univ.filter (fun r => (e r).1 = l)).card =
      (Finset.univ.filter (fun x : (Σ l : Fin m, Fin (d l)) => x.1 = l)).card := by
    apply Finset.card_bij (fun r _ => e r)
    · intro r hr; simpa using hr
    · intro a _ b _ h; exact e.injective h
    · intro x hx
      exact ⟨e.symm x, by simpa using hx, by simp⟩
  rw [h1]
  have h2 : (Finset.univ.filter (fun x : (Σ l : Fin m, Fin (d l)) => x.1 = l)) =
      (Finset.univ : Finset (Fin (d l))).map ⟨Sigma.mk l, sigma_mk_injective⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨b, rfl⟩
    · rintro ⟨b', h⟩; cases h; rfl
  rw [h2]; simp
theorem mem_assignmentList (A : Assignment m k) : A ∈ assignmentList m k := by
  simp [assignmentList, List.mem_mergeSort]
theorem canonical_min [NeZero m] (w : Fin m → Fin k → ℝ) (d : Load m) (hd : ∑ l, d l = k) :
    MinimumAssignment w d (canonical w d) := by
  obtain ⟨A0, hA0⟩ := exists_assignment d hd
  set xs := (assignmentList m k).filter (fun A => decide (load A = d)) with hxs
  have hne : xs ≠ [] := by
    intro h
    have : A0 ∈ xs := by simp [hxs, mem_assignmentList, hA0]
    rw [h] at this; simp at this
  obtain ⟨y, hy, hmem, hall⟩ := argminList_spec (· ≤ ·) (fun a b => le_total a b)
    (fun a b c => le_trans) (assignmentCost w) xs hne
  have hcan : canonical w d = y := by
    simp only [canonical, canonicalBy]
    rw [← hxs, hy]; rfl
  rw [hcan]
  have hyd : load y = d := by have := (List.mem_filter.mp hmem).2; simpa using this
  refine ⟨hyd, fun B hB => hall B ?_⟩
  simp [hxs, mem_assignmentList, hB]
theorem load_canonical [NeZero m] (w : Fin m → Fin k → ℝ) (d : Load m) (hd : ∑ l, d l = k) :
    load (canonical w d) = d := (canonical_min w d hd).1
theorem sum_price_eq (a : Fin m → ℝ) (A : Assignment m k) :
    ∑ r, a (A r) = ∑ l, (load A l : ℝ) * a l := by
  rw [← Finset.sum_fiberwise Finset.univ A (fun r => a (A r))]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_congr rfl (g := fun _ => a l)]
  · simp [load]
  · intro r hr; simp at hr; rw [hr]
theorem tight_adj_le (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A : Assignment m k)
    (hA : TightAssignment w a A) (B : Assignment m k) :
    assignmentCost w A + ∑ l, (load A l : ℝ) * a l ≤
      assignmentCost w B + ∑ l, (load B l : ℝ) * a l := by
  rw [← sum_price_eq, ← sum_price_eq]
  unfold assignmentCost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun r _ => (hA r).2 (B r) (Finset.mem_univ _))
theorem tight_min (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A : Assignment m k)
    (hA : TightAssignment w a A) : MinimumAssignment w (load A) A := by
  refine ⟨rfl, fun B hB => ?_⟩
  have := tight_adj_le w a A hA B
  rw [hB] at this; linarith
theorem tight_shift (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (c : ℝ) (A : Assignment m k) :
    TightAssignment w (fun l => c + a l) A ↔ TightAssignment w a A := by
  unfold TightAssignment TightEdge
  constructor
  · intro h r; refine ⟨Finset.mem_univ _, fun j hj => ?_⟩; have := (h r).2 j hj; linarith
  · intro h r; refine ⟨Finset.mem_univ _, fun j hj => ?_⟩; have := (h r).2 j hj; linarith
theorem fp_spec [NeZero m] (d : Load m) (h : ∃ l, 0 < d l) :
    0 < d (firstPositive d) ∧ ∀ l, l < firstPositive d → d l = 0 := by
  have hs : ((List.finRange m).find? (fun l => decide (0 < d l))).isSome := by
    rw [List.find?_isSome]
    obtain ⟨l, hl⟩ := h
    exact ⟨l, List.mem_finRange l, by simpa using hl⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  have hfp : firstPositive d = b := by simp [firstPositive, hb]
  rw [hfp]
  rw [List.find?_eq_some_iff_getElem] at hb
  obtain ⟨hpb, i, hi, hib, hbefore⟩ := hb
  refine ⟨by simpa using hpb, fun l hl => ?_⟩
  have hbi : b.val = i := by rw [← hib]; simp
  have hli : l.val < i := by rw [← hbi]; exact hl
  have := hbefore l.val hli
  simp only [List.getElem_finRange, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_lt, nonpos_iff_eq_zero] at this
  simpa using this
theorem fp_eq [NeZero m] (d : Load m) (p : Fin m) (hp : 0 < d p) (hlt : ∀ l, l < p → d l = 0) :
    firstPositive d = p := by
  obtain ⟨h1, h2⟩ := fp_spec d ⟨p, hp⟩
  rcases lt_trichotomy (firstPositive d) p with h | h | h
  · have := hlt _ h; omega
  · exact h
  · have := h2 p h; omega
theorem exists_pos_of_sum [NeZero m] (d : Load m) (hk : 1 ≤ k) (hd : ∑ l, d l = k) :
    ∃ l, 0 < d l := by
  by_contra h
  push Not at h
  have : ∑ l, d l = 0 := Finset.sum_eq_zero (fun l _ => by have := h l; omega)
  omega
theorem plusUnit_apply (u : Load m) (j l : Fin m) :
    plusUnit u j l = u l + if l = j then 1 else 0 := by
  simp [plusUnit, unitLoad]
theorem removeFirst_apply [NeZero m] (d : Load m) (l : Fin m) :
    removeFirst d l = d l - if l = firstPositive d then 1 else 0 := by
  simp [removeFirst, unitLoad]
theorem sum_plusUnit (u : Load m) (j : Fin m) : ∑ l, plusUnit u j l = ∑ l, u l + 1 := by
  simp only [plusUnit_apply, Finset.sum_add_distrib]
  simp
theorem sum_removeFirst [NeZero m] (d : Load m) (h : 0 < d (firstPositive d)) :
    ∑ l, removeFirst d l + 1 = ∑ l, d l := by
  have := sum_plusUnit (removeFirst d) (firstPositive d)
  rw [← this]
  apply Finset.sum_congr rfl
  intro l _
  rw [plusUnit_apply, removeFirst_apply]
  split_ifs with hl
  · subst hl; omega
  · omega
theorem plusUnit_removeFirst_fp [NeZero m] (d : Load m) (h : 0 < d (firstPositive d)) :
    plusUnit (removeFirst d) (firstPositive d) = d := by
  funext l
  rw [plusUnit_apply, removeFirst_apply]
  split_ifs with hl
  · subst hl; omega
  · omega
end PTSP.B

end
section
namespace PTSP.B
open ProportionalTSP.Exact
open scoped Classical
variable {m k : ℕ}
theorem finRotate_val (t : ℕ) (i : Fin t) : ((finRotate t) i).val = (i.val + 1) % t := by
  rw [finRotate_apply]; simp [Fin.val_add]
theorem min_window {α : Type} [Fintype α] (l : ℕ → α) :
    ∃ t a, 0 < t ∧ l (a + t) = l a ∧ ∀ i j, i < t → j < t → l (a + i) = l (a + j) → i = j := by
  have hex : ∃ t, 0 < t ∧ ∃ a, l (a + t) = l a := by
    obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card α + 1) => l i) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with h | h
    · exact ⟨y - x, by omega, x, by rw [Nat.add_sub_cancel' h.le]; exact he.symm⟩
    · exact ⟨x - y, by omega, y, by rw [Nat.add_sub_cancel' h.le]; exact he⟩
  classical
  let t := Nat.find hex
  obtain ⟨htpos, a, ha⟩ := Nat.find_spec hex
  refine ⟨t, a, htpos, ha, ?_⟩
  intro i j hi hj hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.find_min hex (show j - i < t by omega)
    apply this
    exact ⟨by omega, a + i, by rw [show a + i + (j - i) = a + j by omega]; exact hij.symm⟩
  · have := Nat.find_min hex (show i - j < t by omega)
    apply this
    exact ⟨by omega, a + j, by rw [show a + j + (i - j) = a + i by omega]; exact hij⟩
theorem dir_window (l : ℕ → Fin m) (r : ℕ → Fin k) (hstep : ∀ i, l (i + 1) ≠ l i)
    (hdet : ∀ i j, r i = r j → l (i + 1) = l (j + 1)) :
    ∃ t a, 2 ≤ t ∧ l (a + t) = l a ∧
      (∀ i j, i < t → j < t → l (a + i) = l (a + j) → i = j) ∧
      (∀ i j, i < t → j < t → r (a + i) = r (a + j) → i = j) := by
  obtain ⟨t, a, ht, hla, hinj⟩ := min_window l
  refine ⟨t, a, ?_, hla, hinj, ?_⟩
  · by_contra h
    have : t = 1 := by omega
    subst this
    exact hstep a hla
  · intro i j hi hj hr
    have h1 := hdet _ _ hr
    rw [show a + i + 1 = a + (i + 1) by omega, show a + j + 1 = a + (j + 1) by omega] at h1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · by_cases hj1 : j + 1 < t
      · have := hinj _ _ (by omega) hj1 h1; omega
      · have hj1' : j + 1 = t := by omega
        rw [hj1', hla, show a = a + 0 by rfl] at h1
        have := hinj _ _ (by omega) (by omega) h1; omega
    · by_cases hi1 : i + 1 < t
      · have := hinj _ _ hi1 (by omega) h1; omega
      · have hi1' : i + 1 = t := by omega
        rw [hi1', hla, show a = a + 0 by rfl] at h1
        have := hinj _ _ (by omega) (by omega) h1.symm; omega
theorem window_cycle (l : ℕ → Fin m) (r : ℕ → Fin k) (t a : ℕ) (hla : l (a + t) = l a)
    (hl : ∀ i j, i < t → j < t → l (a + i) = l (a + j) → i = j)
    (hr : ∀ i j, i < t → j < t → r (a + i) = r (a + j) → i = j) :
    ∃ ls : Fin t → Fin m, ∃ rs : Fin t → Fin k, Function.Injective ls ∧ Function.Injective rs ∧
      (∀ i, ls i = l (a + i) ∧ rs i = r (a + i)) ∧ ∀ i, ls (finRotate t i) = l (a + i + 1) := by
  refine ⟨fun i => l (a + i), fun i => r (a + i), ?_, ?_, fun i => ⟨rfl, rfl⟩, ?_⟩
  · intro i j h; exact Fin.ext (hl _ _ i.2 j.2 h)
  · intro i j h; exact Fin.ext (hr _ _ i.2 j.2 h)
  · intro i
    simp only [finRotate_val]
    by_cases h : i.val + 1 < t
    · rw [Nat.mod_eq_of_lt h]; rfl
    · have : i.val + 1 = t := by have := i.2; omega
      rw [this, Nat.mod_self, show a + i.val + 1 = a + t by omega, hla]; simp
theorem sum_swap {M : Type} [AddCommGroup M] (g : Fin m → Fin k → M) (B C : Assignment m k)
    (X : Finset (Fin k)) :
    ∑ r, g (if r ∈ X then C r else B r) r =
      ∑ r, g (B r) r + ∑ r ∈ X, (g (C r) r - g (B r) r) := by
  have h1 : ∑ r, g (if r ∈ X then C r else B r) r =
      ∑ r ∈ X, g (C r) r + ∑ r ∈ Finset.univ \ X, g (B r) r := by
    rw [← Finset.sum_add_sum_compl X]
    congr 1
    · apply Finset.sum_congr rfl; intro r hr; simp [hr]
    · rw [Finset.compl_eq_univ_sdiff]
      apply Finset.sum_congr rfl; intro r hr
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hr; simp [hr]
  have h2 : ∑ r, g (B r) r = ∑ r ∈ X, g (B r) r + ∑ r ∈ Finset.univ \ X, g (B r) r := by
    rw [← Finset.sum_add_sum_compl X, Finset.compl_eq_univ_sdiff]
  rw [h1, h2, Finset.sum_sub_distrib]; abel
theorem swap_false (w : Fin m → Fin k → ℝ) (hw : Generic w) (B C : Assignment m k)
    (hB : ∀ B2 : Assignment m k, load B2 = load B → assignmentCost w B ≤ assignmentCost w B2)
    (hC : ∀ C2 : Assignment m k, load C2 = load C → assignmentCost w C ≤ assignmentCost w C2)
    (t : ℕ) (ht : 2 ≤ t) (ls : Fin t → Fin m) (rs : Fin t → Fin k)
    (hls : Function.Injective ls) (hrs : Function.Injective rs)
    (hBr : ∀ i, B (rs i) = ls i) (hCr : ∀ i, C (rs i) = ls (finRotate t i)) : False := by
  set X := Finset.univ.image rs with hX
  have hsumX : ∀ f : Fin k → ℝ, ∑ r ∈ X, f r = ∑ i, f (rs i) := by
    intro f; rw [hX, Finset.sum_image (fun a _ b _ h => hrs h)]
  set S := ∑ i, (w (ls i) (rs i) - w (ls (finRotate t i)) (rs i)) with hS
  have hS0 : S ≠ 0 := hw t ht ls rs hls hrs
  have hrot : ∀ f : Fin m → ℝ, ∑ i, f (ls (finRotate t i)) = ∑ i, f (ls i) :=
    fun f => Equiv.sum_comp (finRotate t) (fun i => f (ls i))
  have hloadB : ∀ l, (load (fun r => if r ∈ X then C r else B r) l : ℝ) = load B l := by
    intro l
    have := sum_swap (fun l' (_ : Fin k) => (if l' = l then (1 : ℝ) else 0)) B C X
    rw [load_eq_sum, load_eq_sum]; push_cast
    rw [this, hsumX, Finset.sum_sub_distrib]
    simp only [hBr, hCr]
    rw [hrot (fun l' => if l' = l then (1 : ℝ) else 0)]; ring
  have hloadC : ∀ l, (load (fun r => if r ∈ X then B r else C r) l : ℝ) = load C l := by
    intro l
    have := sum_swap (fun l' (_ : Fin k) => (if l' = l then (1 : ℝ) else 0)) C B X
    rw [load_eq_sum, load_eq_sum]; push_cast
    rw [this, hsumX, Finset.sum_sub_distrib]
    simp only [hBr, hCr]
    rw [hrot (fun l' => if l' = l then (1 : ℝ) else 0)]; ring
  have hcB : assignmentCost w (fun r => if r ∈ X then C r else B r) = assignmentCost w B - S := by
    unfold assignmentCost
    rw [sum_swap w B C X, hsumX, hS]; simp only [hBr, hCr]
    try (rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring)
  have hcC : assignmentCost w (fun r => if r ∈ X then B r else C r) = assignmentCost w C + S := by
    unfold assignmentCost
    rw [sum_swap w C B X, hsumX, hS]; simp only [hBr, hCr]
    try (rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring)
  have h1 := hB _ (funext fun l => by exact_mod_cast hloadB l)
  have h2 := hC _ (funext fun l => by exact_mod_cast hloadC l)
  rw [hcB] at h1; rw [hcC] at h2
  exact hS0 (by linarith)
theorem cycle_of_flow (B C : Assignment m k) (r0 : Fin k) (h0 : B r0 ≠ C r0)
    (hflow : ∀ r, B r ≠ C r → ∃ r', B r' ≠ C r' ∧ B r' = C r) :
    ∃ t, 2 ≤ t ∧ ∃ ls : Fin t → Fin m, ∃ rs : Fin t → Fin k,
      Function.Injective ls ∧ Function.Injective rs ∧
      (∀ i, B (rs i) = ls i) ∧ (∀ i, C (rs i) = ls (finRotate t i)) := by
  let nxt : Fin k → Fin k := fun r =>
    if h : ∃ r', B r' ≠ C r' ∧ B r' = C r then Classical.choose h else r
  let rr : ℕ → Fin k := fun n => nxt^[n] r0
  have hrr : ∀ n, rr (n + 1) = nxt (rr n) := fun n => Function.iterate_succ_apply' nxt n r0
  have hD : ∀ n, B (rr n) ≠ C (rr n) ∧ B (rr (n + 1)) = C (rr n) := by
    intro n
    induction n with
    | zero =>
      have hex := hflow r0 h0
      have : rr 1 = Classical.choose hex := by rw [hrr]; simp [rr, nxt, hex]
      exact ⟨h0, by rw [this]; exact (Classical.choose_spec hex).2⟩
    | succ n ih =>
      have hD1 : B (rr (n + 1)) ≠ C (rr (n + 1)) := by
        rw [hrr]
        have hex := hflow _ ih.1
        simp only [nxt, hex, dite_true]
        exact (Classical.choose_spec hex).1
      have hex := hflow _ hD1
      have : rr (n + 2) = Classical.choose hex := by rw [hrr]; simp [nxt, hex]
      exact ⟨hD1, by rw [this]; exact (Classical.choose_spec hex).2⟩
  let l : ℕ → Fin m := fun n => B (rr n)
  have hstep : ∀ i, l (i + 1) ≠ l i := by
    intro i; simp only [l]; rw [(hD i).2]; exact (hD i).1.symm
  have hdet : ∀ i j, rr i = rr j → l (i + 1) = l (j + 1) := by
    intro i j h; simp only [l]; rw [(hD i).2, (hD j).2, h]
  obtain ⟨t, a, ht, hla, hl, hr⟩ := dir_window l rr hstep hdet
  obtain ⟨ls, rs, hls, hrs, hdef, hrot⟩ := window_cycle l rr t a hla hl hr
  refine ⟨t, ht, ls, rs, hls, hrs, fun i => ?_, fun i => ?_⟩
  · rw [(hdef i).1, (hdef i).2]
  · rw [hrot i, (hdef i).2]; simp only [l]; rw [(hD _).2]
theorem flow_of_load (B C : Assignment m k) (v : Fin m) (hle : load C v ≤ load B v)
    (r : Fin k) (hr : B r ≠ C r) (hv : C r = v) : ∃ r', B r' ≠ C r' ∧ B r' = v := by
  by_contra hno
  push Not at hno
  have hsub : Finset.univ.filter (fun r' => B r' = v) ⊂ Finset.univ.filter (fun r' => C r' = v) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨r, by simp [hv], by simp; intro h; exact hr (h.trans hv.symm)⟩
    · intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      by_cases h : B r' = C r'
      · rw [← h]; exact hr'
      · exact absurd hr' (hno r' h)
  have := Finset.card_lt_card hsub
  simp only [load] at hle; omega
theorem min_unique (w : Fin m → Fin k → ℝ) (hw : Generic w) (d : Load m) (B C : Assignment m k)
    (hB : MinimumAssignment w d B) (hC : MinimumAssignment w d C) : B = C := by
  by_contra hne
  obtain ⟨r0, h0⟩ : ∃ r, B r ≠ C r := by
    by_contra h; push Not at h; exact hne (funext h)
  have hflow : ∀ r, B r ≠ C r → ∃ r', B r' ≠ C r' ∧ B r' = C r := by
    intro r hr
    exact flow_of_load B C (C r) (by rw [hB.1, hC.1]) r hr rfl
  obtain ⟨t, ht, ls, rs, hls, hrs, hBr, hCr⟩ := cycle_of_flow B C r0 h0 hflow
  exact swap_false w hw B C (fun B2 h => hB.2 B2 (h.trans hB.1))
    (fun C2 h => hC.2 C2 (h.trans hC.1)) t ht ls rs hls hrs hBr hCr
theorem eq_canonical [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (A : Assignment m k)
    (hA : MinimumAssignment w (load A) A) : A = canonical w (load A) :=
  min_unique w hw _ A _ hA (canonical_min w (load A) (sum_load A))
theorem RP [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (u : Load m)
    (hu : ∑ l, u l + 1 = k) (i j : Fin m) (hij : i ≠ j) (r : Fin k)
    (h : canonical w (plusUnit u j) r = i) : canonical w (plusUnit u i) r = i := by
  by_contra hne
  set B := canonical w (plusUnit u j)
  set C := canonical w (plusUnit u i)
  have hsB : ∑ l, plusUnit u j l = k := by rw [sum_plusUnit]; exact hu
  have hsC : ∑ l, plusUnit u i l = k := by rw [sum_plusUnit]; exact hu
  have hBm := canonical_min w _ hsB
  have hCm := canonical_min w _ hsC
  have hr : B r ≠ C r := by rw [h]; exact fun h' => hne h'.symm
  have hflow : ∀ r', B r' ≠ C r' → ∃ r'', B r'' ≠ C r'' ∧ B r'' = C r' := by
    intro r' hr'
    by_cases hv : C r' = i
    · exact ⟨r, hr, h.trans hv.symm⟩
    · apply flow_of_load B C (C r') _ r' hr' rfl
      rw [hBm.1, hCm.1, plusUnit_apply, plusUnit_apply, if_neg hv]; omega
  obtain ⟨t, ht, ls, rs, hls, hrs, hBr, hCr⟩ := cycle_of_flow B C r hr hflow
  exact swap_false w hw B C (fun B2 hh => hBm.2 B2 (hh.trans hBm.1))
    (fun C2 hh => hCm.2 C2 (hh.trans hCm.1)) t ht ls rs hls hrs hBr hCr
noncomputable def au [NeZero m] (w : Fin m → Fin k → ℝ) (u : Load m) : Fin m → ℝ :=
  fun l => - assignmentCost w (canonical w (plusUnit u l))
theorem load_update_plusUnit (A : Assignment m k) (u : Load m) (l j : Fin m) (r : Fin k)
    (hA : load A = plusUnit u l) (hr : A r = l) :
    load (Function.update A r j) = plusUnit u j := by
  funext x
  have := load_update A r j x
  rw [hA, plusUnit_apply, hr] at this
  rw [plusUnit_apply]
  have e1 : (if l = x then 1 else 0) = (if x = l then 1 else 0) := by
    by_cases h : x = l
    · subst h; simp
    · simp [h, Ne.symm h]
  have e2 : (if j = x then 1 else 0) = (if x = j then 1 else 0) := by
    by_cases h : x = j
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [e1, e2] at this
  split_ifs at this ⊢ <;> omega
theorem tight_au [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (u : Load m)
    (hu : ∑ l, u l + 1 = k) (i : Fin m) :
    TightAssignment w (au w u) (canonical w (plusUnit u i)) := by
  intro r
  refine ⟨Finset.mem_univ _, fun j _ => ?_⟩
  set l := canonical w (plusUnit u i) r with hl
  have hs : ∀ x, ∑ y, plusUnit u x y = k := fun x => by rw [sum_plusUnit]; exact hu
  have hAl : canonical w (plusUnit u l) r = l := by
    by_cases hli : l = i
    · rw [hli]; exact hli ▸ hl.symm
    · exact RP w hw u hu l i hli r hl.symm
  by_cases hjl : j = l
  · rw [hjl]
  · set Al := canonical w (plusUnit u l)
    have hload := load_update_plusUnit Al u l j r (load_canonical w _ (hs l)) hAl
    have hmin := (canonical_min w (plusUnit u j) (hs j)).2 _ hload
    have hc := cost_update w Al r j
    rw [hAl] at hc
    simp only [au]
    linarith
theorem np_eq [NeZero m] (w : Fin m → Fin k → ℝ) (d : Load m) :
    normalizedPrices w d = fun j => assignmentCost w (canonical w d) + au w (removeFirst d) j := by
  funext j; simp [normalizedPrices, au]; ring
theorem tight_np [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (hk : 1 ≤ k) (d : Load m)
    (hd : ∑ l, d l = k) (j : Fin m) :
    TightAssignment w (normalizedPrices w d) (canonical w (plusUnit (removeFirst d) j)) := by
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  rw [np_eq, tight_shift]
  apply tight_au w hw
  rw [sum_removeFirst d hpos, hd]
theorem tight_np_self [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (hk : 1 ≤ k) (d : Load m)
    (hd : ∑ l, d l = k) : TightAssignment w (normalizedPrices w d) (canonical w d) := by
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  have := tight_np w hw hk d hd (firstPositive d)
  rwa [plusUnit_removeFirst_fp d hpos] at this
theorem np_fp [NeZero m] (w : Fin m → Fin k → ℝ) (hk : 1 ≤ k) (d : Load m) (hd : ∑ l, d l = k) :
    normalizedPrices w d (firstPositive d) = 0 := by
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  simp [normalizedPrices, plusUnit_removeFirst_fp d hpos]
theorem np_le [NeZero m] (w : Fin m → Fin k → ℝ) (hk : 1 ≤ k) (d : Load m) (hd : ∑ l, d l = k)
    (a' : Fin m → ℝ) (ha' : TightAssignment w a' (canonical w d)) (hp : a' (firstPositive d) = 0)
    (j : Fin m) : normalizedPrices w d j ≤ a' j := by
  have hpos := (fp_spec d (exists_pos_of_sum d hk hd)).1
  set D := plusUnit (removeFirst d) j
  have hsD : ∑ l, D l = k := by rw [sum_plusUnit, sum_removeFirst d hpos, hd]
  have hadj := tight_adj_le w a' _ ha' (canonical w D)
  rw [load_canonical w d hd, load_canonical w D hsD] at hadj
  have hDl : ∀ l, (D l : ℝ) = d l - (if l = firstPositive d then 1 else 0) +
      (if l = j then 1 else 0) := by
    intro l
    simp only [D, plusUnit_apply, removeFirst_apply]
    by_cases h1 : l = firstPositive d
    · rw [if_pos h1, if_pos h1, h1]; push_cast [Nat.cast_sub hpos]; split_ifs <;> ring
    · rw [if_neg h1, if_neg h1, Nat.sub_zero]; push_cast; split_ifs <;> ring
  have hsum : ∑ l, (D l : ℝ) * a' l = ∑ l, (d l : ℝ) * a' l - a' (firstPositive d) + a' j := by
    simp only [hDl, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
  rw [hsum, hp] at hadj
  simp only [normalizedPrices]
  linarith
end PTSP.B

end
open ProportionalTSP.Exact
open scoped Classical
theorem solution {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (hw : Generic w) (d : Load m) (hd : feasible k d) :
    MinimumAssignment w d (canonical w d) ∧
      ∀ A : Assignment m k, MinimumAssignment w d A → A = canonical w d :=
  ⟨PTSP.B.canonical_min w d hd, fun A hA => PTSP.B.min_unique w hw d A _ hA (PTSP.B.canonical_min w d hd)⟩

