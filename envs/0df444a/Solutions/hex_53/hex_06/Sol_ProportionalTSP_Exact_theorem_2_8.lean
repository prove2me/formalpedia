-- Prove2me | solution 1 for ProportionalTSP.Exact.theorem_2_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:49:10.845412+00:00
-- url     : https://prove2.me/submissions/560ceac9-56ae-497d-a0e2-2bb3dde85abe

import Definitions.hex_fd.hex_a9.Def_ProportionalTSP_Exact_RAM
import Definitions.hex_50.hex_63.Def_ProportionalTSP_Exact_Symbolic
import Theorems.hex_52.hex_ab.Thm_Plasticity_Ext_Brouwer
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
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V]
theorem modlt {i n : ℕ} (h : i < n) : (i + 1) % n < n := Nat.mod_lt _ (by omega)
theorem getElem_idx {xs : List V} {a b : ℕ} (h : a = b) (ha : a < xs.length) (hb : b < xs.length) :
    xs[a] = xs[b] := by subst h; rfl
def cE (xs : List V) (i : Fin xs.length) : Sym2 V :=
  s(xs[i], xs[(i.1 + 1) % xs.length]'(modlt i.2))
theorem cycleEdges_eq (xs : List V) :
    cycleEdges xs = (Finset.univ : Finset (Fin xs.length)).image (cE xs) := by
  have hrot : xs.drop 1 ++ xs.take 1 = xs.rotate 1 := by
    rcases xs with _ | ⟨a, l⟩
    · simp
    · exact (List.rotate_eq_drop_append_take (by simp)).symm
  unfold cycleEdges
  rw [hrot]
  ext e
  simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < xs.length := by simpa using hi
    refine ⟨⟨i, hi'⟩, ?_⟩
    simp [cE, List.getElem_zip, List.getElem_rotate]
  · rintro ⟨i, rfl⟩
    refine ⟨(xs[i], xs[(i.1 + 1) % xs.length]'(modlt i.2)), ?_, rfl⟩
    have : i.1 < (xs.zip (xs.rotate 1)).length := by simp
    have h := List.getElem_mem this
    simpa [List.getElem_zip, List.getElem_rotate] using h
theorem mem_cycleEdges (xs : List V) (e : Sym2 V) :
    e ∈ cycleEdges xs ↔ ∃ i : Fin xs.length, cE xs i = e := by
  rw [cycleEdges_eq]; simp
theorem cE_inj (xs : List V) (hnd : xs.Nodup) (h3 : 3 ≤ xs.length) :
    Function.Injective (cE xs) := by
  intro i j hij
  simp only [cE, Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext ((hnd.getElem_inj_iff).1 h1)
  · have e1 := (hnd.getElem_inj_iff).1 h1
    have e2 := (hnd.getElem_inj_iff).1 h2
    exfalso
    have hi := i.2; have hj := j.2
    rcases Nat.lt_or_ge (i.1 + 1) xs.length with a | a <;>
    rcases Nat.lt_or_ge (j.1 + 1) xs.length with b | b
    · rw [Nat.mod_eq_of_lt b] at e1; rw [Nat.mod_eq_of_lt a] at e2; omega
    · have : j.1 + 1 = xs.length := by omega
      rw [this, Nat.mod_self] at e1; rw [Nat.mod_eq_of_lt a] at e2; omega
    · have : i.1 + 1 = xs.length := by omega
      rw [this, Nat.mod_self] at e2; rw [Nat.mod_eq_of_lt b] at e1; omega
    · have h1' : i.1 + 1 = xs.length := by omega
      rw [h1', Nat.mod_self] at e2; omega
theorem card_cycleEdges (xs : List V) (hnd : xs.Nodup) (h3 : 3 ≤ xs.length) :
    (cycleEdges xs).card = xs.length := by
  rw [cycleEdges_eq, Finset.card_image_of_injective _ (cE_inj xs hnd h3)]; simp
theorem edges_at (xs : List V) (hnd : xs.Nodup) (h3 : 3 ≤ xs.length) (i : Fin xs.length) :
    (cycleEdges xs).filter (fun e => xs[i] ∈ e) =
      {cE xs i, cE xs ⟨(i.1 + xs.length - 1) % xs.length, Nat.mod_lt _ (by omega)⟩} := by
  ext e
  simp only [Finset.mem_filter, mem_cycleEdges, Finset.mem_insert, Finset.mem_singleton]
  have hi := i.2
  constructor
  · rintro ⟨⟨j, rfl⟩, hv⟩
    simp only [cE, Sym2.mem_iff] at hv
    rcases hv with hv | hv
    · left; congr 1; exact Fin.ext ((hnd.getElem_inj_iff).1 hv).symm
    · right
      have e1 := ((hnd.getElem_inj_iff).1 hv)
      congr 1; apply Fin.ext; simp only
      have hj := j.2
      rcases Nat.lt_or_ge (j.1 + 1) xs.length with b | b
      · rw [Nat.mod_eq_of_lt b] at e1
        rw [e1, show j.1 + 1 + xs.length - 1 = j.1 + xs.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hj]
      · have : j.1 + 1 = xs.length := by omega
        rw [this, Nat.mod_self] at e1
        rw [e1, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rintro (rfl | rfl)
    · exact ⟨⟨i, rfl⟩, by simp [cE]⟩
    · refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [cE, Sym2.mem_iff]
      right
      apply getElem_idx
      rcases Nat.eq_zero_or_pos i.1 with h0 | h0
      · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : xs.length - 1 < xs.length),
          show xs.length - 1 + 1 = xs.length by omega, Nat.mod_self]
      · rw [show i.1 + xs.length - 1 = (i.1 - 1) + xs.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.1 - 1 < xs.length),
          show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]
theorem card_edges_at (xs : List V) (hnd : xs.Nodup) (h3 : 3 ≤ xs.length) (v : V) (hv : v ∈ xs) :
    ((cycleEdges xs).filter (fun e => v ∈ e)).card = 2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have := edges_at xs hnd h3 ⟨i, hi⟩
  simp only [Fin.getElem_fin] at this
  rw [this]
  apply Finset.card_pair
  intro h
  have := cE_inj xs hnd h3 h
  simp [Fin.ext_iff] at this
  have : (i + xs.length - 1) % xs.length = i := this.symm
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  · rw [show i + xs.length - 1 = (i - 1) + xs.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at this; omega
theorem tour_deg {G : SimpleGraph V} [Fintype V] {H : Finset (Sym2 V)} (hH : IsTour G H) (v : V) :
    (H.filter (fun e => v ∈ e)).card = 2 := by
  obtain ⟨xs, h3, hnd, hcov, rfl, -⟩ := hH
  apply card_edges_at xs hnd h3
  have : v ∈ xs.toFinset := by rw [hcov]; exact Finset.mem_univ _
  simpa using this
theorem tour_card {G : SimpleGraph V} [Fintype V] {H : Finset (Sym2 V)} (hH : IsTour G H) :
    H.card = Fintype.card V := by
  obtain ⟨xs, h3, hnd, hcov, rfl, -⟩ := hH
  rw [card_cycleEdges xs hnd h3]
  have := congrArg Finset.card hcov
  rw [List.toFinset_card_of_nodup hnd] at this
  simpa using this
theorem tour_three {G : SimpleGraph V} [Fintype V] {H : Finset (Sym2 V)} (hH : IsTour G H) :
    3 ≤ Fintype.card V := by
  have := tour_card hH
  obtain ⟨xs, h3, hnd, hcov, rfl, -⟩ := hH
  rw [card_cycleEdges xs hnd h3] at this; omega
theorem tour_sub {G : SimpleGraph V} [Fintype V] {H : Finset (Sym2 V)} (hH : IsTour G H)
    {e : Sym2 V} (he : e ∈ H) : e ∈ G.edgeSet := by
  obtain ⟨xs, h3, hnd, hcov, rfl, hG⟩ := hH; exact hG e he
end PTSP.A2

end
section
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V]
def pairsOf {α : Type} (L : List α) : List (α × α) := L.zip L.tail
@[simp] theorem pairsOf_nil {α : Type} : pairsOf ([] : List α) = [] := rfl
@[simp] theorem pairsOf_single {α : Type} (a : α) : pairsOf [a] = [] := rfl
@[simp] theorem pairsOf_cons_cons {α : Type} (a b : α) (L : List α) :
    pairsOf (a :: b :: L) = (a, b) :: pairsOf (b :: L) := rfl
theorem zip_append_single {α β : Type} (L : List α) (c : α) (M : List β) (h : M.length ≤ L.length) :
    (L ++ [c]).zip M = L.zip M := by
  induction L generalizing M with
  | nil => cases M with
    | nil => rfl
    | cons b M => simp at h
  | cons a L ih => cases M with
    | nil => simp
    | cons b M => simp only [List.cons_append, List.zip_cons_cons]; rw [ih]; simpa using h
theorem cycleEdges_pairs (a : V) (t : List V) :
    cycleEdges (a :: t) = ((pairsOf (a :: t ++ [a])).map (fun p => s(p.1, p.2))).toFinset := by
  unfold cycleEdges pairsOf
  have h1 : (a :: t).drop 1 ++ (a :: t).take 1 = t ++ [a] := by simp
  rw [h1]
  have h2 : (a :: t ++ [a]).tail = t ++ [a] := by simp
  rw [h2, zip_append_single _ _ _ (by simp)]
  ext e; simp
theorem mem_pairsOf {α : Type} {L : List α} {a b : α} (h : (a, b) ∈ pairsOf L) : a ∈ L ∧ b ∈ L := by
  unfold pairsOf at h
  exact ⟨List.of_mem_zip h |>.1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩
theorem length_pairsOf {α : Type} (L : List α) : (pairsOf L).length = L.length - 1 := by
  unfold pairsOf; simp
theorem chain_of_pairs {α : Type} (R : α → α → Prop) (L : List α)
    (h : ∀ p ∈ pairsOf L, R p.1 p.2) : List.IsChain R L := by
  induction L with
  | nil => exact List.isChain_nil
  | cons a L ih =>
    cases L with
    | nil => exact List.isChain_singleton a
    | cons b L =>
      rw [List.isChain_cons_cons]
      exact ⟨h (a, b) (by simp), ih (fun p hp => h p (by simp [hp]))⟩
theorem pairsOf_append_single {α : Type} (a : α) (L : List α) (c : α) :
    pairsOf (a :: L ++ [c]) = pairsOf (a :: L) ++ [((a :: L).getLast (List.cons_ne_nil a L), c)] := by
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    rw [List.cons_append, List.cons_append, pairsOf_cons_cons, ← List.cons_append, ih,
      pairsOf_cons_cons]
    simp
theorem cycleEdges_rotate_one (l : List V) : cycleEdges (l.rotate 1) = cycleEdges l := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · have hr : (a :: b :: t).rotate 1 = b :: (t ++ [a]) := by simp [List.rotate_cons_succ]
    have e1 : pairsOf (b :: (t ++ [a]) ++ [b]) =
        pairsOf (b :: t) ++ [((b :: t).getLast (List.cons_ne_nil b t), a)] ++ [(a, b)] := by
      have := pairsOf_append_single b (t ++ [a]) b
      have h2 := pairsOf_append_single b t a
      rw [this, List.getLast_cons (by simp), List.getLast_append_singleton]
      simp only [List.cons_append] at h2
      rw [h2]
    have e2 : pairsOf (a :: b :: t ++ [a]) =
        (a, b) :: (pairsOf (b :: t) ++ [((b :: t).getLast (List.cons_ne_nil b t), a)]) := by
      rw [pairsOf_append_single, pairsOf_cons_cons, List.getLast_cons (by simp)]
      simp
    rw [hr, cycleEdges_pairs, cycleEdges_pairs, e1, e2]
    ext e
    simp only [List.mem_toFinset, List.mem_map, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, by tauto, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, by tauto, rfl⟩
theorem cycleEdges_rotate (l : List V) (i : ℕ) : cycleEdges (l.rotate i) = cycleEdges l := by
  induction i with
  | zero => simp
  | succ i ih => rw [← List.rotate_rotate, cycleEdges_rotate_one, ih]
end PTSP.A2

end
section
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
set_option linter.unusedSectionVars false
theorem nodup_of_card {α : Type} [DecidableEq α] (l : List α) (h : l.toFinset.card = l.length) :
    l.Nodup := by
  have := (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset α))).1
  simpa using this (by simpa using h)
theorem pairsOf_append_cons {α : Type} (A : List α) (b : α) (M : List α) :
    pairsOf (A ++ b :: M) = pairsOf (A ++ [b]) ++ pairsOf (b :: M) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    cases A with
    | nil => simp
    | cons a' A =>
      simp only [List.cons_append, pairsOf_cons_cons, List.cons_append] at ih ⊢
      rw [ih]
theorem pairsOf_fst {α : Type} (a : α) (L : List α) :
    (pairsOf (a :: L)).map Prod.fst = (a :: L).dropLast := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih => simp only [pairsOf_cons_cons, List.map_cons, ih]; simp
theorem mem_fst_pairsOf {α : Type} (L : List α) (c : α) (x : α) (hx : x ∈ L) :
    ∃ p ∈ pairsOf (L ++ [c]), p.1 = x := by
  rcases L with _ | ⟨a, L⟩
  · simp at hx
  · have h := pairsOf_fst a (L ++ [c])
    rw [show a :: (L ++ [c]) = a :: L ++ [c] by simp, List.dropLast_concat] at h
    rw [← h] at hx
    simpa using hx
variable {V W : Type} [DecidableEq V] [DecidableEq W]
variable (S : Finset (Sym2 V)) (phi : V → W) (sub : Sym2 V → W)
def blk (p : V × V) : List W :=
  phi p.1 :: (if s(p.1, p.2) ∈ S then [sub s(p.1, p.2)] else [])
def insW (z : V) (xs : List V) : List W := (pairsOf (xs ++ [z])).flatMap (blk S phi sub)
def seg (p : V × V) : List (W × W) :=
  if s(p.1, p.2) ∈ S then [(phi p.1, sub s(p.1, p.2)), (sub s(p.1, p.2), phi p.2)]
  else [(phi p.1, phi p.2)]
def segSet (a b : V) : Finset (Sym2 W) :=
  if s(a, b) ∈ S then {s(phi a, sub s(a, b)), s(sub s(a, b), phi b)} else {s(phi a, phi b)}
theorem segSet_comm (a b : V) : segSet S phi sub a b = segSet S phi sub b a := by
  unfold segSet
  rw [Sym2.eq_swap (a := b) (b := a)]
  split_ifs
  · ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl) <;> simp [Sym2.eq_swap]
  · ext x; simp only [Finset.mem_singleton]; rw [Sym2.eq_swap]
def liftE : Sym2 V → Finset (Sym2 W) :=
  Sym2.lift ⟨segSet S phi sub, segSet_comm S phi sub⟩
@[simp] theorem liftE_mk (a b : V) : liftE S phi sub s(a, b) = segSet S phi sub a b := rfl
theorem insW_single (z x : V) : insW S phi sub z [x] = blk S phi sub (x, z) := by
  simp [insW]
theorem insW_cons_cons (z x y : V) (rest : List V) :
    insW S phi sub z (x :: y :: rest) = blk S phi sub (x, y) ++ insW S phi sub z (y :: rest) := by
  simp only [insW, List.cons_append, pairsOf_cons_cons, List.flatMap_cons]
theorem insW_head (z x : V) (rest : List V) :
    ∃ M, insW S phi sub z (x :: rest) = phi x :: M := by
  cases rest with
  | nil => rw [insW_single]; exact ⟨_, rfl⟩
  | cons y rest => rw [insW_cons_cons]; exact ⟨_, rfl⟩
theorem blk_seg (p : V × V) :
    pairsOf (blk S phi sub p ++ [phi p.2]) = seg S phi sub p := by
  unfold blk seg
  split_ifs <;> rfl
theorem pairs_insW (z : V) (xs : List V) (hxs : xs ≠ []) :
    pairsOf (insW S phi sub z xs ++ [phi z]) = (pairsOf (xs ++ [z])).flatMap (seg S phi sub) := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons x rest ih =>
    cases rest with
    | nil => rw [insW_single, blk_seg]; simp
    | cons y rest =>
      rw [insW_cons_cons]
      obtain ⟨M, hM⟩ := insW_head S phi sub z y rest
      have ih' := ih (by simp)
      rw [hM] at ih' ⊢
      rw [List.append_assoc, List.cons_append, pairsOf_append_cons,
        show (blk S phi sub (x, y) ++ [phi y]) = blk S phi sub (x, y) ++ [phi (x, y).2] from rfl,
        blk_seg, ← List.cons_append, ih']
      simp [List.cons_append, pairsOf_cons_cons, List.flatMap_cons]
theorem segSet_eq (p : V × V) :
    ((seg S phi sub p).map (fun q => s(q.1, q.2))).toFinset = segSet S phi sub p.1 p.2 := by
  unfold seg segSet
  split_ifs <;> simp
theorem E1 (x0 : V) (t : List V) :
    cycleEdges (insW S phi sub x0 (x0 :: t)) = (cycleEdges (x0 :: t)).biUnion (liftE S phi sub) := by
  obtain ⟨M, hM⟩ := insW_head S phi sub x0 x0 t
  rw [hM, cycleEdges_pairs, ← hM, pairs_insW S phi sub x0 _ (by simp), cycleEdges_pairs]
  ext f
  simp only [List.mem_toFinset, List.mem_map, List.mem_flatMap, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, ⟨p, hp, hq⟩, rfl⟩
    refine ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, ?_⟩
    rw [liftE_mk, ← segSet_eq]
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨q, hq, rfl⟩
  · rintro ⟨e, ⟨p, hp, rfl⟩, hf⟩
    rw [liftE_mk, ← segSet_eq] at hf
    simp only [List.mem_toFinset, List.mem_map] at hf
    obtain ⟨q, hq, rfl⟩ := hf
    exact ⟨q, ⟨p, hp, hq⟩, rfl⟩
theorem mem_insW (z : V) (xs : List V) (y : W) :
    y ∈ insW S phi sub z xs ↔ ∃ p ∈ pairsOf (xs ++ [z]),
      y = phi p.1 ∨ (s(p.1, p.2) ∈ S ∧ y = sub s(p.1, p.2)) := by
  unfold insW blk
  simp only [List.mem_flatMap, List.mem_cons]
  constructor
  · rintro ⟨p, hp, hy⟩
    refine ⟨p, hp, ?_⟩
    rcases hy with hy | hy
    · exact Or.inl hy
    · split_ifs at hy with h
      · exact Or.inr ⟨h, by simpa using hy⟩
      · simp at hy
  · rintro ⟨p, hp, hy⟩
    refine ⟨p, hp, ?_⟩
    rcases hy with hy | ⟨h, hy⟩
    · exact Or.inl hy
    · right; rw [if_pos h]; simpa using hy
theorem nodup_insW (x0 : V) (t : List V) (hnd : (x0 :: t).Nodup) (h3 : 3 ≤ (x0 :: t).length)
    (hphi : Function.Injective phi)
    (hsub : ∀ e ∈ S, ∀ e' ∈ S, sub e = sub e' → e = e')
    (hdis : ∀ v, ∀ e ∈ S, phi v ≠ sub e) :
    (insW S phi sub x0 (x0 :: t)).Nodup := by
  set L := pairsOf (x0 :: t ++ [x0]) with hL
  have hfst : L.map Prod.fst = x0 :: t := by
    rw [hL, show x0 :: t ++ [x0] = x0 :: (t ++ [x0]) by simp, pairsOf_fst,
      show x0 :: (t ++ [x0]) = x0 :: t ++ [x0] by simp, List.dropLast_concat]
  have hedge : (L.map (fun p => s(p.1, p.2))).Nodup := by
    apply nodup_of_card
    rw [hL, ← cycleEdges_pairs, card_cycleEdges _ hnd h3, List.length_map, length_pairsOf]
    simp
  have p1 : L.Pairwise (fun p q => p.1 ≠ q.1) := by
    have := hnd; rw [← hfst] at this; exact List.pairwise_map.1 this
  have p2 : L.Pairwise (fun p q => s(p.1, p.2) ≠ s(q.1, q.2)) := List.pairwise_map.1 hedge
  unfold insW
  rw [List.nodup_flatMap]
  constructor
  · intro p _
    unfold blk
    split_ifs with h
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact hdis _ _ h
    · simp
  · refine (p1.and p2).imp ?_
    rintro p q ⟨h1, h2⟩
    unfold Function.onFun blk
    rw [List.disjoint_left]
    intro y hy hy'
    simp only [List.mem_cons] at hy hy'
    split_ifs at hy hy' with hp hq hq <;> simp only [List.mem_singleton, List.not_mem_nil,
      or_false] at hy hy'
    all_goals first
      | (rcases hy with rfl | rfl <;> rcases hy' with h' | h')
      | (rcases hy with rfl | rfl)
      | (rcases hy' with h' | h')
      | skip
    all_goals first
      | exact h1 (hphi (by assumption))
      | exact h1 (hphi hy'.symm)
      | exact h1 (hphi (hy.symm.trans hy'))
      | exact hdis _ _ hq (by assumption)
      | exact hdis _ _ hq h'
      | exact hdis _ _ hp h'.symm
      | exact hdis _ _ hp (hy'.symm)
      | exact h2 (hsub _ hp _ hq h')
      | skip
end PTSP.A2

end
section
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
set_option linter.unusedSectionVars false
variable {V W : Type} [DecidableEq V] [DecidableEq W]
variable (S : Finset (Sym2 V)) (phi : V → W) (sub : Sym2 V → W) (piK : W → Option V)
  (Adj : W → W → Prop) (z : V)
theorem dec_eq
    (hcov : ∀ x : W, (∃ v, x = phi v) ∨ ∃ e ∈ S, x = sub e)
    (hpk1 : ∀ v, piK (phi v) = some v)
    (hpk2 : ∀ e ∈ S, piK (sub e) = none)
    (hpp : ∀ u v, Adj (phi u) (phi v) → s(u, v) ∉ S)
    (hps : ∀ u e, e ∈ S → Adj (phi u) (sub e) → u ∈ e)
    (hsp : ∀ e u, e ∈ S → Adj (sub e) (phi u) → u ∈ e)
    (hss : ∀ e e', e ∈ S → e' ∈ S → ¬ Adj (sub e) (sub e'))
    (hz : ∀ e ∈ S, z ∉ e) :
    ∀ n (l : List W), l.length = n → (∃ v, l.head? = some (phi v)) → l.Nodup →
      List.IsChain Adj (l ++ [phi z]) → l = insW S phi sub z (l.filterMap piK) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hl hhead hnd hch
  rcases l with _ | ⟨x, l⟩
  · simp at hhead
  obtain ⟨v, hv⟩ := hhead
  simp only [List.head?_cons, Option.some.injEq] at hv
  subst hv
  rcases l with _ | ⟨y, l⟩
  · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
    have h1 := hpp _ _ hch.1
    simp only [List.filterMap_cons, hpk1, List.filterMap_nil, insW_single, blk, if_neg h1]
  rcases hcov y with ⟨u, rfl⟩ | ⟨e, he, rfl⟩
  · simp only [List.cons_append, List.isChain_cons_cons] at hch
    have h1 := hpp _ _ hch.1
    have ih' := ih (n - 1) (by simp at hl; omega) (phi u :: l) (by simp at hl ⊢; omega)
      ⟨u, rfl⟩ (List.nodup_cons.1 hnd).2 (by simpa using hch.2)
    simp only [List.filterMap_cons, hpk1] at ih' ⊢
    rw [insW_cons_cons, ← ih']
    simp [blk, if_neg h1]
  · rcases l with _ | ⟨y2, l⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
      exact absurd (hsp _ _ he hch.2.1) (hz e he)
    rcases hcov y2 with ⟨u, rfl⟩ | ⟨e', he', rfl⟩
    · simp only [List.cons_append, List.isChain_cons_cons] at hch
      have hv := hps _ _ he hch.1
      have hu := hsp _ _ he hch.2.1
      have hvu : v ≠ u := by
        rintro rfl
        simp at hnd
      have hee : e = s(v, u) := (Sym2.mem_and_mem_iff hvu).1 ⟨hv, hu⟩
      have ih' := ih (n - 2) (by simp at hl; omega) (phi u :: l) (by simp at hl ⊢; omega)
        ⟨u, rfl⟩ (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2 (by simpa using hch.2.2)
      simp only [List.filterMap_cons, hpk1, hpk2 e he] at ih' ⊢
      rw [insW_cons_cons, ← ih']
      subst hee
      simp [blk, if_pos he]
    · simp only [List.cons_append, List.isChain_cons_cons] at hch
      exact absurd hch.2.1 (hss _ _ he he')
end PTSP.A2

end
section
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
set_option linter.unusedSectionVars false
variable {m k : ℕ}
def SS (H : Finset (Sym2 (Vertex m k))) : Finset (Sym2 (Vertex m k)) :=
  H.filter (fun e => ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e)
def Nb (H : Finset (Sym2 (Vertex m k))) (r : Fin k) : Finset (Fin m) :=
  Finset.univ.filter (fun l => s(Sum.inl l, Sum.inr r) ∈ H)
theorem edge_cases {G : SimpleGraph (Vertex m k)} (hG : SectionGraph G) {e : Sym2 (Vertex m k)}
    (he : e ∈ G.edgeSet) :
    (∃ l l', e = s(Sum.inl l, Sum.inl l')) ∨ ∃ l r, e = s(Sum.inl l, Sum.inr r) := by
  induction e using Sym2.ind with
  | _ u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  rcases u with a | a <;> rcases v with b | b
  · exact Or.inl ⟨a, b, rfl⟩
  · exact Or.inr ⟨a, b, rfl⟩
  · exact Or.inr ⟨b, a, Sym2.eq_swap⟩
  · exact absurd he (hG.1 a b)
theorem inl_ne_inr (l : Fin m) (r : Fin k) : (Sum.inl l : Vertex m k) ≠ Sum.inr r := by simp
theorem cross_inj (l : Fin m) : Function.Injective (fun r : Fin k => s((Sum.inl l : Vertex m k), Sum.inr r)) := by
  intro r r' h
  simpa [Sym2.eq_iff] using h
theorem cross_inj' (r : Fin k) : Function.Injective (fun l : Fin m => s((Sum.inl l : Vertex m k), Sum.inr r)) := by
  intro l l' h
  simpa [Sym2.eq_iff] using h
variable {G : SimpleGraph (Vertex m k)} (hG : SectionGraph G)
theorem cross_at_l {T : Finset (Sym2 (Vertex m k))} (l : Fin m) :
    (T.filter (fun e => (Sum.inl l : Vertex m k) ∈ e)).filter
        (fun e => ¬ ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e) =
      (Finset.univ.filter (fun r => s(Sum.inl l, Sum.inr r) ∈ T)).image
        (fun r : Fin k => s((Sum.inl l : Vertex m k), Sum.inr r)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨heT, hl⟩, hr⟩
    push Not at hr
    obtain ⟨r, hr⟩ := hr
    have := (Sym2.mem_and_mem_iff (inl_ne_inr l r)).1 ⟨hl, hr⟩
    subst this
    exact ⟨r, heT, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨⟨hr, by simp⟩, ?_⟩
    push Not
    exact ⟨r, by simp⟩
theorem cnt {T : Finset (Sym2 (Vertex m k))} (hT : IsTour G T) (l : Fin m) :
    (Finset.univ.filter (fun r => s(Sum.inl l, Sum.inr r) ∈ T)).card +
      ((SS T).filter (fun e => (Sum.inl l : Vertex m k) ∈ e)).card = 2 := by
  have h2 := tour_deg hT (Sum.inl l)
  rw [← Finset.card_filter_add_card_filter_not
    (s := T.filter (fun e => (Sum.inl l : Vertex m k) ∈ e))
    (fun e => ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e)] at h2
  rw [cross_at_l, Finset.card_image_of_injective _ (cross_inj l)] at h2
  have : (T.filter (fun e => (Sum.inl l : Vertex m k) ∈ e)).filter
      (fun e => ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e) =
      (SS T).filter (fun e => (Sum.inl l : Vertex m k) ∈ e) := by
    unfold SS; rw [Finset.filter_filter, Finset.filter_filter]
    congr 1; ext e; tauto
  rw [this] at h2
  omega
include hG in
theorem edges_at_r {T : Finset (Sym2 (Vertex m k))} (hT : IsTour G T) (r : Fin k) :
    T.filter (fun e => (Sum.inr r : Vertex m k) ∈ e) =
      (Nb T r).image (fun l : Fin m => s((Sum.inl l : Vertex m k), Sum.inr r)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_image, Nb, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨heT, hr⟩
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hr
    have hadj := tour_sub hT heT
    rw [SimpleGraph.mem_edgeSet] at hadj
    rcases x with l | r'
    · exact ⟨l, by rw [Sym2.eq_swap]; exact heT, Sym2.eq_swap⟩
    · exact absurd hadj (hG.1 r r')
  · rintro ⟨l, hl, rfl⟩
    exact ⟨hl, by simp⟩
include hG in
theorem cardNb {T : Finset (Sym2 (Vertex m k))} (hT : IsTour G T) (r : Fin k) :
    (Nb T r).card = 2 := by
  have h := tour_deg hT (Sum.inr r)
  rwa [edges_at_r hG hT, Finset.card_image_of_injective _ (cross_inj' r)] at h
include hG in
theorem card_SS {T : Finset (Sym2 (Vertex m k))} (hT : IsTour G T) :
    (SS T).card + 2 * k = m + k := by
  have hc := tour_card hT
  simp only [Fintype.card_sum, Fintype.card_fin] at hc
  rw [← hc, ← Finset.card_filter_add_card_filter_not (s := T)
    (fun e => ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e)]
  unfold SS
  congr 1
  have : T.filter (fun e => ¬ ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e) =
      Finset.univ.biUnion (fun r : Fin k => T.filter (fun e => (Sum.inr r : Vertex m k) ∈ e)) := by
    ext e; simp
  rw [this, Finset.card_biUnion]
  · simp only [tour_deg hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  · intro r _ r' _ hrr'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_filter] at he he'
    have := (Sym2.mem_and_mem_iff (by simpa using hrr')).1 ⟨he.2, he'.2⟩
    subst this
    have hadj := tour_sub hT he.1
    rw [SimpleGraph.mem_edgeSet] at hadj
    exact hG.1 r r' hadj
end PTSP.A2

end
section
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
variable {m k : ℕ} (H : Finset (Sym2 (Vertex m k))) (eY : Fin m ≃ Fin k ⊕ {e // e ∈ SS H})
  (ρ : Fin m → Fin k)
def phi : Vertex m k → Vertex m m := Sum.elim Sum.inl (fun r => Sum.inr (eY.symm (Sum.inl r)))
def sub [NeZero m] : Sym2 (Vertex m k) → Vertex m m := fun e =>
  if h : e ∈ SS H then Sum.inr (eY.symm (Sum.inr ⟨e, h⟩)) else Sum.inl 0
def piK : Vertex m m → Option (Vertex m k) :=
  Sum.elim (fun l => some (Sum.inl l))
    (fun y => Sum.elim (fun r => some (Sum.inr r)) (fun _ => none) (eY y))
def Rk (j y : Fin m) : Prop :=
  Sum.elim (fun r => s(Sum.inl j, Sum.inr r) ∈ H ∨ ρ j = r)
    (fun t : {e // e ∈ SS H} => (Sum.inl j : Vertex m k) ∈ t.1) (eY y)
def Kr (x y : Vertex m m) : Prop := ∃ j y', x = Sum.inl j ∧ y = Sum.inr y' ∧ Rk H eY ρ j y'
def Kg : SimpleGraph (Vertex m m) := SimpleGraph.fromRel (Kr H eY ρ)
theorem Kg_adj (x y : Vertex m m) : (Kg H eY ρ).Adj x y ↔
    (∃ j y', x = Sum.inl j ∧ y = Sum.inr y' ∧ Rk H eY ρ j y') ∨
    (∃ j y', y = Sum.inl j ∧ x = Sum.inr y' ∧ Rk H eY ρ j y') := by
  unfold Kg Kr
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨j, y', rfl, rfl, _⟩ | ⟨j, y', rfl, rfl, _⟩ <;> simp
theorem Kg_lr (j y : Fin m) : (Kg H eY ρ).Adj (Sum.inl j) (Sum.inr y) ↔ Rk H eY ρ j y := by
  rw [Kg_adj]
  constructor
  · rintro (⟨j', y', h1, h2, h⟩ | ⟨j', y', h1, h2, h⟩)
    · simp only [Sum.inl.injEq, Sum.inr.injEq] at h1 h2; subst h1 h2; exact h
    · simp at h1
  · intro h; exact Or.inl ⟨j, y, rfl, rfl, h⟩
theorem Kg_ll (j j' : Fin m) : ¬ (Kg H eY ρ).Adj (Sum.inl j) (Sum.inl j') := by
  rw [Kg_adj]; rintro (⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩) <;> simp at h
theorem Kg_rr (y y' : Fin m) : ¬ (Kg H eY ρ).Adj (Sum.inr y) (Sum.inr y') := by
  rw [Kg_adj]; rintro (⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩) <;> simp at h
theorem Rk_l (j : Fin m) (r : Fin k) :
    Rk H eY ρ j (eY.symm (Sum.inl r)) ↔ (s(Sum.inl j, Sum.inr r) ∈ H ∨ ρ j = r) := by
  simp [Rk]
theorem Rk_r (j : Fin m) (e : Sym2 (Vertex m k)) (he : e ∈ SS H) :
    Rk H eY ρ j (eY.symm (Sum.inr ⟨e, he⟩)) ↔ (Sum.inl j : Vertex m k) ∈ e := by
  simp [Rk]
theorem sub_of_mem [NeZero m] {e : Sym2 (Vertex m k)} (he : e ∈ SS H) :
    sub H eY e = Sum.inr (eY.symm (Sum.inr ⟨e, he⟩)) := by
  simp [sub, he]
theorem phi_inj : Function.Injective (phi H eY) := by
  intro u v h
  rcases u with a | a <;> rcases v with b | b <;> simp [phi] at h ⊢ <;> exact h
theorem sub_inj [NeZero m] : ∀ e ∈ SS H, ∀ e' ∈ SS H, sub H eY e = sub H eY e' → e = e' := by
  intro e he e' he' h
  rw [sub_of_mem H eY he, sub_of_mem H eY he'] at h
  simpa using h
theorem phi_ne_sub [NeZero m] : ∀ v, ∀ e ∈ SS H, phi H eY v ≠ sub H eY e := by
  intro v e he h
  rw [sub_of_mem H eY he] at h
  rcases v with a | a <;> simp [phi] at h
theorem hcov [NeZero m] : ∀ x : Vertex m m, (∃ v, x = phi H eY v) ∨ ∃ e ∈ SS H, x = sub H eY e := by
  intro x
  rcases x with l | y
  · exact Or.inl ⟨Sum.inl l, rfl⟩
  · rcases h : eY y with r | t
    · left; refine ⟨Sum.inr r, ?_⟩
      simp only [phi, Sum.elim_inr, Sum.inr.injEq]
      rw [← h]; simp
    · right; refine ⟨t.1, t.2, ?_⟩
      rw [sub_of_mem H eY t.2]
      simp only [Sum.inr.injEq]
      rw [← h]; simp
theorem hpk1 : ∀ v, piK H eY (phi H eY v) = some v := by
  intro v; rcases v with a | a <;> simp [piK, phi]
theorem hpk2 [NeZero m] : ∀ e ∈ SS H, piK H eY (sub H eY e) = none := by
  intro e he; rw [sub_of_mem H eY he]; simp [piK]
theorem piK_some (x : Vertex m m) (v : Vertex m k) (h : piK H eY x = some v) : x = phi H eY v := by
  rcases x with l | y
  · simp only [piK, Sum.elim_inl, Option.some.injEq] at h; subst h; rfl
  · rcases hy : eY y with r | t
    · simp only [piK, Sum.elim_inr, hy, Sum.elim_inl, Option.some.injEq] at h
      subst h
      simp only [phi, Sum.elim_inr, Sum.inr.injEq]
      rw [← hy]; simp
    · simp [piK, hy] at h
theorem hpp : ∀ u v, (Kg H eY ρ).Adj (phi H eY u) (phi H eY v) → s(u, v) ∉ SS H := by
  intro u v hadj hS
  simp only [SS, Finset.mem_filter] at hS
  rcases u with a | a <;> rcases v with b | b
  · exact Kg_ll H eY ρ a b hadj
  · exact hS.2 b (by simp)
  · exact hS.2 a (by simp)
  · exact Kg_rr H eY ρ _ _ hadj
theorem hps [NeZero m] : ∀ u e, e ∈ SS H → (Kg H eY ρ).Adj (phi H eY u) (sub H eY e) → u ∈ e := by
  intro u e he hadj
  rw [sub_of_mem H eY he] at hadj
  rcases u with a | a
  · exact (Rk_r H eY ρ a e he).1 ((Kg_lr H eY ρ _ _).1 hadj)
  · exact absurd hadj (Kg_rr H eY ρ _ _)
theorem hsp [NeZero m] : ∀ e u, e ∈ SS H → (Kg H eY ρ).Adj (sub H eY e) (phi H eY u) → u ∈ e :=
  fun e u he hadj => hps H eY ρ u e he hadj.symm
theorem hss [NeZero m] : ∀ e e', e ∈ SS H → e' ∈ SS H → ¬ (Kg H eY ρ).Adj (sub H eY e) (sub H eY e') := by
  intro e e' he he'
  rw [sub_of_mem H eY he, sub_of_mem H eY he']
  exact Kg_rr H eY ρ _ _
theorem hbip : ∀ x y, (Kg H eY ρ).Adj x y →
    (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r) := by
  intro x y h
  rcases (Kg_adj H eY ρ x y).1 h with ⟨j, y', h1, h2, _⟩ | ⟨j, y', h1, h2, _⟩
  · exact Or.inl ⟨j, y', h1, h2⟩
  · exact Or.inr ⟨j, y', h1, h2⟩
theorem Kdeg {G : SimpleGraph (Vertex m k)} (hT : IsTour G H)
    (hρ : ∀ j, s(Sum.inl j, Sum.inr (ρ j)) ∉ H) (j : Fin m) :
    (Kg H eY ρ).degree (Sum.inl j) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : (Kg H eY ρ).neighborFinset (Sum.inl j) =
      (Finset.univ.filter (fun y => Rk H eY ρ j y)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    rcases x with l | y
    · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
      exact Kg_ll H eY ρ j l
    · rw [Kg_lr]; simp
  rw [hN, Finset.card_map, Finset.card_filter]
  rw [← Equiv.sum_comp eY.symm, Fintype.sum_sum_type]
  simp only [Rk, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ r : Fin k, (if s(Sum.inl j, Sum.inr r) ∈ H ∨ ρ j = r then 1 else 0) =
      (if s((Sum.inl j : Vertex m k), Sum.inr r) ∈ H then 1 else 0) + (if ρ j = r then 1 else 0) := by
    intro r
    by_cases ha : s((Sum.inl j : Vertex m k), Sum.inr r) ∈ H
    · have : ρ j ≠ r := by rintro rfl; exact hρ j ha
      simp [ha, this]
    · by_cases hb : ρ j = r <;> simp [ha, hb]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_coe_sort (SS H) (fun e => if (Sum.inl j : Vertex m k) ∈ e then 1 else 0),
    ← Finset.card_filter, ← Finset.card_filter]
  have := cnt (G := G) hT j
  omega
end
end PTSP.A2

end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PTSP.A1
open ProportionalTSP.Exact
section general
variable {V : Type} [DecidableEq V]
theorem len_rot1 (xs : List V) : (xs.drop 1 ++ xs.take 1).length = xs.length := by
  rcases xs with _ | ⟨a, t⟩ <;> simp
theorem getD_rot1 (xs : List V) (d : V) (i : ℕ) (hi : i < xs.length) :
    (xs.drop 1 ++ xs.take 1).getD i d = xs.getD ((i + 1) % xs.length) d := by
  have hL : 1 ≤ xs.length := by omega
  rw [← List.rotate_eq_drop_append_take hL]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_rotate,
    List.getD_eq_getElem]
theorem mem_cycleEdges (xs : List V) (d : V) (e : Sym2 V) :
    e ∈ cycleEdges xs ↔
      ∃ i < xs.length, e = s(xs.getD i d, xs.getD ((i + 1) % xs.length) d) := by
  unfold cycleEdges
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [List.mem_iff_getElem] at hab
    obtain ⟨i, hi, hget⟩ := hab
    have hi' : i < xs.length := by simp [len_rot1] at hi; omega
    refine ⟨i, hi', ?_⟩
    rw [List.getElem_zip] at hget
    simp only [Prod.mk.injEq] at hget
    obtain ⟨h1, h2⟩ := hget
    rw [← h1, ← h2, ← getD_rot1 xs d i hi', List.getD_eq_getElem, List.getD_eq_getElem]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(xs.getD i d, xs.getD ((i + 1) % xs.length) d), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [len_rot1]; omega, ?_⟩
    rw [List.getElem_zip, ← getD_rot1 xs d i hi, List.getD_eq_getElem, List.getD_eq_getElem]
theorem mod_succ_add (i j L : ℕ) : ((i + 1) % L + j) % L = ((i + j) % L + 1) % L := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod]; ring_nf
theorem exists_mod_preimage (i' j L : ℕ) (hi' : i' < L) : ∃ i < L, (i + j) % L = i' := by
  have hL : 0 < L := by omega
  refine ⟨(i' + (L - j % L)) % L, Nat.mod_lt _ hL, ?_⟩
  rw [Nat.mod_add_mod]
  have hr : j % L < L := Nat.mod_lt _ hL
  have : i' + (L - j % L) + j = i' + L * (j / L + 1) := by
    have := Nat.mod_add_div j L
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
theorem cycleEdges_rotate (xs : List V) (j : ℕ) : cycleEdges (xs.rotate j) = cycleEdges xs := by
  rcases xs with _ | ⟨d, t⟩
  · simp
  set xs := d :: t with hxs
  have hL : 0 < xs.length := by simp [xs]
  ext e
  rw [mem_cycleEdges _ d, mem_cycleEdges _ d, List.length_rotate]
  have key : ∀ i < xs.length, (xs.rotate j).getD i d = xs.getD ((i + j) % xs.length) d := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_rotate, List.getD_eq_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i + j) % xs.length, Nat.mod_lt _ hL, ?_⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL), mod_succ_add]
  · rintro ⟨i', hi', rfl⟩
    obtain ⟨i, hi, hij⟩ := exists_mod_preimage i' j xs.length hi'
    refine ⟨i, hi, ?_⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL), mod_succ_add, hij]
theorem cycleEdges_reverse (xs : List V) : cycleEdges xs.reverse = cycleEdges xs := by
  rcases xs with _ | ⟨d, t⟩
  · simp
  set xs := d :: t with hxs
  have hL : 0 < xs.length := by simp [xs]
  ext e
  rw [mem_cycleEdges _ d, mem_cycleEdges _ d, List.length_reverse]
  have key : ∀ i < xs.length, xs.reverse.getD i d = xs.getD (xs.length - 1 - i) d := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse, List.getD_eq_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL)]
    by_cases h : i + 1 < xs.length
    · refine ⟨xs.length - 2 - i, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : xs.length - 2 - i + 1 < xs.length),
        Sym2.eq_swap]
      congr 2 <;> omega
    · have : i = xs.length - 1 := by omega
      subst this
      refine ⟨xs.length - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hL, Nat.mod_self, Sym2.eq_swap]
      congr 2; omega
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i + 1 < xs.length
    · refine ⟨xs.length - 2 - i, by omega, ?_⟩
      rw [key _ (by omega), key _ (Nat.mod_lt _ hL),
        Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : xs.length - 2 - i + 1 < xs.length),
        Sym2.eq_swap]
      congr 2 <;> omega
    · have : i = xs.length - 1 := by omega
      subst this
      refine ⟨xs.length - 1, by omega, ?_⟩
      rw [key _ (by omega), key _ (Nat.mod_lt _ hL), Nat.sub_add_cancel hL, Nat.mod_self,
        Sym2.eq_swap]
      congr 2; omega
theorem nbr_of_mem_cycleEdges (xs : List V) (d : V) (hnd : xs.Nodup) (i : ℕ) (hi : i < xs.length)
    (b : V) (hb : s(xs.getD i d, b) ∈ cycleEdges xs) :
    b = xs.getD ((i + 1) % xs.length) d ∨
      b = xs.getD ((i + xs.length - 1) % xs.length) d := by
  have hL : 0 < xs.length := by omega
  have inj : ∀ a < xs.length, ∀ c < xs.length, xs.getD a d = xs.getD c d → a = c := by
    intro a ha c hc h
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hc] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 h
  rw [mem_cycleEdges _ d] at hb
  obtain ⟨j, hj, hj'⟩ := hb
  rcases Sym2.eq_iff.1 hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [inj _ hi _ hj h1]; exact h2
  · right
    have := inj _ hi _ (Nat.mod_lt _ hL) h1
    rw [h2]; congr 1
    by_cases hj1 : j + 1 < xs.length
    · rw [Nat.mod_eq_of_lt hj1] at this
      rw [this, show j + 1 + xs.length - 1 = j + xs.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    · have hj2 : j = xs.length - 1 := by omega
      rw [hj2, Nat.sub_add_cancel hL, Nat.mod_self] at this
      rw [this, hj2, show 0 + xs.length - 1 = xs.length - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
end general
section rotation
variable {V : Type}
def rot (p : List V) (i : ℕ) : List V := p.take (i + 1) ++ (p.drop (i + 1)).reverse
theorem rot_length (p : List V) (i : ℕ) (hi : i < p.length) : (rot p i).length = p.length := by
  simp [rot]; omega
theorem rot_perm (p : List V) (i : ℕ) : (rot p i).Perm p := by
  unfold rot
  calc (p.take (i + 1) ++ (p.drop (i + 1)).reverse).Perm (p.take (i + 1) ++ p.drop (i + 1)) :=
        (List.perm_append_left_iff _).2 (List.reverse_perm _)
    _ = p := List.take_append_drop _ _
theorem getD_rot (p : List V) (d : V) (i j : ℕ) (hi : i < p.length) (hj : j < p.length) :
    (rot p i).getD j d = p.getD (if j ≤ i then j else p.length + i - j) d := by
  have hl := rot_length p i hi
  rw [List.getD_eq_getElem _ _ (by omega)]
  unfold rot
  split_ifs with h
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getD_eq_getElem]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_reverse, List.getElem_drop,
      List.getD_eq_getElem _ _ (by omega)]
    congr 1
    simp only [List.length_drop, List.length_take]
    omega
theorem rot_rot (p : List V) (i : ℕ) (hi : i < p.length) : rot (rot p i) i = p := by
  have hl := rot_length p i hi
  have hl2 : (rot (rot p i) i).length = p.length := by
    rw [rot_length _ i (by omega), hl]
  rcases p with _ | ⟨d, t⟩
  · simp at hi
  apply List.ext_getElem hl2
  intro j h1 h2
  rw [← List.getD_eq_getElem _ d h1, ← List.getD_eq_getElem _ d h2,
    getD_rot _ d i j (by omega) (by omega)]
  split_ifs with hj
  · rw [getD_rot _ d i j hi h2, if_pos hj]
  · rw [hl, getD_rot _ d i _ hi (by omega), if_neg (by omega)]
    congr 1; omega
end rotation
section main
open scoped Classical
variable {h : ℕ} (K : SimpleGraph (Vertex h h))
def IsHP (y0 x0 : Vertex h h) (p : List (Vertex h h)) : Prop :=
  p.Nodup ∧ p.length = 2 * h ∧
    (∀ i, i + 1 < p.length → K.Adj (p.getD i y0) (p.getD (i + 1) y0)) ∧
    p.getD 0 y0 = y0 ∧ p.getD 1 y0 = x0
def lastV (y0 : Vertex h h) (p : List (Vertex h h)) : Vertex h h := p.getD (p.length - 1) y0
def Valid (y0 : Vertex h h) (p : List (Vertex h h)) (i : ℕ) : Prop :=
  1 ≤ i ∧ i + 3 ≤ p.length ∧ K.Adj (lastV y0 p) (p.getD i y0)
variable {K}
theorem getD_inj {p : List (Vertex h h)} (d : Vertex h h) (hnd : p.Nodup) {a c : ℕ}
    (ha : a < p.length) (hc : c < p.length) (h : p.getD a d = p.getD c d) : a = c := by
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hc] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h
theorem isHP_rot {y0 x0 : Vertex h h} {p : List (Vertex h h)} (hp : IsHP K y0 x0 p) {i : ℕ}
    (hv : Valid K y0 p i) : IsHP K y0 x0 (rot p i) := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  obtain ⟨hi1, hi3, hiv⟩ := hv
  have hiL : i < p.length := by omega
  have hl := rot_length p i hiL
  refine ⟨(rot_perm p i).nodup_iff.2 hnd, by omega, ?_, ?_, ?_⟩
  · intro j hj
    rw [getD_rot p y0 i j hiL (by omega), getD_rot p y0 i (j + 1) hiL (by omega)]
    by_cases hji : j + 1 ≤ i
    · rw [if_pos (by omega), if_pos hji]; exact hadj j (by omega)
    · by_cases hji' : j = i
      · subst hji'
        rw [if_pos le_rfl, if_neg (by omega)]
        unfold lastV at hiv
        rw [show p.length + j - (j + 1) = p.length - 1 by omega]
        exact hiv.symm
      · rw [if_neg (by omega), if_neg (by omega)]
        have := hadj (p.length + i - (j + 1)) (by omega)
        rw [show p.length + i - (j + 1) + 1 = p.length + i - j by omega] at this
        exact this.symm
  · rw [getD_rot p y0 i 0 hiL (by omega), if_pos (by omega)]; exact h0
  · rw [getD_rot p y0 i 1 hiL (by omega), if_pos (by omega)]; exact h1
theorem lastV_rot {y0 : Vertex h h} {p : List (Vertex h h)} {i : ℕ} (hi : i + 3 ≤ p.length) :
    lastV y0 (rot p i) = p.getD (i + 1) y0 := by
  unfold lastV
  rw [rot_length p i (by omega), getD_rot p y0 i _ (by omega) (by omega), if_neg (by omega)]
  congr 1; omega
theorem valid_rot {y0 x0 : Vertex h h} {p : List (Vertex h h)} (hp : IsHP K y0 x0 p) {i : ℕ}
    (hv : Valid K y0 p i) : Valid K y0 (rot p i) i := by
  obtain ⟨hi1, hi3, hiv⟩ := hv
  have hiL : i < p.length := by omega
  refine ⟨hi1, by rw [rot_length p i hiL]; exact hi3, ?_⟩
  rw [lastV_rot hi3, getD_rot p y0 i i hiL hiL, if_pos le_rfl]
  exact (hp.2.2.1 i (by omega)).symm
variable (K)
abbrev PT (y0 x0 : Vertex h h) := {p : List (Vertex h h) // IsHP K y0 x0 p}
instance PT_finite (y0 x0 : Vertex h h) : Finite (PT K y0 x0) := by
  apply Finite.of_injective (fun p : PT K y0 x0 => (fun i : Fin (2 * h) => p.1.getD i y0))
  intro p q hpq
  apply Subtype.ext
  apply List.ext_getElem (by rw [p.2.2.1, q.2.2.1])
  intro j h1 h2
  have := congrFun hpq ⟨j, by rw [← p.2.2.1]; exact h1⟩
  simp only at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
noncomputable instance PT_fintype (y0 x0 : Vertex h h) : Fintype (PT K y0 x0) := Fintype.ofFinite _
def RG (y0 x0 : Vertex h h) : SimpleGraph (PT K y0 x0) where
  Adj p q := p ≠ q ∧ ∃ i, Valid K y0 p.1 i ∧ rot p.1 i = q.1
  symm := ⟨by
    rintro p q ⟨hne, i, hv, hr⟩
    refine ⟨hne.symm, i, ?_, ?_⟩
    · rw [← hr]; exact valid_rot p.2 hv
    · rw [← hr]; exact rot_rot _ _ (by have := hv.2.1; omega)⟩
  loopless := ⟨fun p h => h.1 rfl⟩
noncomputable def validSet (y0 : Vertex h h) (p : List (Vertex h h)) : Finset ℕ :=
  (Finset.range p.length).filter (Valid K y0 p)
variable {K}
theorem degree_RG {y0 x0 : Vertex h h} (p : PT K y0 x0) :
    (RG K y0 x0).degree p = (validSet K y0 p.1).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  have hnd := p.2.1
  apply Finset.card_bij
    (fun i hi => (⟨rot p.1 i, isHP_rot p.2 (Finset.mem_filter.1 hi).2⟩ : PT K y0 x0))
  · intro i hi
    have hv := (Finset.mem_filter.1 hi).2
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨?_, i, hv, rfl⟩
    intro heq
    have := congrArg (fun q : PT K y0 x0 => lastV y0 q.1) heq
    simp only at this
    rw [lastV_rot hv.2.1] at this
    unfold lastV at this
    have := getD_inj y0 hnd (by have := hv.2.1; omega) (by have := hv.2.1; omega) this
    have := hv.2.1; omega
  · intro i hi j hj heq
    have hvi := (Finset.mem_filter.1 hi).2
    have hvj := (Finset.mem_filter.1 hj).2
    have := congrArg (fun q : PT K y0 x0 => lastV y0 q.1) heq
    simp only at this
    rw [lastV_rot hvi.2.1, lastV_rot hvj.2.1] at this
    have := getD_inj y0 hnd (by have := hvi.2.1; omega) (by have := hvj.2.1; omega) this
    omega
  · intro q hq
    rw [SimpleGraph.mem_neighborFinset] at hq
    obtain ⟨_, i, hv, hr⟩ := hq
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hv.2.1; omega), hv⟩,
      Subtype.ext hr⟩
section counting
variable (hbip : ∀ x y, K.Adj x y →
      (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r))
include hbip
theorem adj_side {a b : Vertex h h} (hab : K.Adj a b) : a.isLeft = !b.isLeft := by
  rcases hbip a b hab with ⟨l, r, rfl, rfl⟩ | ⟨l, r, rfl, rfl⟩ <;> rfl
theorem side_HP {y0 x0 : Vertex h h} (hy0 : y0.isLeft = false) {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) : ∀ i < p.length, (p.getD i y0).isLeft = decide (i % 2 = 1) := by
  intro i
  induction i with
  | zero => intro _; rw [hp.2.2.2.1, hy0]; rfl
  | succ i ih =>
    intro hi
    have := adj_side hbip (hp.2.2.1 i hi)
    rw [ih (by omega)] at this
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have : (i + 1) % 2 = 1 := by omega
      simp_all
    · have : (i + 1) % 2 = 0 := by omega
      simp_all
theorem validSet_card (hdeg : ∀ x : Fin h, K.degree (.inl x) = 3) (hh : 3 ≤ h)
    {y0 x0 : Vertex h h} (hy0 : y0.isLeft = false) {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) :
    (validSet K y0 p).card = if K.Adj (lastV y0 p) y0 then 1 else 2 := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  set L := p.length with hL
  set v := lastV y0 p with hv
  have hvl : v.isLeft = true := by
    have := side_HP hbip hy0 ⟨hnd, hlen, hadj, h0, h1⟩ (L - 1) (by omega)
    show (p.getD (L - 1) y0).isLeft = true
    rw [this]; simp; omega
  obtain ⟨x, hx⟩ : ∃ x, v = Sum.inl x := by
    rcases hvv : v with x | y
    · exact ⟨x, rfl⟩
    · rw [hvv] at hvl; simp at hvl
  set J := (Finset.range L).filter (fun j => K.Adj v (p.getD j y0)) with hJ
  have hJcard : J.card = 3 := by
    rw [← hdeg x, ← hx, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun j _ => p.getD j y0)
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset]; exact (Finset.mem_filter.1 hj).2
    · intro a ha c hc heq
      exact getD_inj y0 hnd (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 hc).1) heq
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have hcard : p.toFinset.card = Fintype.card (Vertex h h) := by
        rw [List.toFinset_card_of_nodup hnd]; simp; omega
      have hmem : u ∈ p := by
        rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ _
      obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ hj, hju]; exact hu
      · rw [List.getD_eq_getElem _ _ hj, hju]
  have hpred : L - 2 ∈ J := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    have := hadj (L - 2) (by omega)
    rw [show L - 2 + 1 = L - 1 by omega] at this
    exact this.symm
  have hset : validSet K y0 p = (J.erase (L - 2)).erase 0 := by
    ext j
    simp only [validSet, Valid, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hJ]
    constructor
    · rintro ⟨hj, hj1, hj3, ha⟩
      exact ⟨by omega, by omega, hj, ha⟩
    · rintro ⟨hj0, hj2, hj, ha⟩
      refine ⟨hj, by omega, ?_, ha⟩
      by_contra hc
      have : j = L - 1 := by omega
      rw [this] at ha
      exact K.irrefl ha
  rw [hset, Finset.card_erase_eq_ite, Finset.card_erase_of_mem hpred, hJcard]
  have h0J : (0 ∈ J.erase (L - 2)) ↔ K.Adj v y0 := by
    simp only [Finset.mem_erase, hJ, Finset.mem_filter, Finset.mem_range, h0]
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨by omega, by omega, h⟩
  by_cases hA : K.Adj v y0
  · rw [if_pos (h0J.2 hA), if_pos hA]
  · rw [if_neg (fun h => hA (h0J.1 h)), if_neg hA]
end counting
section tours
theorem toFinset_univ_of_nodup {p : List (Vertex h h)} (hnd : p.Nodup) (hlen : p.length = 2 * h) :
    p.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup hnd]; simp; omega
theorem length_of_univ {p : List (Vertex h h)} (hnd : p.Nodup) (hu : p.toFinset = Finset.univ) :
    p.length = 2 * h := by
  rw [← List.toFinset_card_of_nodup hnd, hu, Finset.card_univ]; simp; omega
theorem tour_of_HP (hh : 3 ≤ h) {y0 x0 : Vertex h h} {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) (hl : K.Adj (lastV y0 p) y0) :
    IsTour K (cycleEdges p) ∧ s(y0, x0) ∈ cycleEdges p := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  refine ⟨⟨p, by omega, hnd, toFinset_univ_of_nodup hnd hlen, rfl, ?_⟩, ?_⟩
  · intro e he
    rw [mem_cycleEdges p y0] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [SimpleGraph.mem_edgeSet]
    by_cases hi1 : i + 1 < p.length
    · rw [Nat.mod_eq_of_lt hi1]; exact hadj i hi1
    · have : i = p.length - 1 := by omega
      subst this
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h0]; exact hl
  · rw [mem_cycleEdges p y0]
    refine ⟨0, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), h0, zero_add, h1]
theorem HP_eq_of_cycleEdges {y0 x0 : Vertex h h} {p q : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) (hq : IsHP K y0 x0 q) (he : cycleEdges p = cycleEdges q) : p = q := by
  have hlen : q.length = p.length := by rw [hp.2.1, hq.2.1]
  have key : ∀ i, i < p.length → q.getD i y0 = p.getD i y0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i, ih, hi with
      | 0, _, _ => rw [hp.2.2.2.1, hq.2.2.2.1]
      | 1, _, _ => rw [hp.2.2.2.2, hq.2.2.2.2]
      | j + 2, ih, hi =>
        have hm : s(q.getD (j + 1) y0, q.getD (j + 2) y0) ∈ cycleEdges p := by
          rw [he, mem_cycleEdges q y0]
          exact ⟨j + 1, by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩
        rw [ih (j + 1) (by omega) (by omega)] at hm
        rcases nbr_of_mem_cycleEdges p y0 hp.1 (j + 1) (by omega) _ hm with h1 | h1
        · rw [h1, Nat.mod_eq_of_lt (by omega)]
        · rw [show (j + 1 + p.length - 1) % p.length = j by
            rw [show j + 1 + p.length - 1 = j + p.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]] at h1
          rw [← ih j (by omega) (by omega)] at h1
          have := getD_inj y0 hq.1 (by omega) (by omega) h1
          omega
  apply List.ext_getElem hlen.symm
  intro i h1 h2
  rw [← List.getD_eq_getElem _ y0 h1, ← List.getD_eq_getElem _ y0 h2, key i h1]
theorem HP_of_list (hh : 3 ≤ h) {y0 x0 : Vertex h h} {ys : List (Vertex h h)} (hnd : ys.Nodup)
    (hlen : ys.length = 2 * h) (hH : ∀ e ∈ cycleEdges ys, e ∈ K.edgeSet) {j : ℕ} (hj : j < 2 * h)
    (hy : ys.getD j y0 = y0) (hx : ys.getD ((j + 1) % (2 * h)) y0 = x0) :
    IsHP K y0 x0 (ys.rotate j) ∧ K.Adj (lastV y0 (ys.rotate j)) y0 := by
  have hql : (ys.rotate j).length = 2 * h := by rw [List.length_rotate, hlen]
  have key : ∀ i < 2 * h, (ys.rotate j).getD i y0 = ys.getD ((i + j) % (2 * h)) y0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_rotate, List.getD_eq_getElem _ _ (by
      rw [hlen]; exact Nat.mod_lt _ (by omega))]
    simp [hlen]
  have hE : ∀ e ∈ cycleEdges (ys.rotate j), e ∈ K.edgeSet := by
    rw [cycleEdges_rotate]; exact hH
  have h0 : (ys.rotate j).getD 0 y0 = y0 := by
    rw [key 0 (by omega), zero_add, Nat.mod_eq_of_lt hj, hy]
  refine ⟨⟨(List.nodup_rotate).2 hnd, hql, ?_, h0, ?_⟩, ?_⟩
  · intro i hi
    have := hE s((ys.rotate j).getD i y0, (ys.rotate j).getD (i + 1) y0) (by
      rw [mem_cycleEdges _ y0]; exact ⟨i, by omega, by rw [Nat.mod_eq_of_lt hi]⟩)
    exact this
  · rw [key 1 (by omega), add_comm, hx]
  · have := hE s(lastV y0 (ys.rotate j), (ys.rotate j).getD 0 y0) (by
      rw [mem_cycleEdges _ y0]
      refine ⟨(ys.rotate j).length - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; rfl)
    rw [h0] at this; exact this
end tours
end main
end PTSP.A1
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
open A1 in
theorem lemma_2_7_i_pf (h : ℕ) (K : SimpleGraph (Vertex h h))
    (hbip : ∀ x y, K.Adj x y →
      (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r))
    (hdeg : ∀ x : Fin h, K.degree (.inl x) = 3) :
    (∀ e ∈ K.edgeSet, Even ((Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ e ∈ H)).card)) ∧
    (∀ H, IsTour K H → ∃ H', IsTour K H' ∧ H' ≠ H) := by
  have parity : ∀ e ∈ K.edgeSet, Even ((Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ e ∈ H)).card) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨l, r, hlr, hadj⟩ : ∃ l r, s(a, b) = s(Sum.inr r, Sum.inl l) ∧
        K.Adj (Sum.inr r) (Sum.inl l) := by
      rcases hbip a b he with ⟨l, r, rfl, rfl⟩ | ⟨l, r, rfl, rfl⟩
      · exact ⟨l, r, Sym2.eq_swap, he.symm⟩
      · exact ⟨l, r, rfl, he⟩
    rw [hlr]
    set y0 : Vertex h h := Sum.inr r
    set x0 : Vertex h h := Sum.inl l
    have hy0 : y0.isLeft = false := rfl
    have hh : 3 ≤ h := by
      rw [← hdeg l, ← SimpleGraph.card_neighborFinset_eq_degree]
      calc (K.neighborFinset (Sum.inl l)).card ≤ (Finset.univ.image (Sum.inr : Fin h → Vertex h h)).card := by
            apply Finset.card_le_card
            intro u hu
            rw [SimpleGraph.mem_neighborFinset] at hu
            rcases hbip _ _ hu with ⟨l', r', h1, rfl⟩ | ⟨l', r', rfl, h2⟩
            · exact Finset.mem_image.2 ⟨r', Finset.mem_univ _, rfl⟩
            · cases h2
        _ ≤ h := by
            refine (Finset.card_image_le).trans ?_; simp
    have hcard : (Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
        IsTour K H ∧ s(y0, x0) ∈ H)).card =
        (Finset.univ.filter (fun p : PT K y0 x0 => K.Adj (lastV y0 p.1) y0)).card := by
      symm
      apply Finset.card_bij (fun p _ => cycleEdges p.1)
      · intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, tour_of_HP hh p.2 hp'⟩
      · intro p _ q _ he
        exact Subtype.ext (HP_eq_of_cycleEdges p.2 q.2 he)
      · intro H hH
        obtain ⟨⟨xs, h3, hnd, hu, rfl, hedges⟩, hmem⟩ := (Finset.mem_filter.1 hH).2
        have hlen := length_of_univ hnd hu
        rw [mem_cycleEdges xs y0] at hmem
        obtain ⟨j, hj, hjeq⟩ := hmem
        rcases Sym2.eq_iff.1 hjeq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [hlen] at hj e2
          obtain ⟨hHP, hlast⟩ := HP_of_list hh hnd hlen hedges hj e1.symm e2.symm
          refine ⟨⟨xs.rotate j, hHP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩, ?_⟩
          exact cycleEdges_rotate xs j
        · 
          set L := xs.length
          have hrev : ∀ i < L, xs.reverse.getD i y0 = xs.getD (L - 1 - i) y0 := by
            intro i hi
            rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse,
              List.getD_eq_getElem]
          have hE' : ∀ e ∈ cycleEdges xs.reverse, e ∈ K.edgeSet := by
            rw [cycleEdges_reverse]; exact hedges
          have hlen' : xs.reverse.length = 2 * h := by rw [List.length_reverse]; exact hlen
          set j' := L - 1 - (j + 1) % L with hj'
          have hjL : j' < 2 * h := by omega
          have hm : (j + 1) % L < L := Nat.mod_lt _ (by omega)
          have hy : xs.reverse.getD j' y0 = y0 := by
            rw [hrev j' (by omega), show L - 1 - j' = (j + 1) % L by omega]; exact e1.symm
          have hidx : (j' + 1) % (2 * h) < L ∧ L - 1 - (j' + 1) % (2 * h) = j := by
            rw [← hlen]
            by_cases hj1 : j + 1 < L
            · rw [Nat.mod_eq_of_lt hj1] at hj'
              rw [hj', Nat.mod_eq_of_lt (by omega)]; omega
            · have hjj : j = L - 1 := by omega
              rw [hjj, Nat.sub_add_cancel (by omega), Nat.mod_self] at hj'
              rw [hj', Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
          have hx : xs.reverse.getD ((j' + 1) % (2 * h)) y0 = x0 := by
            rw [hrev _ hidx.1, hidx.2]; exact e2.symm
          obtain ⟨hHP, hlast⟩ := HP_of_list hh (List.nodup_reverse.2 hnd) hlen' hE' hjL hy hx
          refine ⟨⟨xs.reverse.rotate j', hHP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩, ?_⟩
          show cycleEdges (xs.reverse.rotate j') = cycleEdges xs
          rw [cycleEdges_rotate, cycleEdges_reverse]
    rw [hcard]
    have hev := (RG K y0 x0).even_card_odd_degree_vertices
    convert hev using 3 with p
    rw [degree_RG, validSet_card hbip hdeg hh hy0 p.2]
    split_ifs with hA
    · simp [hA]
    · simp [hA]
  refine ⟨parity, ?_⟩
  intro H hH
  obtain ⟨xs, h3, hnd, hu, rfl, hedges⟩ := hH
  set d := xs[0]'(by omega)
  have hmem : s(xs.getD 0 d, xs.getD 1 d) ∈ cycleEdges xs := by
    rw [mem_cycleEdges xs d]; exact ⟨0, by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩
  have hev := parity _ (hedges _ hmem)
  set S := Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ s(xs.getD 0 d, xs.getD 1 d) ∈ H)
  have hin : cycleEdges xs ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨xs, h3, hnd, hu, rfl, hedges⟩, hmem⟩
  have h2 : 1 < S.card := by
    have h1 : 0 < S.card := Finset.card_pos.2 ⟨_, hin⟩
    rcases hev with ⟨t, ht⟩; omega
  obtain ⟨H', hH', hne⟩ := Finset.exists_mem_ne h2 (cycleEdges xs)
  exact ⟨H', (Finset.mem_filter.1 hH').2.1, hne⟩
end
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
theorem lemma_2_7_i (h : ℕ) (K : SimpleGraph (Vertex h h))
    (hbip : ∀ x y, K.Adj x y →
      (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r))
    (hdeg : ∀ x : Fin h, K.degree (.inl x) = 3) :
    (∀ e ∈ K.edgeSet, Even ((Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ e ∈ H)).card)) ∧
    (∀ H, IsTour K H → ∃ H', IsTour K H' ∧ H' ≠ H) := lemma_2_7_i_pf h K hbip hdeg
end
end PTSP

end
section
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
variable {m k : ℕ} (H : Finset (Sym2 (Vertex m k))) (eY : Fin m ≃ Fin k ⊕ {e // e ∈ SS H})
  (ρ : Fin m → Fin k)
theorem adj_phi_sub [NeZero m] {e : Sym2 (Vertex m k)} (he : e ∈ SS H) {x : Vertex m k}
    (hx : x ∈ e) : (Kg H eY ρ).Adj (phi H eY x) (sub H eY e) := by
  rw [sub_of_mem H eY he]
  rcases x with a | r
  · exact (Kg_lr H eY ρ _ _).2 ((Rk_r H eY ρ a e he).2 hx)
  · exact absurd hx ((Finset.mem_filter.1 he).2 r)
theorem liftE_sub_K [NeZero m] {G : SimpleGraph (Vertex m k)} (hG : SectionGraph G)
    (hHG : ∀ e ∈ H, e ∈ G.edgeSet) (e : Sym2 (Vertex m k)) (he : e ∈ H) :
    ∀ f ∈ liftE (SS H) (phi H eY) (sub H eY) e, f ∈ (Kg H eY ρ).edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
  intro f hf
  rw [liftE_mk, segSet] at hf
  split_ifs at hf with hS
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact adj_phi_sub H eY ρ hS (Sym2.mem_mk_left u v)
    · exact (adj_phi_sub H eY ρ hS (Sym2.mem_mk_right u v)).symm
  · simp only [Finset.mem_singleton] at hf
    subst hf
    rw [SimpleGraph.mem_edgeSet]
    have hadj := hHG _ he
    rw [SimpleGraph.mem_edgeSet] at hadj
    rcases u with a | r <;> rcases v with b | r'
    · exact absurd (Finset.mem_filter.2 ⟨he, fun r => by simp⟩) hS
    · exact (Kg_lr H eY ρ _ _).2 ((Rk_l H eY ρ a r').2 (Or.inl he))
    · refine ((Kg_lr H eY ρ _ _).2 ((Rk_l H eY ρ b r).2 (Or.inl ?_))).symm
      rw [Sym2.eq_swap]; exact he
    · exact absurd hadj (hG.1 r r')
theorem liftE_back (e : Sym2 (Vertex m k)) [NeZero m]
    (hf : ∀ f ∈ liftE (SS H) (phi H eY) (sub H eY) e, f ∈ (Kg H eY ρ).edgeSet) :
    e ∈ H ∨ ∃ j, e = s(Sum.inl j, Sum.inr (ρ j)) := by
  induction e using Sym2.ind with
  | _ u v =>
  by_cases hS : s(u, v) ∈ SS H
  · exact Or.inl (Finset.mem_filter.1 hS).1
  have h := hf s(phi H eY u, phi H eY v) (by rw [liftE_mk, segSet, if_neg hS]; simp)
  rw [SimpleGraph.mem_edgeSet] at h
  rcases u with a | r <;> rcases v with b | r'
  · exact absurd h (Kg_ll H eY ρ a b)
  · rcases (Rk_l H eY ρ a r').1 ((Kg_lr H eY ρ _ _).1 h) with h1 | h1
    · exact Or.inl h1
    · subst h1; exact Or.inr ⟨a, rfl⟩
  · rcases (Rk_l H eY ρ b r).1 ((Kg_lr H eY ρ _ _).1 h.symm) with h1 | h1
    · left; rw [Sym2.eq_swap]; exact h1
    · subst h1; exact Or.inr ⟨b, Sym2.eq_swap⟩
  · exact absurd h (Kg_rr H eY ρ _ _)
theorem liftE_sub_mem [NeZero m] {e : Sym2 (Vertex m k)} (he : e ∈ SS H) (y : Vertex m m)
    (e' : Sym2 (Vertex m k))
    (hf : s(sub H eY e, y) ∈ liftE (SS H) (phi H eY) (sub H eY) e') : e = e' := by
  induction e' using Sym2.ind with
  | _ u v =>
  rw [liftE_mk, segSet] at hf
  split_ifs at hf with hS
  · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hf
    rcases hf with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact absurd h1.symm (phi_ne_sub H eY u e he)
    · exact sub_inj H eY e he _ hS h1
    · exact sub_inj H eY e he _ hS h1
    · exact absurd h1.symm (phi_ne_sub H eY v e he)
  · simp only [Finset.mem_singleton, Sym2.eq_iff] at hf
    rcases hf with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1.symm (phi_ne_sub H eY u e he)
    · exact absurd h1.symm (phi_ne_sub H eY v e he)
theorem len_of_cover {α : Type} [Fintype α] [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (hc : L.toFinset = Finset.univ) : L.length = Fintype.card α := by
  rw [← List.toFinset_card_of_nodup hnd, hc, Finset.card_univ]
end
theorem second_tour {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    {G : SimpleGraph (Vertex m k)} (hG : SectionGraph G) {H : Finset (Sym2 (Vertex m k))}
    (hH : IsTour G H) (ρ : Fin m → Fin k) (hρ : ∀ j, s(Sum.inl j, Sum.inr (ρ j)) ∉ H) :
    ∃ H', IsTour G H' ∧ H' ≠ H ∧ (∀ e ∈ H', e ∈ H ∨ ∃ j, e = s(Sum.inl j, Sum.inr (ρ j))) ∧
      SS H ⊆ H' := by
  have hcard := card_SS hG hH
  have hc : Fintype.card (Fin k ⊕ {e // e ∈ SS H}) = Fintype.card (Fin m) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]; omega
  obtain ⟨eY⟩ : Nonempty (Fin m ≃ Fin k ⊕ {e // e ∈ SS H}) := ⟨(Fintype.equivOfCardEq hc).symm⟩
  have hcV : 3 ≤ m + k := by have := tour_three hH; simpa using this
  have hHG : ∀ e ∈ H, e ∈ G.edgeSet := fun e he => tour_sub hH he
  obtain ⟨xs, h3, hnd, hcovx, hHx, -⟩ := hH
  rcases xs with _ | ⟨x0, t⟩
  · simp at h3
  obtain ⟨Z0, hZ0⟩ : ∃ Z, Z = insW (SS H) (phi H eY) (sub H eY) x0 (x0 :: t) := ⟨_, rfl⟩
  have hZ0nd : Z0.Nodup := by
    rw [hZ0]; exact nodup_insW _ _ _ x0 t hnd h3 (phi_inj H eY) (sub_inj H eY) (phi_ne_sub H eY)
  have hZ0cov : Z0.toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    rw [hZ0, mem_insW]
    rcases hcov H eY x with ⟨v, rfl⟩ | ⟨e, he, rfl⟩
    · have hv : v ∈ x0 :: t := by
        have : v ∈ (x0 :: t).toFinset := by rw [hcovx]; simp
        simpa using this
      obtain ⟨p, hp, hp1⟩ := mem_fst_pairsOf _ x0 v hv
      exact ⟨p, hp, Or.inl (by rw [hp1])⟩
    · have heH : e ∈ cycleEdges (x0 :: t) := hHx ▸ (Finset.mem_filter.1 he).1
      rw [cycleEdges_pairs] at heH
      simp only [List.mem_toFinset, List.mem_map] at heH
      obtain ⟨p, hp, hpe⟩ := heH
      refine ⟨p, by simpa using hp, Or.inr ⟨by rw [hpe]; exact he, by rw [hpe]⟩⟩
  have hZ0len : 3 ≤ Z0.length := by
    rw [len_of_cover Z0 hZ0nd hZ0cov]; simp; omega
  have hE0 : cycleEdges Z0 = H.biUnion (liftE (SS H) (phi H eY) (sub H eY)) := by
    rw [hZ0, E1, ← hHx]
  have hZ0e : ∀ f ∈ cycleEdges Z0, f ∈ (Kg H eY ρ).edgeSet := by
    intro f hf
    rw [hE0] at hf
    obtain ⟨e, he, hfe⟩ := Finset.mem_biUnion.1 hf
    exact liftE_sub_K H eY ρ hG hHG e he f hfe
  have hK0 : IsTour (Kg H eY ρ) (cycleEdges Z0) := ⟨Z0, hZ0len, hZ0nd, hZ0cov, rfl, hZ0e⟩
  have hH : IsTour G H := ⟨x0 :: t, h3, hnd, hcovx, hHx, hHG⟩
  obtain ⟨-, h2⟩ := lemma_2_7_i m (Kg H eY ρ) (hbip H eY ρ) (Kdeg H eY ρ hH hρ)
  obtain ⟨HK, ⟨Z', -, hZnd, hZcov, hHK, hZe⟩, hne⟩ := h2 _ hK0
  subst hHK
  have r0 : Fin k := ⟨0, by omega⟩
  have hmem : phi H eY (Sum.inr r0) ∈ Z' := by
    have : phi H eY (Sum.inr r0) ∈ Z'.toFinset := by rw [hZcov]; exact Finset.mem_univ _
    simpa using this
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hmem
  obtain ⟨rest, hrest⟩ : ∃ r, r = l2 ++ l1 := ⟨_, rfl⟩
  have hrot : Z'.rotate l1.length = phi H eY (Sum.inr r0) :: rest := by
    rw [hsplit, List.rotate_append_length_eq, hrest]; simp
  have hZ''nd : (phi H eY (Sum.inr r0) :: rest).Nodup := by
    rw [← hrot]; exact List.nodup_rotate.2 hZnd
  have hZ''cov : ∀ x, x ∈ phi H eY (Sum.inr r0) :: rest := by
    intro x
    rw [← hrot, List.mem_rotate]
    have : x ∈ Z'.toFinset := by rw [hZcov]; exact Finset.mem_univ _
    simpa using this
  have hZ''e : cycleEdges (phi H eY (Sum.inr r0) :: rest) = cycleEdges Z' := by
    rw [← hrot, cycleEdges_rotate]
  have hpair : ∀ p ∈ pairsOf (phi H eY (Sum.inr r0) :: rest ++ [phi H eY (Sum.inr r0)]),
      s(p.1, p.2) ∈ cycleEdges (phi H eY (Sum.inr r0) :: rest) := by
    intro p hp
    rw [cycleEdges_pairs]
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨p, by simpa using hp, rfl⟩
  have hch : List.IsChain (Kg H eY ρ).Adj
      (phi H eY (Sum.inr r0) :: rest ++ [phi H eY (Sum.inr r0)]) := by
    apply chain_of_pairs
    intro p hp
    have := hZe _ (hZ''e ▸ hpair p hp)
    exact this
  have hz : ∀ e ∈ SS H, (Sum.inr r0 : Vertex m k) ∉ e := fun e he => (Finset.mem_filter.1 he).2 r0
  have hdec := dec_eq (SS H) (phi H eY) (sub H eY) (piK H eY) (Kg H eY ρ).Adj (Sum.inr r0)
    (hcov H eY) (hpk1 H eY) (hpk2 H eY) (hpp H eY ρ) (hps H eY ρ) (hsp H eY ρ) (hss H eY ρ) hz
    _ _ rfl ⟨_, rfl⟩ hZ''nd hch
  obtain ⟨Dt, hDt⟩ : ∃ D, D = rest.filterMap (piK H eY) := ⟨_, rfl⟩
  have hD : (phi H eY (Sum.inr r0) :: rest).filterMap (piK H eY) = Sum.inr r0 :: Dt := by
    rw [List.filterMap_cons, hpk1, hDt]
  rw [hD] at hdec
  have hE : cycleEdges (phi H eY (Sum.inr r0) :: rest) =
      (cycleEdges (Sum.inr r0 :: Dt)).biUnion (liftE (SS H) (phi H eY) (sub H eY)) := by
    conv_lhs => rw [hdec]
    exact E1 _ _ _ _ _
  have hback : ∀ e ∈ cycleEdges (Sum.inr r0 :: Dt), e ∈ H ∨ ∃ j, e = s(Sum.inl j, Sum.inr (ρ j)) := by
    intro e he
    apply liftE_back H eY ρ e
    intro f hf
    apply hZe
    rw [← hZ''e, hE]
    exact Finset.mem_biUnion.2 ⟨e, he, hf⟩
  have hDnd : (Sum.inr r0 :: Dt).Nodup := by
    rw [← hD]
    refine hZ''nd.filterMap (fun a a' b hb hb' => ?_)
    rw [piK_some H eY a b hb, piK_some H eY a' b hb']
  have hDcov : (Sum.inr r0 :: Dt).toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    rw [← hD]
    exact List.mem_filterMap.2 ⟨phi H eY v, hZ''cov _, hpk1 H eY v⟩
  refine ⟨cycleEdges (Sum.inr r0 :: Dt), ⟨Sum.inr r0 :: Dt, ?_, hDnd, hDcov, rfl, ?_⟩, ?_, hback, ?_⟩
  · rw [len_of_cover _ hDnd hDcov]; simp; omega
  · intro e he
    rcases hback e he with h | ⟨j, rfl⟩
    · exact hHG e h
    · exact hG.2 j (ρ j)
  · intro heq
    apply hne
    rw [← hZ''e, hE, heq, hE0]
  · intro e he
    obtain ⟨p, hp, hp1⟩ := mem_fst_pairsOf _ (phi H eY (Sum.inr r0)) _ (hZ''cov (sub H eY e))
    have hpe := hpair p (by simpa using hp)
    rw [hE] at hpe
    obtain ⟨e', he', hf⟩ := Finset.mem_biUnion.1 hpe
    rw [hp1] at hf
    rw [liftE_sub_mem H eY he _ e' hf]
    exact he'
end PTSP.A2

end
section
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
set_option linter.unusedSectionVars false
variable {m k : ℕ} {G : SimpleGraph (Vertex m k)} (hG : SectionGraph G)
include hG in
theorem cross_sum {T : Finset (Sym2 (Vertex m k))} (hT : IsTour G T) (f : Sym2 (Vertex m k) → ℝ) :
    ∑ e ∈ T.filter (fun e => ¬ ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e), f e =
      ∑ r, ∑ l ∈ Nb T r, f s(Sum.inl l, Sum.inr r) := by
  have : T.filter (fun e => ¬ ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e) =
      Finset.univ.biUnion (fun r : Fin k => T.filter (fun e => (Sum.inr r : Vertex m k) ∈ e)) := by
    ext e; simp
  rw [this, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [edges_at_r hG hT, Finset.sum_image (fun x _ y _ h => cross_inj' r h)]
  · intro r _ r' _ hrr'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_filter] at he he'
    have := (Sym2.mem_and_mem_iff (by simpa using hrr')).1 ⟨he.2, he'.2⟩
    subst this
    have hadj := tour_sub hT he.1
    rw [SimpleGraph.mem_edgeSet] at hadj
    exact hG.1 r r' hadj
include hG in
theorem cost_split {T : Finset (Sym2 (Vertex m k))} (hT : IsTour G T) (w : Sym2 (Vertex m k) → ℝ) :
    tourCost w T = ∑ e ∈ SS T, w e + ∑ r, ∑ l ∈ Nb T r, cross w l r := by
  unfold tourCost SS cross
  rw [← Finset.sum_filter_add_sum_filter_not T (fun e => ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e),
    cross_sum hG hT]
theorem price_sum (T : Finset (Sym2 (Vertex m k))) (a : Fin m → ℝ) :
    ∑ r, ∑ l ∈ Nb T r, a l =
      ∑ l, ((Finset.univ.filter (fun r => s(Sum.inl l, Sum.inr r) ∈ T)).card : ℝ) * a l := by
  unfold Nb
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
theorem per_r (N N' : Finset (Fin m)) (hc : N'.card = N.card) (f : Fin m → ℝ) (M : ℝ)
    (h1 : ∀ l ∈ N' \ N, f l < M) (h2 : ∀ l ∈ N, M ≤ f l) :
    ∑ l ∈ N', f l ≤ ∑ l ∈ N, f l ∧ (N' ≠ N → ∑ l ∈ N', f l < ∑ l ∈ N, f l) := by
  rw [← Finset.sum_inter_add_sum_sdiff N' N, ← Finset.sum_inter_add_sum_sdiff N N', Finset.inter_comm]
  have hcard : (N' \ N).card = (N \ N').card := by
    have a1 := Finset.card_sdiff_add_card_inter N' N
    have a2 := Finset.card_sdiff_add_card_inter N N'
    rw [Finset.inter_comm] at a2
    omega
  have hA : ∑ l ∈ N' \ N, f l ≤ (N' \ N).card * M := by
    have := Finset.sum_le_sum (s := N' \ N) (g := fun _ => M) (fun l hl => (h1 l hl).le)
    simpa using this
  have hB : ((N \ N').card : ℝ) * M ≤ ∑ l ∈ N \ N', f l := by
    have := Finset.sum_le_sum (s := N \ N') (fun l hl => h2 l (Finset.mem_sdiff.1 hl).1)
    simpa using this
  rw [hcard] at hA
  refine ⟨by linarith, fun hne => ?_⟩
  have hne' : (N' \ N).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply hne
    exact Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.1 he) hc.ge
  have hA' : ∑ l ∈ N' \ N, f l < (N' \ N).card * M := by
    have := Finset.sum_lt_sum_of_nonempty hne' h1
    simpa using this
  rw [hcard] at hA'
  linarith
include hG in
theorem cost_lt {H H' : Finset (Sym2 (Vertex m k))} (hT : IsTour G H) (hT' : IsTour G H')
    (hne : H' ≠ H) (hSS : SS H' = SS H) (w : Sym2 (Vertex m k) → ℝ) (a : Fin m → ℝ)
    (M : Fin k → ℝ)
    (h1 : ∀ r, ∀ l ∈ Nb H' r \ Nb H r, cross w l r + a l < M r)
    (h2 : ∀ r, ∀ l ∈ Nb H r, M r ≤ cross w l r + a l) :
    tourCost w H' < tourCost w H := by
  rw [cost_split hG hT, cost_split hG hT', hSS]
  have hP : ∑ r, ∑ l ∈ Nb H' r, a l = ∑ r, ∑ l ∈ Nb H r, a l := by
    rw [price_sum, price_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have c1 := cnt hT l
    have c2 := cnt hT' l
    rw [hSS] at c2
    have : (Finset.univ.filter (fun r => s(Sum.inl l, Sum.inr r) ∈ H')).card =
        (Finset.univ.filter (fun r => s(Sum.inl l, Sum.inr r) ∈ H)).card := by omega
    rw [this]
  have hex : ∃ r, Nb H' r ≠ Nb H r := by
    by_contra hall
    push Not at hall
    apply hne
    ext e
    by_cases hp : ∀ r : Fin k, (Sum.inr r : Vertex m k) ∉ e
    · constructor
      · intro he
        have : e ∈ SS H' := Finset.mem_filter.2 ⟨he, hp⟩
        rw [hSS] at this; exact (Finset.mem_filter.1 this).1
      · intro he
        have : e ∈ SS H := Finset.mem_filter.2 ⟨he, hp⟩
        rw [← hSS] at this; exact (Finset.mem_filter.1 this).1
    · push Not at hp
      obtain ⟨r, hr⟩ := hp
      have key : ∀ T : Finset (Sym2 (Vertex m k)), IsTour G T →
          (e ∈ T ↔ ∃ l ∈ Nb T r, e = s(Sum.inl l, Sum.inr r)) := by
        intro T hTT
        constructor
        · intro he
          have : e ∈ T.filter (fun e => (Sum.inr r : Vertex m k) ∈ e) := Finset.mem_filter.2 ⟨he, hr⟩
          rw [edges_at_r hG hTT] at this
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 this
          exact ⟨l, hl, rfl⟩
        · rintro ⟨l, hl, rfl⟩
          exact (Finset.mem_filter.1 hl).2
      rw [key H' hT', key H hT, hall r]
  obtain ⟨r0, hr0⟩ := hex
  have hcmp : ∀ r, ∑ l ∈ Nb H' r, (cross w l r + a l) ≤ ∑ l ∈ Nb H r, (cross w l r + a l) ∧
      (Nb H' r ≠ Nb H r →
        ∑ l ∈ Nb H' r, (cross w l r + a l) < ∑ l ∈ Nb H r, (cross w l r + a l)) := fun r =>
    per_r _ _ (by rw [cardNb hG hT', cardNb hG hT]) _ (M r) (h1 r) (h2 r)
  have hlt : ∑ r, ∑ l ∈ Nb H' r, (cross w l r + a l) < ∑ r, ∑ l ∈ Nb H r, (cross w l r + a l) :=
    Finset.sum_lt_sum (fun r _ => (hcmp r).1) ⟨r0, Finset.mem_univ _, (hcmp r0).2 hr0⟩
  simp only [Finset.sum_add_distrib] at hlt
  linarith
end PTSP.A2

end
section
namespace PTSP.A2
set_option linter.unusedSectionVars false
variable {m k : ℕ}
noncomputable def Mf (w : Fin m → Fin k → ℝ) (N : Fin k → Finset (Fin m)) (hN : ∀ r, (N r).Nonempty)
    (a : Fin m → ℝ) (r : Fin k) : ℝ :=
  (N r).inf' (hN r) (fun l => w l r + a l)
noncomputable def Phi [NeZero k] (w : Fin m → Fin k → ℝ) (N : Fin k → Finset (Fin m))
    (hN : ∀ r, (N r).Nonempty) (a : Fin m → ℝ) (j : Fin m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun r => Mf w N hN a r - w j r)
section
variable [NeZero k] (w : Fin m → Fin k → ℝ) (N : Fin k → Finset (Fin m)) (hN : ∀ r, (N r).Nonempty)
theorem Mf_cont (r : Fin k) : Continuous (fun a => Mf w N hN a r) := by
  unfold Mf
  exact Continuous.finset_inf'_apply (hN r) (fun l _ => by fun_prop)
theorem Phi_cont (j : Fin m) : Continuous (fun a => Phi w N hN a j) := by
  unfold Phi
  exact Continuous.finset_sup'_apply _ (fun r _ => (Mf_cont w N hN r).sub continuous_const)
noncomputable def Bd : ℝ := ∑ i, ∑ i', ∑ r, |w i r - w i' r|
theorem le_Bd (i i' : Fin m) (r : Fin k) : |w i r - w i' r| ≤ Bd w := by
  unfold Bd
  calc |w i r - w i' r| ≤ ∑ r, |w i r - w i' r| :=
        Finset.single_le_sum (f := fun r => |w i r - w i' r|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ r)
    _ ≤ ∑ i', ∑ r, |w i r - w i' r| :=
        Finset.single_le_sum (f := fun i' => ∑ r, |w i r - w i' r|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i')
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ i', ∑ r, |w i r - w i' r|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
          (Finset.mem_univ i)
theorem Phi_le (a : Fin m → ℝ) (j j' : Fin m) : Phi w N hN a j ≤ Phi w N hN a j' + Bd w := by
  unfold Phi
  apply Finset.sup'_le
  intro r _
  have h1 : Mf w N hN a r - w j' r ≤
      Finset.univ.sup' Finset.univ_nonempty (fun r => Mf w N hN a r - w j' r) :=
    Finset.le_sup' (f := fun r => Mf w N hN a r - w j' r) (Finset.mem_univ r)
  have h2 := le_Bd w j' j r
  have h3 := le_abs_self (w j' r - w j r)
  linarith
theorem exists_eigen [NeZero m] :
    ∃ a : Fin m → ℝ, ∃ lam : ℝ, ∀ j, Phi w N hN a j = a j + lam := by
  set B := Bd w + 1 with hB
  have hB0 : 0 < B := by
    have : 0 ≤ Bd w := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    linarith
  let f : (Fin m → ℝ) → (Fin m → ℝ) := fun x j =>
    (Phi w N hN (B • x) j - Phi w N hN (B • x) 0) / B
  have hcont : Continuous f := by
    apply continuous_pi; intro j
    have hs : Continuous (fun x : Fin m → ℝ => B • x) := by fun_prop
    exact (((Phi_cont w N hN j).comp hs).sub ((Phi_cont w N hN 0).comp hs)).div_const _
  have hmaps : Set.MapsTo f (Set.Icc (-1) 1) (Set.Icc (-1) 1) := by
    intro x _
    simp only [Set.mem_Icc, Pi.le_def]
    have key : ∀ j, -1 ≤ f x j ∧ f x j ≤ 1 := by
      intro j
      have h1 := Phi_le w N hN (B • x) j 0
      have h2 := Phi_le w N hN (B • x) 0 j
      simp only [f]
      constructor
      · rw [le_div_iff₀ hB0]; linarith
      · rw [div_le_iff₀ hB0]; linarith
    exact ⟨fun j => by simpa using (key j).1, fun j => by simpa using (key j).2⟩
  obtain ⟨x, -, hx⟩ := Plasticity.Ext.Brouwer f hcont.continuousOn hmaps
  refine ⟨B • x, Phi w N hN (B • x) 0, fun j => ?_⟩
  have := congrFun hx j
  simp only [f] at this
  rw [div_eq_iff hB0.ne'] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith
end
end PTSP.A2

end
section
namespace PTSP.A2
open ProportionalTSP.Exact
open scoped Classical
variable {m k : ℕ}
theorem finRotate_val (t : ℕ) (p : Fin t) : (finRotate t p).val = (p.val + 1) % t := by
  cases t with
  | zero => exact p.elim0
  | succ t =>
    rw [finRotate_apply, Fin.val_add]; simp
theorem sum_comp_assign (A : Assignment m k) (f : Fin m → ℝ) :
    ∑ r, f (A r) = ∑ l, (load A l : ℝ) * f l := by
  rw [← Finset.sum_fiberwise Finset.univ A (fun r => f (A r))]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => f l) (fun r hr => by
    rw [Finset.mem_filter] at hr; rw [hr.2])]
  simp [load]
theorem tight_le (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A B : Assignment m k)
    (hA : TightAssignment w a A) (hL : load B = load A) :
    assignmentCost w A ≤ assignmentCost w B := by
  have h1 : ∑ r, (w (A r) r + a (A r)) ≤ ∑ r, (w (B r) r + a (B r)) :=
    Finset.sum_le_sum (fun r _ => (hA r).2 (B r) (Finset.mem_univ _))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_comp_assign A a, sum_comp_assign B a,
    hL] at h1
  unfold assignmentCost; linarith
theorem tight_of_eq (w : Fin m → Fin k → ℝ) (a : Fin m → ℝ) (A B : Assignment m k)
    (hA : TightAssignment w a A) (hL : load B = load A)
    (hc : assignmentCost w B ≤ assignmentCost w A) : TightAssignment w a B := by
  have hsum : ∑ r, ((w (B r) r + a (B r)) - (w (A r) r + a (A r))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_comp_assign A a, sum_comp_assign B a, hL]
    have := tight_le w a A B hA hL
    unfold assignmentCost at hc this; linarith
  have hnn : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      0 ≤ (w (B r) r + a (B r)) - (w (A r) r + a (A r)) :=
    fun r _ => by have := (hA r).2 (B r) (Finset.mem_univ _); linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum
  intro r
  refine ⟨Finset.mem_univ _, fun j _ => ?_⟩
  have := hz r (Finset.mem_univ _)
  have := (hA r).2 j (Finset.mem_univ _)
  linarith
theorem tight_unique (w : Fin m → Fin k → ℝ) (hw : Generic w) (a : Fin m → ℝ)
    (A B : Assignment m k) (hA : TightAssignment w a A) (hB : TightAssignment w a B)
    (hL : load A = load B) : A = B := by
  by_contra hne
  obtain ⟨r0, hr0⟩ : ∃ r, A r ≠ B r := by
    by_contra h; push Not at h; exact hne (funext h)
  let out : Fin m → Finset (Fin k) := fun l => Finset.univ.filter (fun r => A r = l ∧ A r ≠ B r)
  let inn : Fin m → Finset (Fin k) := fun l => Finset.univ.filter (fun r => B r = l ∧ A r ≠ B r)
  have hcard : ∀ l, (out l).card = (inn l).card := by
    intro l
    have h1 := congrFun hL l
    simp only [load] at h1
    have eA : (Finset.univ.filter (fun r => A r = l)) =
        (Finset.univ.filter (fun r => A r = l ∧ A r = B r)) ∪ out l := by
      ext r; simp [out]; tauto
    have eB : (Finset.univ.filter (fun r => B r = l)) =
        (Finset.univ.filter (fun r => A r = l ∧ A r = B r)) ∪ inn l := by
      ext r; simp [inn]; constructor
      · intro h; by_cases h' : A r = B r
        · left; exact ⟨h' ▸ h, h'⟩
        · right; exact ⟨h, h'⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [← h2]; exact h1
        · exact h1
    rw [eA, eB, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint] at h1
    · omega
    · rw [Finset.disjoint_left]; intro r h1 h2; simp [inn] at h1 h2; exact h2.2 h1.2
    · rw [Finset.disjoint_left]; intro r h1 h2; simp [out] at h1 h2; exact h2.2 h1.2
  let c : Fin m → Fin k := fun l => if h : (out l).Nonempty then h.choose else r0
  have hc : ∀ l, (out l).Nonempty → A (c l) = l ∧ A (c l) ≠ B (c l) := by
    intro l h
    have := h.choose_spec
    simp only [c, dif_pos h]
    simpa [out] using this
  let nx : Fin m → Fin m := fun l => B (c l)
  let x : ℕ → Fin m := fun t => nx^[t] (A r0)
  have hne_out : ∀ t, (out (x t)).Nonempty := by
    intro t
    induction t with
    | zero => exact ⟨r0, by simp [out, x, hr0]⟩
    | succ t ih =>
      have hx : x (t + 1) = nx (x t) := by
        simp only [x]; rw [Function.iterate_succ_apply']
      have : c (x t) ∈ inn (x (t + 1)) := by
        simp only [inn, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx.symm, (hc _ ih).2⟩
      rw [← Finset.card_pos, hcard]; exact Finset.card_pos.2 ⟨_, this⟩
  have hxs : ∀ t, x (t + 1) = B (c (x t)) := by
    intro t; simp only [x]; rw [Function.iterate_succ_apply']
  have hrep : ∃ j, ∃ i < j, x i = x j := by
    by_contra h; push Not at h
    have hinj : Function.Injective (fun t : Fin (m + 1) => x t) := by
      intro a b hab
      rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
      · exact absurd hab (h b a h1)
      · exact Fin.ext h1
      · exact absurd hab.symm (h a b h1)
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  let j := Nat.find hrep
  obtain ⟨i, hij, hxij⟩ := Nat.find_spec hrep
  have hmin : ∀ p q, p < q → q < j → x p ≠ x q := by
    intro p q hpq hqj heq
    exact Nat.find_min hrep hqj ⟨p, hpq, heq⟩
  set t := j - i with ht
  have ht2 : 2 ≤ t := by
    by_contra h'
    have : j = i + 1 := by omega
    have h2 := hxs i
    rw [← this, ← hxij] at h2
    exact (hc _ (hne_out i)).2 ((hc _ (hne_out i)).1.trans h2)
  let ls : Fin t → Fin m := fun p => x (i + p)
  let rs : Fin t → Fin k := fun p => c (ls p)
  have hls : Function.Injective ls := by
    intro p q hpq
    simp only [ls] at hpq
    rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
    · exact absurd hpq (hmin _ _ (by omega) (by have := q.2; omega))
    · exact Fin.ext h1
    · exact absurd hpq.symm (hmin _ _ (by omega) (by have := p.2; omega))
  have hAr : ∀ p, A (rs p) = ls p := fun p => (hc _ (hne_out _)).1
  have hrs : Function.Injective rs := by
    intro p q hpq; apply hls; rw [← hAr, ← hAr, hpq]
  have hrot : ∀ p : Fin t, ls (finRotate t p) = B (rs p) := by
    intro p
    have hp := p.2
    rcases Nat.lt_or_ge (p.1 + 1) t with h1 | h1
    · have : (finRotate t p).1 = p.1 + 1 := by rw [finRotate_val, Nat.mod_eq_of_lt h1]
      simp only [ls, rs, this, ← Nat.add_assoc, hxs]
    · have : (finRotate t p).1 = 0 := by
        rw [finRotate_val, show p.1 + 1 = t by omega, Nat.mod_self]
      simp only [ls, rs, this, Nat.add_zero]
      rw [hxij, show Nat.find hrep = (i + p.1) + 1 by omega, hxs]
  have heqr : ∀ r, w (A r) r + a (A r) = w (B r) r + a (B r) := by
    intro r
    have := (hA r).2 (B r) (Finset.mem_univ _)
    have := (hB r).2 (A r) (Finset.mem_univ _)
    linarith
  apply hw t ht2 ls rs hls hrs
  have : ∀ p : Fin t, w (ls p) (rs p) - w (ls (finRotate t p)) (rs p) =
      a (ls (finRotate t p)) - a (ls p) := by
    intro p
    rw [hrot, ← hAr]
    have := heqr (rs p); linarith
  rw [Finset.sum_congr rfl (fun p _ => this p), Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate t) (fun p => a (ls p)), sub_self]
theorem foldl_argmin {X : Type} (f : X → ℝ) (xs : List X) (y : X) :
    ∃ z, xs.foldl (fun best x => match best with
      | none => some x
      | some y => if f y ≤ f x then some y else some x) (some y) = some z ∧
      (z = y ∨ z ∈ xs) ∧ f z ≤ f y ∧ ∀ x ∈ xs, f z ≤ f x := by
  induction xs generalizing y with
  | nil => exact ⟨y, rfl, Or.inl rfl, le_rfl, by simp⟩
  | cons a l ih =>
    simp only [List.foldl_cons]
    by_cases h : f y ≤ f a
    · rw [if_pos h]
      obtain ⟨z, hz, hz1, hz2, hz3⟩ := ih y
      refine ⟨z, hz, ?_, hz2, ?_⟩
      · rcases hz1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact hz2.trans h
        · exact hz3 x hx
    · rw [if_neg h]
      obtain ⟨z, hz, hz1, hz2, hz3⟩ := ih a
      refine ⟨z, hz, ?_, by linarith, ?_⟩
      · rcases hz1 with rfl | h1
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact hz2
        · exact hz3 x hx
theorem argminList_min {X : Type} (f : X → ℝ) (xs : List X) (hne : xs ≠ []) :
    ∃ z, argminList (· ≤ ·) f xs = some z ∧ z ∈ xs ∧ ∀ x ∈ xs, f z ≤ f x := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold argminList
  simp only [List.foldl_cons]
  obtain ⟨z, hz, hz1, hz2, hz3⟩ := foldl_argmin f l a
  refine ⟨z, hz, ?_, ?_⟩
  · rcases hz1 with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h
  · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
    · exact hz2
    · exact hz3 x hx
theorem mem_assignmentList (A : Assignment m k) : A ∈ assignmentList m k := by
  unfold assignmentList
  rw [List.mem_mergeSort]; simp
theorem canonical_min [NeZero m] (w : Fin m → Fin k → ℝ) (d : Load m) (A : Assignment m k)
    (hA : load A = d) : MinimumAssignment w d (canonical w d) := by
  unfold canonical canonicalBy
  have hmem : A ∈ (assignmentList m k).filter (fun B => decide (load B = d)) := by
    rw [List.mem_filter]; exact ⟨mem_assignmentList A, by simp [hA]⟩
  obtain ⟨z, hz, hzm, hzmin⟩ := argminList_min (assignmentCost w) _ (List.ne_nil_of_mem hmem)
  rw [hz]
  simp only [Option.getD_some]
  rw [List.mem_filter] at hzm
  refine ⟨by simpa using hzm.2, fun B hB => hzmin B ?_⟩
  rw [List.mem_filter]; exact ⟨mem_assignmentList B, by simp [hB]⟩
theorem tight_eq_canonical [NeZero m] (w : Fin m → Fin k → ℝ) (hw : Generic w) (a : Fin m → ℝ)
    (A : Assignment m k) (hA : TightAssignment w a A) : A = canonical w (load A) := by
  have hmin := canonical_min w (load A) A rfl
  have h1 := tight_le w a A _ hA hmin.1
  have h2 := hmin.2 A rfl
  have hT := tight_of_eq w a A _ hA hmin.1 h2
  exact tight_unique w hw a A _ hA hT hmin.1.symm
end PTSP.A2

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
open PTSP.A2 in
theorem theorem_2_8_i_pf {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hG : SectionGraph G)
    (w : Sym2 (Vertex m k) → ℝ) (H : Finset (Sym2 (Vertex m k)))
    (hH : OptimalTour G w H) :
    ∃ a : Fin m → ℝ,
      (∀ r, ∃ l, s(Sum.inl l, Sum.inr r) ∈ H ∧ TightEdge (cross w) a Finset.univ l r) ∧
      ∃ A : Assignment m k,
        (∀ r, s(Sum.inl (A r), Sum.inr r) ∈ H) ∧ TightAssignment (cross w) a A ∧
        MinimumAssignment (cross w) (load A) A ∧
        (Generic (cross w) → balanced (load A) ∧ A = canonical (cross w) (load A)) := by
  have : NeZero k := ⟨by omega⟩
  have hT := hH.1
  have hN : ∀ r, (Nb H r).Nonempty := fun r => by
    rw [← Finset.card_pos, cardNb hG hT r]; norm_num
  obtain ⟨a, lam, hfix⟩ := exists_eigen (cross w) (Nb H) hN
  have hle : ∀ r, ∀ l ∈ Nb H r, Mf (cross w) (Nb H) hN a r ≤ cross w l r + a l :=
    fun r l hl => Finset.inf'_le (fun l => cross w l r + a l) hl
  have hlam : lam ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hρex : ∀ j, ∃ r, Phi (cross w) (Nb H) hN a j = Mf (cross w) (Nb H) hN a r - cross w j r := by
      intro j
      obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun r => Mf (cross w) (Nb H) hN a r - cross w j r)
      exact ⟨r, hr⟩
    choose ρ hρ using hρex
    have hlt : ∀ j, cross w j (ρ j) + a j < Mf (cross w) (Nb H) hN a (ρ j) := by
      intro j; have := hfix j; rw [hρ j] at this; linarith
    have hnot : ∀ j, s(Sum.inl j, Sum.inr (ρ j)) ∉ H := by
      intro j hj
      have := hle (ρ j) j (by simp [Nb, hj])
      linarith [hlt j]
    obtain ⟨H', hT', hne, hback, hSS⟩ := second_tour hk hkm hG hT ρ hnot
    have hSS' : SS H' = SS H := by
      ext e
      constructor
      · intro he
        obtain ⟨heH', hp⟩ := Finset.mem_filter.1 he
        rcases hback e heH' with h | ⟨j, rfl⟩
        · exact Finset.mem_filter.2 ⟨h, hp⟩
        · exact absurd (by simp) (hp (ρ j))
      · intro he
        exact Finset.mem_filter.2 ⟨hSS he, (Finset.mem_filter.1 he).2⟩
    have h1 : ∀ r, ∀ l ∈ Nb H' r \ Nb H r, cross w l r + a l < Mf (cross w) (Nb H) hN a r := by
      intro r l hl
      obtain ⟨hl', hl⟩ := Finset.mem_sdiff.1 hl
      have he' : s(Sum.inl l, Sum.inr r) ∈ H' := (Finset.mem_filter.1 hl').2
      have heH : s(Sum.inl l, Sum.inr r) ∉ H := fun h => hl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rcases hback _ he' with h | ⟨j, hj⟩
      · exact absurd h heH
      · simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
          or_false] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact hlt l
    have hc := cost_lt hG hT hT' hne hSS' w a _ h1 hle
    have := hH.2 H' hT'
    linarith
  have htight : ∀ r, ∃ l, s(Sum.inl l, Sum.inr r) ∈ H ∧ TightEdge (cross w) a Finset.univ l r := by
    intro r
    obtain ⟨l, hl, hlr⟩ := Finset.exists_mem_eq_inf' (hN r) (fun l => cross w l r + a l)
    refine ⟨l, (Finset.mem_filter.1 hl).2, Finset.mem_univ _, fun j _ => ?_⟩
    have h1 := hfix j
    have h2 : Mf (cross w) (Nb H) hN a r - cross w j r ≤ Phi (cross w) (Nb H) hN a j :=
      Finset.le_sup' (f := fun r => Mf (cross w) (Nb H) hN a r - cross w j r) (Finset.mem_univ r)
    have h3 : Mf (cross w) (Nb H) hN a r = cross w l r + a l := hlr
    linarith
  choose A hAH hAt using htight
  refine ⟨a, fun r => ⟨A r, hAH r, hAt r⟩, A, hAH, hAt,
    ⟨rfl, fun B hB => tight_le (cross w) a A B hAt hB⟩, fun hgen => ⟨?_, tight_eq_canonical (cross w) hgen a A hAt⟩⟩
  intro l
  unfold load
  have hsub : Finset.univ.filter (fun r => A r = l) ⊆
      Finset.univ.filter (fun r => s(Sum.inl l, Sum.inr r) ∈ H) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [← hr]; exact hAH r
  have := Finset.card_le_card hsub
  have := cnt hT l
  omega
end
end PTSP

end
open ProportionalTSP.Exact
open scoped Classical
theorem solution {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hG : SectionGraph G)
    (w : Sym2 (Vertex m k) → ℝ) (H : Finset (Sym2 (Vertex m k)))
    (hH : OptimalTour G w H) :
    ∃ a : Fin m → ℝ,
      (∀ r, ∃ l, s(Sum.inl l, Sum.inr r) ∈ H ∧ TightEdge (cross w) a Finset.univ l r) ∧
      ∃ A : Assignment m k,
        (∀ r, s(Sum.inl (A r), Sum.inr r) ∈ H) ∧ TightAssignment (cross w) a A ∧
        MinimumAssignment (cross w) (load A) A ∧
        (Generic (cross w) → balanced (load A) ∧ A = canonical (cross w) (load A)) :=
  PTSP.theorem_2_8_i_pf hk hkm G hG w H hH

