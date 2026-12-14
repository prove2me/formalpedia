-- Prove2me | solution 1 for SimpleOmega94.compression_prep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T15:59:45.691382+00:00
-- url     : https://prove2.me/submissions/42be9920-3ab3-4d07-afc2-d760d6fc4f04

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.CompressionPrep

/-! ## Section 1: Core TensorNet helpers & `AbstractSeatModNet` compiler (Part 3) -/

private lemma sum_equiv_arrow {α β K : Type} [AddCommMonoid K]
    {iα : Fintype α} {iβ : Fintype β} (e : α ≃ β) (f : (α → Bool) → K) :
    (∑ a : α → Bool, f a) = ∑ b : β → Bool, f (fun x => b (e x)) := by
  let eFun : (α → Bool) ≃ (β → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  exact Fintype.sum_equiv eFun f (fun b => f (fun x => b (e x))) (fun a => by
    congr 1; funext x; change a x = a (e.symm (e x)); simp)

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => Fin.elim0 e
  ext_deg_le_one := fun b => by
    refine le_trans (Finset.card_le_one.mpr ?_) le_rfl
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq] at hx hy
    cases x with | mk vx px =>
    cases y with | mk vy py =>
    have h1 : vx = vy := Subsingleton.elim _ _
    subst h1; exact Sigma.ext rfl (heq_of_eq (hx.trans hy.symm))
  table := fun _ => f

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) :
    (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet
  rw [Fintype.sum_unique, Fin.prod_univ_one]
  rfl

private lemma singleVertNet_isTrivalent {K : Type} [Field K] {d : ℕ} (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) :
    (singleVertNet d f).isTrivalent := fun _ => hd

private lemma netVol_le_of_exists {K : Type} [Field K] {n : ℕ} {U : (Fin n → Bool) → K}
    (N : TensorNet K n) (hT : N.isTrivalent) (hE : N.eval = U) :
    netVol K U ≤ N.size :=
  Nat.sInf_le ⟨N, hT, hE, rfl⟩

private structure AbstractNet (K : Type) [Field K] (nExt : ℕ) where
  V : Type
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  deg : V → ℕ
  wire : ∀ v : V, Fin (deg v) → E ⊕ Fin nExt
  int_deg_le_two : ∀ e : E,
    (Finset.univ.filter fun vp : Σ v : V, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e).card ≤ 2
  ext_deg_le_one : ∀ b : Fin nExt,
    (Finset.univ.filter fun vp : Σ v : V, Fin (deg v) => wire vp.1 vp.2 = Sum.inr b).card ≤ 1
  table : ∀ v : V, (Fin (deg v) → Bool) → K

attribute [instance] AbstractNet.fV AbstractNet.fE AbstractNet.dV AbstractNet.dE

private def AbstractNet.eval {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt) (x : Fin nExt → Bool) : K :=
  ∑ assign : A.E → Bool, ∏ v : A.V, A.table v (fun p => Sum.elim assign x (A.wire v p))

private lemma AbstractNet.toTensorNet_exists {K : Type} [Field K] {nExt : ℕ}
    (A : AbstractNet K nExt)
    (P : ∀ d : ℕ, ((Fin d → Bool) → K) → Prop)
    (hP : ∀ v : A.V, P (A.deg v) (A.table v)) :
    ∃ N : TensorNet K nExt,
      (∀ v : Fin N.numVerts, P (N.deg v) (N.table v)) ∧
      N.eval = A.eval ∧
      N.size = Fintype.card A.V + Fintype.card A.E + nExt := by
  let eV : A.V ≃ Fin (Fintype.card A.V) := Fintype.equivFin A.V
  let eE : A.E ≃ Fin (Fintype.card A.E) := Fintype.equivFin A.E
  let eVP : (Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v))) ≃
      (Σ v : A.V, Fin (A.deg v)) :=
    { toFun := fun ⟨v, p⟩ => ⟨eV.symm v, p⟩
      invFun := fun ⟨v, p⟩ => ⟨eV v, Fin.cast (congrArg A.deg (eV.symm_apply_apply v).symm) p⟩
      left_inv := fun ⟨v, p⟩ => by
        refine Sigma.ext (eV.apply_symm_apply v) ?_
        apply (Fin.heq_ext_iff (congrArg (fun u => A.deg (eV.symm u)) (eV.apply_symm_apply v))).mpr
        rfl
      right_inv := fun ⟨v, p⟩ => by
        refine Sigma.ext (eV.symm_apply_apply v) ?_
        apply (Fin.heq_ext_iff (congrArg A.deg (eV.symm_apply_apply v))).mpr
        rfl }
  let N : TensorNet K nExt :=
    { numVerts := Fintype.card A.V
      numIntEdges := Fintype.card A.E
      deg := fun v => A.deg (eV.symm v)
      wire := fun v p => Sum.map eE id (A.wire (eV.symm v) p)
      int_deg_le_two := fun e => by
        have hcard :
            (Finset.univ.filter fun vp : Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v)) =>
              Sum.map eE id (A.wire (eV.symm vp.1) vp.2) = Sum.inl e).card =
            (Finset.univ.filter fun vp : Σ v : A.V, Fin (A.deg v) =>
              A.wire vp.1 vp.2 = Sum.inl (eE.symm e)).card := by
          refine Finset.card_bij (fun vp _ => eVP vp) ?_ (fun _ _ _ _ h => eVP.injective h) ?_
          · intro ⟨v, p⟩ hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            dsimp only [eVP, Equiv.coe_fn_mk]
            cases hw : A.wire (eV.symm v) p with
            | inl e' => rw [hw] at hvp; simp only [Sum.map_inl, Sum.inl.injEq] at hvp; simp [← hvp]
            | inr _ => rw [hw] at hvp; simp at hvp
          · intro vp hvp
            refine ⟨eVP.symm vp, ?_, eVP.apply_symm_apply vp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hrew : A.wire (eV.symm (eVP.symm vp).1) (eVP.symm vp).2 = A.wire vp.1 vp.2 :=
              congrArg (fun u : Σ v : A.V, Fin (A.deg v) => A.wire u.1 u.2) (eVP.apply_symm_apply vp)
            rw [hrew, hvp]; simp
        rw [hcard]; exact A.int_deg_le_two (eE.symm e)
      ext_deg_le_one := fun b => by
        have hcard :
            (Finset.univ.filter fun vp : Σ v : Fin (Fintype.card A.V), Fin (A.deg (eV.symm v)) =>
              Sum.map eE id (A.wire (eV.symm vp.1) vp.2) = Sum.inr b).card =
            (Finset.univ.filter fun vp : Σ v : A.V, Fin (A.deg v) =>
              A.wire vp.1 vp.2 = Sum.inr b).card := by
          refine Finset.card_bij (fun vp _ => eVP vp) ?_ (fun _ _ _ _ h => eVP.injective h) ?_
          · intro ⟨v, p⟩ hvp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            dsimp only [eVP, Equiv.coe_fn_mk]
            cases hw : A.wire (eV.symm v) p with
            | inl _ => rw [hw] at hvp; simp at hvp
            | inr b' => rw [hw] at hvp; simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hvp; simp [hvp]
          · intro vp hvp
            refine ⟨eVP.symm vp, ?_, eVP.apply_symm_apply vp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp ⊢
            have hrew : A.wire (eV.symm (eVP.symm vp).1) (eVP.symm vp).2 = A.wire vp.1 vp.2 :=
              congrArg (fun u : Σ v : A.V, Fin (A.deg v) => A.wire u.1 u.2) (eVP.apply_symm_apply vp)
            rw [hrew, hvp]; simp
        rw [hcard]; exact A.ext_deg_le_one b
      table := fun v => A.table (eV.symm v) }
  refine ⟨N, fun v => hP (eV.symm v), ?_, rfl⟩
  funext x
  simp only [TensorNet.eval, AbstractNet.eval, N]
  let eAssign : (Fin (Fintype.card A.E) → Bool) ≃ (A.E → Bool) :=
    Equiv.arrowCongr eE.symm (Equiv.refl Bool)
  rw [← eAssign.sum_comp]
  refine Finset.sum_congr rfl fun assign _ => ?_
  rw [← eV.symm.prod_comp]
  refine Finset.prod_congr rfl fun v _ => ?_
  congr 1; funext p
  cases hw : A.wire (eV.symm v) p with
  | inl e' => simp [eAssign]
  | inr b => simp

private def spiderVal {d : ℕ} (val : Bool) (out : Fin d → Bool) (chain : Fin (d - 1) → Bool)
    (j : Fin d) (c : Fin (if j.1 + 1 < d then 3 else 2)) : Bool :=
  if h0 : c.1 = 0 then
    if h : j.1 = 0 then val else chain ⟨j.1 - 1, by omega⟩
  else if h1 : c.1 = 1 then
    out j
  else
    chain ⟨j.1, by have hc := c.2; split_ifs at hc <;> omega⟩

private lemma spider_chain_prod {K : Type} [Field K] {d : ℕ}
    (val : Bool) (out : Fin d → Bool) (chain : Fin (d - 1) → Bool) :
    (∏ j : Fin d,
      (if ∀ a b : Fin (if j.1 + 1 < d then 3 else 2),
        spiderVal val out chain j a = spiderVal val out chain j b then (1 : K) else 0)) =
    if (∀ j : Fin d, out j = val) ∧ (∀ k : Fin (d - 1), chain k = val) then 1 else 0 := by
  by_cases hall : (∀ j : Fin d, out j = val) ∧ (∀ k : Fin (d - 1), chain k = val)
  · rw [if_pos hall]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [if_pos]; intro a b
    have hval : ∀ c : Fin (if j.1 + 1 < d then 3 else 2), spiderVal val out chain j c = val := by
      intro c; unfold spiderVal
      by_cases h0 : c.1 = 0
      · simp only [h0, ↓reduceDIte]
        by_cases hj0 : j.1 = 0
        · simp [hj0]
        · simp only [hj0, ↓reduceDIte]; exact hall.2 ⟨j.1 - 1, by omega⟩
      · by_cases h1 : c.1 = 1
        · simp only [h1, ↓reduceDIte]; exact hall.1 j
        · simp only [h0, h1, ↓reduceDIte]
          exact hall.2 ⟨j.1, by have hc := c.2; split_ifs at hc <;> omega⟩
    rw [hval a, hval b]
  · rw [if_neg hall]
    by_contra hne
    have h1 : ∀ j : Fin d,
        ∀ a b : Fin (if j.1 + 1 < d then 3 else 2),
          spiderVal val out chain j a = spiderVal val out chain j b := by
      intro j; by_contra hj
      exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj))
    have hind : ∀ n (hn : n < d),
        out ⟨n, hn⟩ = val ∧ (∀ hlt : n + 1 < d, chain ⟨n, by omega⟩ = val) := by
      intro n
      induction n with
      | zero =>
        intro hn
        have h01 := h1 ⟨0, hn⟩ ⟨0, by split_ifs <;> omega⟩ ⟨1, by split_ifs <;> omega⟩
        simp only [spiderVal, ↓reduceDIte, one_ne_zero] at h01
        refine ⟨h01.symm, fun hlt => ?_⟩
        have h02 := h1 ⟨0, hn⟩ ⟨0, by rw [if_pos hlt]; omega⟩ ⟨2, by rw [if_pos hlt]; omega⟩
        simp only [spiderVal, ↓reduceDIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h02
        exact h02.symm
      | succ n ih =>
        intro hn
        have hprev := (ih (by omega)).2 hn
        have h01 := h1 ⟨n + 1, hn⟩ ⟨0, by split_ifs <;> omega⟩ ⟨1, by split_ifs <;> omega⟩
        simp only [spiderVal, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel] at h01
        rw [hprev] at h01
        refine ⟨h01.symm, fun hlt => ?_⟩
        have h02 := h1 ⟨n + 1, hn⟩ ⟨0, by rw [if_pos hlt]; omega⟩ ⟨2, by rw [if_pos hlt]; omega⟩
        simp only [spiderVal, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at h02
        rw [hprev] at h02
        exact h02.symm
    exact hall ⟨fun j => (hind j.1 j.2).1, fun k => (hind k.1 (by omega)).2 (by omega)⟩

private inductive SpiderEdge {Mod IntVar Port Var : Type}
    (modEdge : Mod → ℕ) (d : Var → ℕ) : Type
  | mod (i : Mod) (e : Fin (modEdge i))
  | out (ip : Port)
  | root (iv : IntVar)
  | chain (w : Var) (k : Fin (d w - 1))

private def spiderEdgeEquiv {Mod IntVar Port Var : Type}
    (modEdge : Mod → ℕ) (d : Var → ℕ) :
    SpiderEdge (IntVar := IntVar) (Port := Port) modEdge d ≃
      (Σ i : Mod, Fin (modEdge i)) ⊕ Port ⊕ IntVar ⊕ (Σ w : Var, Fin (d w - 1)) where
  toFun
    | .mod i e => Sum.inl ⟨i, e⟩
    | .out ip => Sum.inr (Sum.inl ip)
    | .root iv => Sum.inr (Sum.inr (Sum.inl iv))
    | .chain w k => Sum.inr (Sum.inr (Sum.inr ⟨w, k⟩))
  invFun
    | Sum.inl ⟨i, e⟩ => .mod i e
    | Sum.inr (Sum.inl ip) => .out ip
    | Sum.inr (Sum.inr (Sum.inl iv)) => .root iv
    | Sum.inr (Sum.inr (Sum.inr ⟨w, k⟩)) => .chain w k
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, e⟩ | ip | iv | ⟨w, k⟩ <;> rfl

/-- Generalized modular network whose modules are either trivalent `TensorNet`s or direct
instances of a finite dictionary of seat tables `W_seat`. -/
private structure AbstractSeatModNet (K : Type) [Field K] (nExt K_seat : ℕ)
    (u_seat : Fin K_seat → ℕ) (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod] where
  modKind : Mod → Option (Fin K_seat)
  trivArity : Mod → ℕ
  trivNet : ∀ m : Mod, TensorNet K (trivArity m)
  hTriv : ∀ m : Mod, (trivNet m).isTrivalent
  wire : ∀ m : Mod, Fin (match modKind m with | none => trivArity m | some r => u_seat r) →
    IntVar ⊕ Fin nExt

private def AbstractSeatModNet.arity {K : Type} [Field K] {nExt K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod) (m : Mod) : ℕ :=
  match M.modKind m with
  | none => M.trivArity m
  | some r => u_seat r

/-- Reindex external wires of a `TensorNet` along an equivalence `e : Fin n₁ ≃ Fin n₂`. -/
private def reindexExt {K : Type} [Field K] {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃ Fin n₂) (N : TensorNet K n₁) : TensorNet K n₂ where
  numVerts := N.numVerts
  numIntEdges := N.numIntEdges
  deg := N.deg
  wire v p := Sum.map id e (N.wire v p)
  int_deg_le_two edge := by
    have heq : (Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
        Sum.map id e (N.wire vp.1 vp.2) = Sum.inl edge) =
        (Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
          N.wire vp.1 vp.2 = Sum.inl edge) := by
      ext vp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases N.wire vp.1 vp.2 <;> simp
    rw [heq]; exact N.int_deg_le_two edge
  ext_deg_le_one b := by
    have heq : (Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
        Sum.map id e (N.wire vp.1 vp.2) = Sum.inr b) =
        (Finset.univ.filter fun vp : Σ v : Fin N.numVerts, Fin (N.deg v) =>
          N.wire vp.1 vp.2 = Sum.inr (e.symm b)) := by
      ext vp; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : N.wire vp.1 vp.2 with
      | inl _ => simp
      | inr b' =>
        simp only [Sum.map_inr, Sum.inr.injEq]
        exact ⟨fun h1 => by rw [← h1, e.symm_apply_apply], fun h1 => by rw [h1, e.apply_symm_apply]⟩
    rw [heq]; exact N.ext_deg_le_one (e.symm b)
  table := N.table

private lemma reindexExt_eval {K : Type} [Field K] {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃ Fin n₂) (N : TensorNet K n₁) (x : Fin n₂ → Bool) :
    (reindexExt e N).eval x = N.eval (x ∘ e) := by
  unfold TensorNet.eval reindexExt
  refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun v _ => ?_
  congr 1; funext p
  cases hw : N.wire v p <;> simp [hw]

private def AbstractSeatModNet.modNet {K : Type} [Field K] {nExt K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod) (m : Mod) :
    TensorNet K (M.arity m) :=
  match h : M.modKind m with
  | none =>
      reindexExt (finCongr (by dsimp [AbstractSeatModNet.arity]; rw [h])) (M.trivNet m)
  | some r =>
      singleVertNet (M.arity m)
        (fun y => W_seat r (fun q => y (Fin.cast (by dsimp [AbstractSeatModNet.arity]; rw [h]) q)))

private lemma fin_cast_self {n : ℕ} (h : n = n) (p : Fin n) : Fin.cast h p = p := rfl

private lemma AbstractSeatModNet.modNet_eval_none {K : Type} [Field K] {nExt K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod) (m : Mod)
    (h : M.modKind m = none) (y : Fin (M.arity m) → Bool) :
    (M.modNet m).eval y =
      (M.trivNet m).eval (fun p => y (Fin.cast (by dsimp [AbstractSeatModNet.arity]; rw [h]) p)) := by
  unfold AbstractSeatModNet.modNet
  split
  · rw [reindexExt_eval]; rfl
  · rename_i r hr; rw [h] at hr; cases hr

private lemma AbstractSeatModNet.modNet_eval_none' {K : Type} [Field K] {nExt K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod) (m : Mod)
    (h : M.modKind m = none) (assign : IntVar → Bool) (x : Fin nExt → Bool)
    (w : Fin (M.trivArity m) → IntVar ⊕ Fin nExt)
    (hw : ∀ p : Fin (M.trivArity m),
      M.wire m ⟨p.1, by have := p.2; rw [h]; exact this⟩ = w p) :
    (M.modNet m).eval (fun p => Sum.elim assign x (M.wire m p)) =
      (M.trivNet m).eval (fun p => Sum.elim assign x (w p)) := by
  rw [M.modNet_eval_none m h]; congr 1; funext p; exact congrArg (Sum.elim assign x) (hw p)

private lemma AbstractSeatModNet.modNet_eval_some {K : Type} [Field K] {nExt K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod) (m : Mod) (r : Fin K_seat)
    (h : M.modKind m = some r) (y : Fin (M.arity m) → Bool) :
    (M.modNet m).eval y =
      W_seat r (fun p => y (Fin.cast (by dsimp [AbstractSeatModNet.arity]; rw [h]) p)) := by
  unfold AbstractSeatModNet.modNet
  split
  · rename_i hr; rw [h] at hr; cases hr
  · rename_i r' hr; rw [h] at hr; injection hr with hrr; subst hrr
    rw [singleVertNet_eval]

private lemma AbstractSeatModNet.modNet_verts {K : Type} [Field K] {nExt K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod) (m : Mod) :
    ∀ v : Fin (M.modNet m).numVerts,
      (M.modNet m).deg v ≤ 3 ∨
      ∃ (r : Fin K_seat) (hdeg : (M.modNet m).deg v = u_seat r),
        ∀ y : Fin ((M.modNet m).deg v) → Bool,
          (M.modNet m).table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q)) := by
  unfold AbstractSeatModNet.modNet
  split
  · intro v; exact Or.inl (M.hTriv m v)
  · rename_i r h; intro v; right
    refine ⟨r, by dsimp [singleVertNet, AbstractSeatModNet.arity]; rw [h], fun y => ?_⟩
    rfl

private lemma AbstractSeatModNet.modNet_baseSize {K : Type} [Field K] {nExt K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod) (m : Mod) :
    (M.modNet m).numVerts + (M.modNet m).numIntEdges =
      match M.modKind m with
      | none => (M.trivNet m).numVerts + (M.trivNet m).numIntEdges
      | some _ => 1 := by
  unfold AbstractSeatModNet.modNet
  split <;> rename_i h
  · conv_rhs => rw [h]
    rfl
  · conv_rhs => rw [h]
    rfl

/-- Compile an `AbstractSeatModNet` into a concrete `TensorNet K nExt` using copy-spiders
for all shared variables (preserving trivalent or `W_seat` vertex classification). -/
private lemma AbstractSeatModNet.compile_exists {K : Type} [Field K] {nExt K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {IntVar Mod : Type} [Fintype IntVar] [Fintype Mod]
    (M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod) :
    ∃ N : TensorNet K nExt,
      (∀ v : Fin N.numVerts,
        N.deg v ≤ 3 ∨
        ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
          ∀ y : Fin (N.deg v) → Bool,
            N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
      (∀ x : Fin nExt → Bool,
        N.eval x =
          ∑ assign : IntVar → Bool,
            ∏ m : Mod, (M.modNet m).eval (fun p => Sum.elim assign x (M.wire m p))) ∧
      N.size ≤ (∑ m : Mod, ((M.modNet m).numVerts + (M.modNet m).numIntEdges + 3 * M.arity m)) +
        Fintype.card IntVar + nExt := by
  let Port := Σ i : Mod, Fin (M.arity i)
  let Var := IntVar ⊕ Fin nExt
  let tgt : Port → Var := fun ip => M.wire ip.1 ip.2
  let fiber (w : Var) := { ip : Port // tgt ip = w }
  let d (w : Var) : ℕ := Fintype.card (fiber w)
  let eFiber (w : Var) : fiber w ≃ Fin (d w) := Fintype.equivFin (fiber w)
  let V := (Σ i : Mod, Fin (M.modNet i).numVerts) ⊕ (Σ w : Var, Fin (d w))
  let E := SpiderEdge (IntVar := IntVar) (Port := Port) (fun i => (M.modNet i).numIntEdges) d
  let _ : Fintype E := Fintype.ofEquiv _ (spiderEdgeEquiv (IntVar := IntVar) (Port := Port)
    (fun i => (M.modNet i).numIntEdges) d).symm
  let degV : V → ℕ
    | Sum.inl ⟨i, v⟩ => (M.modNet i).deg v
    | Sum.inr ⟨w, j⟩ => if j.1 + 1 < d w then 3 else 2
  let wireV : ∀ v : V, Fin (degV v) → E ⊕ Fin nExt
    | Sum.inl ⟨i, v⟩, q =>
      match (M.modNet i).wire v q with
      | Sum.inl e => Sum.inl (.mod i e)
      | Sum.inr p => Sum.inl (.out ⟨i, p⟩)
    | Sum.inr ⟨w, j⟩, q =>
      if hq0 : q.1 = 0 then
        if h : j.1 = 0 then
          match w with
          | Sum.inl iv => Sum.inl (.root iv)
          | Sum.inr b => Sum.inr b
        else Sum.inl (.chain w ⟨j.1 - 1, by omega⟩)
      else if hq1 : q.1 = 1 then
        Sum.inl (.out ((eFiber w).symm j).1)
      else
        Sum.inl (.chain w ⟨j.1, by
          have hq2 : q.1 < degV (Sum.inr ⟨w, j⟩) := q.2
          dsimp [degV] at hq2
          split_ifs at hq2 <;> omega⟩)
  let tableV : ∀ v : V, (Fin (degV v) → Bool) → K
    | Sum.inl ⟨i, v⟩, f => (M.modNet i).table v f
    | Sum.inr ⟨_, _⟩, f => if ∀ a b, f a = f b then 1 else 0
  have hint : ∀ e : E,
      (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) => wireV vp.1 vp.2 = Sum.inl e).card ≤ 2 := by
    intro e
    cases e with
    | mod i₀ e₀ =>
      let S := Finset.univ.filter fun vp : Σ v : Fin (M.modNet i₀).numVerts, Fin ((M.modNet i₀).deg v) =>
        (M.modNet i₀).wire vp.1 vp.2 = Sum.inl e₀
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.mod i₀ e₀)) ⊆
          S.image (fun vp => ⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩) := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.modNet i).wire v q with
          | inl e' =>
            rw [hw] at hvp; injection hvp with h1; cases h1
            exact Finset.mem_image.mpr ⟨⟨v, q⟩, by simp [S, hw], rfl⟩
          | inr _ => rw [hw] at hvp; simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
        ((M.modNet i₀).int_deg_le_two e₀)
    | out ip₀ =>
      rcases ip₀ with ⟨i₀, p₀⟩
      let S := Finset.univ.filter fun vp : Σ v : Fin (M.modNet i₀).numVerts, Fin ((M.modNet i₀).deg v) =>
        (M.modNet i₀).wire vp.1 vp.2 = Sum.inr p₀
      let w₀ : Var := tgt ⟨i₀, p₀⟩
      let j₀ : Fin (d w₀) := eFiber w₀ ⟨⟨i₀, p₀⟩, rfl⟩
      let sp : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, j₀⟩, ⟨1, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.out ⟨i₀, p₀⟩)) ⊆
          S.image (fun vp => ⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩) ∪ {sp} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp
          cases hw : (M.modNet i).wire v q with
          | inl _ => rw [hw] at hvp; simp at hvp
          | inr p' =>
            rw [hw] at hvp; injection hvp with h1; injection h1 with hsig
            rcases Sigma.mk.inj_iff.mp hsig with ⟨rfl, hp⟩; cases eq_of_heq hp
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨v, q⟩, by simp [S, hw], rfl⟩)
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; injection hvp with h1; injection h1 with hEq
              have hw : w = w₀ := by
                have h2 := ((eFiber w).symm j).2; rw [hEq] at h2; exact h2.symm
              subst hw
              have hj : j = j₀ := by
                apply (eFiber w₀).symm.injective
                exact Subtype.ext (hEq.trans (congrArg Subtype.val
                  ((eFiber w₀).symm_apply_apply ⟨⟨i₀, p₀⟩, rfl⟩).symm))
              subst hj
              have hqeq : q = sp.2 := Fin.ext hq1
              exact Finset.mem_union_right _ (by simp [sp, hqeq])
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 : (S.image (fun vp => (⟨Sum.inl ⟨i₀, vp.1⟩, vp.2⟩ : Σ v : V, Fin (degV v)))).card ≤ 1 :=
        Finset.card_image_le.trans ((M.modNet i₀).ext_deg_le_one p₀)
      have h2 : ({sp} : Finset (Σ v : V, Fin (degV v))).card = 1 := Finset.card_singleton sp
      exact hle.trans (by omega)
    | root iv₀ =>
      by_cases hd : 0 < d (Sum.inl iv₀)
      · let sp : Σ v : V, Fin (degV v) :=
          ⟨Sum.inr ⟨Sum.inl iv₀, ⟨0, hd⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
        have hsub :
            (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
              wireV vp.1 vp.2 = Sum.inl (.root iv₀)) ⊆ {sp} := by
          intro vp hvp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
          rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
          · dsimp [wireV] at hvp; cases hw : (M.modNet i).wire v q <;> rw [hw] at hvp <;> simp at hvp
          · dsimp [wireV] at hvp
            by_cases hq0 : q.1 = 0
            · simp only [hq0, ↓reduceDIte] at hvp
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte] at hvp
                cases w with
                | inl iv =>
                  injection hvp with h1; injection h1 with h2; subst h2
                  have hj : j = ⟨0, hd⟩ := Fin.ext hj0; subst hj
                  exact Finset.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq (Fin.ext hq0)))
                | inr _ => simp at hvp
              · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
            · by_cases hq1 : q.1 = 1
              · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
              · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
        have h1 : (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.root iv₀)).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_singleton sp).le
        omega
      · have hempty :
            (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
              wireV vp.1 vp.2 = Sum.inl (.root iv₀)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro vp _ hvp
          rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
          · dsimp [wireV] at hvp; cases hw : (M.modNet i).wire v q <;> rw [hw] at hvp <;> simp at hvp
          · dsimp [wireV] at hvp
            by_cases hq0 : q.1 = 0
            · simp only [hq0, ↓reduceDIte] at hvp
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte] at hvp
                cases w with
                | inl iv =>
                  injection hvp with h1; injection h1 with h2; subst h2
                  exact hd (Nat.pos_of_ne_zero (by omega))
                | inr _ => simp at hvp
              · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
            · by_cases hq1 : q.1 = 1
              · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
              · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
        rw [hempty]; simp
    | chain w₀ k₀ =>
      have hk1 : k₀.1 + 1 < d w₀ := by omega
      let sp1 : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, ⟨k₀.1, by omega⟩⟩, ⟨2, by dsimp [degV]; rw [if_pos hk1]; omega⟩⟩
      let sp2 : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨w₀, ⟨k₀.1 + 1, hk1⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inl (.chain w₀ k₀)) ⊆ {sp1, sp2} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp; cases hw : (M.modNet i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp; cases w <;> simp at hvp
            · simp only [hj0, ↓reduceDIte] at hvp; injection hvp with h1; cases h1
              have hj : j = ⟨j.1 - 1 + 1, hk1⟩ := Fin.ext (show j.1 = j.1 - 1 + 1 by omega)
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
                (Sigma.ext (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq hj)))
                  ((Fin.heq_ext_iff (congrArg (fun u => degV (Sum.inr ⟨w₀, u⟩)) hj)).mpr hq0)))
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp
              have hq2 : q.1 < degV (Sum.inr ⟨w, j⟩) := q.2
              dsimp [degV] at hq2
              have hqeq : q.1 = 2 := by split_ifs at hq2 <;> omega
              injection hvp with h1; cases h1
              exact Finset.mem_insert_self sp1 _ |> fun h => by
                convert h using 1; exact Sigma.ext rfl (heq_of_eq (Fin.ext hqeq))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hext : ∀ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) => wireV vp.1 vp.2 = Sum.inr b).card ≤ 1 := by
    intro b
    by_cases hd : 0 < d (Sum.inr b)
    · let sp : Σ v : V, Fin (degV v) :=
        ⟨Sum.inr ⟨Sum.inr b, ⟨0, hd⟩⟩, ⟨0, by dsimp [degV]; split_ifs <;> omega⟩⟩
      have hsub :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inr b) ⊆ {sp} := by
        intro vp hvp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp; cases hw : (M.modNet i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp
              cases w with
              | inl _ => simp at hvp
              | inr b' =>
                simp only [Sum.inr.injEq] at hvp; subst hvp
                have hj : j = ⟨0, hd⟩ := Fin.ext hj0; subst hj
                exact Finset.mem_singleton.mpr (Sigma.ext rfl (heq_of_eq (Fin.ext hq0)))
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hempty :
          (Finset.univ.filter fun vp : Σ v : V, Fin (degV v) =>
            wireV vp.1 vp.2 = Sum.inr b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro vp _ hvp
        rcases vp with ⟨(⟨i, v⟩ | ⟨w, j⟩), q⟩
        · dsimp [wireV] at hvp; cases hw : (M.modNet i).wire v q <;> rw [hw] at hvp <;> simp at hvp
        · dsimp [wireV] at hvp
          by_cases hq0 : q.1 = 0
          · simp only [hq0, ↓reduceDIte] at hvp
            by_cases hj0 : j.1 = 0
            · simp only [hj0, ↓reduceDIte] at hvp
              cases w with
              | inl _ => simp at hvp
              | inr b' =>
                simp only [Sum.inr.injEq] at hvp; subst hvp
                exact hd (Nat.pos_of_ne_zero (by omega))
            · simp only [hj0, ↓reduceDIte] at hvp; simp at hvp
          · by_cases hq1 : q.1 = 1
            · simp only [hq1, ↓reduceDIte] at hvp; simp at hvp
            · simp only [hq0, hq1, ↓reduceDIte] at hvp; simp at hvp
      rw [hempty]; simp
  let A : AbstractNet K nExt :=
    { V := V, E := E, deg := degV, wire := wireV,
      int_deg_le_two := hint, ext_deg_le_one := hext, table := tableV }
  let P : ∀ deg : ℕ, ((Fin deg → Bool) → K) → Prop := fun deg tbl =>
    deg ≤ 3 ∨ ∃ (r : Fin K_seat) (hdeg : deg = u_seat r),
      ∀ y : Fin deg → Bool, tbl y = W_seat r (fun q => y (Fin.cast hdeg.symm q))
  have hP : ∀ v : A.V, P (A.deg v) (A.table v) := by
    rintro (⟨i, v⟩ | ⟨w, j⟩)
    · exact M.modNet_verts i v
    · left; dsimp [A, degV]; split_ifs <;> omega
  obtain ⟨N, hNP, hNeval, hNsize⟩ := A.toTensorNet_exists P hP
  refine ⟨N, hNP, fun x => ?_, ?_⟩
  · rw [hNeval]
    simp only [AbstractNet.eval, A]
    let eAssign : (E → Bool) ≃
        ((i : Mod) → Fin (M.modNet i).numIntEdges → Bool) ×
        ((Port → Bool) × ((IntVar → Bool) × ((w : Var) → Fin (d w - 1) → Bool))) :=
      { toFun := fun f =>
          (fun i e => f (.mod i e), fun ip => f (.out ip),
            fun iv => f (.root iv), fun w k => f (.chain w k))
        invFun := fun ⟨fMod, fOut, fRoot, fChain⟩ e =>
          match e with
          | .mod i e => fMod i e
          | .out ip => fOut ip
          | .root iv => fRoot iv
          | .chain w k => fChain w k
        left_inv := fun f => by funext e; cases e <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← eAssign.symm.sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    trans ∑ assignOut : Port → Bool, ∑ assignRoot : IntVar → Bool,
        ∑ assignChain : (w : Var) → Fin (d w - 1) → Bool,
        ∑ assignMod : (i : Mod) → Fin (M.modNet i).numIntEdges → Bool,
          (∏ v : V, tableV v (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x (wireV v p)))
    · refine Finset.sum_congr rfl fun assignOut _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun assignRoot _ => ?_
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun assignRoot _ => ?_
    let val : Var → Bool := Sum.elim assignRoot x
    have hfact : ∀ assignOut assignChain assignMod,
        (∏ v : V, tableV v (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x (wireV v p))) =
        (∏ i : Mod, ∏ v : Fin (M.modNet i).numVerts,
          (M.modNet i).table v (fun q => Sum.elim (assignMod i) (fun p => assignOut ⟨i, p⟩) ((M.modNet i).wire v q))) *
        (if (∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
            (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0) := by
      intro assignOut assignChain assignMod
      rw [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_sigma]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => ?_
        dsimp only [tableV]; congr 1; funext q; dsimp [wireV]
        cases hw : (M.modNet i).wire v q <;> rfl
      · have hsp : ∀ w : Var,
            (∏ j : Fin (d w),
              tableV (Sum.inr ⟨w, j⟩)
                (fun p => Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x
                  (wireV (Sum.inr ⟨w, j⟩) p))) =
            if (∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
               (∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0 := by
          intro w
          have hrew := spider_chain_prod (K := K) (val w)
            (fun j => assignOut ((eFiber w).symm j).1) (assignChain w)
          rw [← hrew]
          refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [tableV]
          have harg : ∀ c : Fin (degV (Sum.inr ⟨w, j⟩)),
              Sum.elim (eAssign.symm (assignMod, assignOut, assignRoot, assignChain)) x
                (wireV (Sum.inr ⟨w, j⟩) c) =
              spiderVal (val w) (fun j => assignOut ((eFiber w).symm j).1) (assignChain w) j c := by
            intro c; dsimp [wireV, spiderVal]
            by_cases hq0 : c.1 = 0
            · simp only [hq0, ↓reduceDIte]
              by_cases hj0 : j.1 = 0
              · simp only [hj0, ↓reduceDIte]; cases w <;> rfl
              · simp only [hj0, ↓reduceDIte]; rfl
            · by_cases hq1 : c.1 = 1
              · simp only [hq1, ↓reduceDIte]; rfl
              · simp only [hq0, hq1, ↓reduceDIte]; rfl
          simp only [harg]; rfl
        simp_rw [hsp]
        by_cases hall : (∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
            (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w)
        · rw [if_pos hall]; exact Finset.prod_eq_one fun w _ => if_pos ⟨hall.1 w, hall.2 w⟩
        · rw [if_neg hall]
          have hex : ∃ w : Var, ¬ ((∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
              (∀ k : Fin (d w - 1), assignChain w k = val w)) := by
            by_contra h; push Not at h
            exact hall ⟨fun w => (h w).1, fun w => (h w).2⟩
          obtain ⟨w, hw⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ w) (if_neg hw)
    simp_rw [hfact]
    let goodOut : Port → Bool := fun ip => val (tgt ip)
    let goodChain : (w : Var) → Fin (d w - 1) → Bool := fun w _ => val w
    have hcond : ∀ assignOut assignChain,
        ((∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
          (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w)) ↔
        (assignOut = goodOut ∧ assignChain = goodChain) := by
      intro assignOut assignChain
      constructor
      · rintro ⟨ho, hc⟩
        refine ⟨funext fun ip => ?_, funext fun w => funext fun k => hc w k⟩
        have h1 := ho (tgt ip) (eFiber (tgt ip) ⟨ip, rfl⟩)
        simpa [goodOut] using h1
      · rintro ⟨rfl, rfl⟩
        refine ⟨fun w j => ?_, fun _ _ => rfl⟩
        dsimp [goodOut]; rw [((eFiber w).symm j).2]
    have hcollapse :
        (∑ assignOut : Port → Bool, ∑ assignChain : (w : Var) → Fin (d w - 1) → Bool,
          ∑ assignMod : (i : Mod) → Fin (M.modNet i).numIntEdges → Bool,
            (∏ i : Mod, ∏ v : Fin (M.modNet i).numVerts,
              (M.modNet i).table v (fun q => Sum.elim (assignMod i) (fun p => assignOut ⟨i, p⟩) ((M.modNet i).wire v q))) *
            (if (∀ w : Var, ∀ j : Fin (d w), assignOut ((eFiber w).symm j).1 = val w) ∧
                (∀ w : Var, ∀ k : Fin (d w - 1), assignChain w k = val w) then (1 : K) else 0)) =
        ∑ assignMod : (i : Mod) → Fin (M.modNet i).numIntEdges → Bool,
          ∏ i : Mod, ∏ v : Fin (M.modNet i).numVerts,
            (M.modNet i).table v (fun q => Sum.elim (assignMod i) (fun p => goodOut ⟨i, p⟩) ((M.modNet i).wire v q)) := by
      rw [Finset.sum_eq_single goodOut]
      · rw [Finset.sum_eq_single goodChain]
        · refine Finset.sum_congr rfl fun assignMod _ => ?_
          rw [if_pos ((hcond goodOut goodChain).mpr ⟨rfl, rfl⟩), mul_one]
        · intro ch _ hch
          refine Finset.sum_eq_zero fun assignMod _ => ?_
          rw [if_neg (fun h => hch ((hcond goodOut ch).mp h).2), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ao _ hao
        refine Finset.sum_eq_zero fun ch _ => Finset.sum_eq_zero fun assignMod _ => ?_
        rw [if_neg (fun h => hao ((hcond ao ch).mp h).1), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse]
    symm
    simp only [TensorNet.eval]
    rw [Fintype.prod_sum]
  · rw [hNsize]
    have hsum_d : (∑ w : Var, d w) = ∑ i : Mod, M.arity i := by
      have h1 : (∑ w : Var, d w) = Fintype.card Port := by
        simpa [d, fiber, Fintype.card_sigma] using
          (Fintype.card_congr (Equiv.sigmaFiberEquiv tgt))
      rw [h1]; simp [Port, Fintype.card_sigma]
    have hcardV : Fintype.card V = (∑ i : Mod, (M.modNet i).numVerts) + ∑ i : Mod, M.arity i := by
      simp only [V, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hsum_d]
    have hcardE : Fintype.card E =
        (∑ i : Mod, (M.modNet i).numIntEdges) + (∑ i : Mod, M.arity i) +
          Fintype.card IntVar + (∑ w : Var, (d w - 1)) := by
      rw [Fintype.card_congr (spiderEdgeEquiv (IntVar := IntVar) (Port := Port)
        (fun i => (M.modNet i).numIntEdges) d)]
      simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Port]
      omega
    have hchain_le : (∑ w : Var, (d w - 1)) ≤ ∑ i : Mod, M.arity i := by
      rw [← hsum_d]; exact Finset.sum_le_sum fun w _ => Nat.sub_le _ _
    have hsum_split :
        (∑ i : Mod, ((M.modNet i).numVerts + (M.modNet i).numIntEdges + 3 * M.arity i)) =
        (∑ i : Mod, (M.modNet i).numVerts) + (∑ i : Mod, (M.modNet i).numIntEdges) +
          3 * ∑ i : Mod, M.arity i := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcardV, hcardE, hsum_split]
    omega

/-- Helper: gated binary-tree trivalent expansion of `fun (act, y) => if act then f y else 1`. -/
private lemma gatedTableTreeNet_exists {K : Type} [Field K] :
    ∀ (d : ℕ) (f : (Fin d → Bool) → K),
      ∃ N : TensorNet K (d + 1), N.isTrivalent ∧
        N.eval = (fun x => if x 0 = true then f (fun i => x i.succ) else 1) ∧
        N.size + 10 * d + 40 ≤ 100 * 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro f
    let g : (Fin 1 → Bool) → K := fun x => if x 0 = true then f Fin.elim0 else 1
    refine ⟨singleVertNet 1 g, singleVertNet_isTrivalent (by omega) g,
      funext fun x => by
        rw [singleVertNet_eval]; dsimp [g]; split_ifs
        · congr 1; exact funext fun i => Fin.elim0 i
        · rfl,
      by unfold TensorNet.size singleVertNet; norm_num⟩
  | succ d ih =>
    intro f
    by_cases hd : d + 2 ≤ 3
    · let g : (Fin (d + 2) → Bool) → K := fun x => if x 0 = true then f (fun i => x i.succ) else 1
      refine ⟨singleVertNet (d + 2) g, singleVertNet_isTrivalent hd g,
        funext (singleVertNet_eval (d + 2) g), ?_⟩
      dsimp only [TensorNet.size, singleVertNet]
      have hpow : 2 ≤ 2 ^ (d + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · let f0 : (Fin d → Bool) → K := fun y => f (Fin.cons false y)
      let f1 : (Fin d → Bool) → K := fun y => f (Fin.cons true y)
      obtain ⟨N0, hT0, hE0, hS0⟩ := ih f0
      obtain ⟨N1, hT1, hE1, hS1⟩ := ih f1
      let gateA0 : TensorNet K 3 :=
        singleVertNet 3 (fun a => if a 2 = (a 0 && !a 1) then 1 else 0)
      let gateA1 : TensorNet K 3 :=
        singleVertNet 3 (fun a => if a 2 = (a 0 && a 1) then 1 else 0)
      let ar : Fin 4 → ℕ
        | ⟨0, _⟩ => 3
        | ⟨1, _⟩ => 3
        | ⟨2, _⟩ => d + 1
        | ⟨3, _⟩ => d + 1
      let nets : ∀ m : Fin 4, TensorNet K (ar m)
        | ⟨0, _⟩ => gateA0
        | ⟨1, _⟩ => gateA1
        | ⟨2, _⟩ => N0
        | ⟨3, _⟩ => N1
      let wires : ∀ m : Fin 4, Fin (ar m) → Fin 2 ⊕ Fin (d + 2)
        | ⟨0, _⟩, p =>
          if p.1 = 0 then Sum.inr ⟨0, by omega⟩
          else if p.1 = 1 then Sum.inr ⟨1, by omega⟩
          else Sum.inl ⟨0, by omega⟩
        | ⟨1, _⟩, p =>
          if p.1 = 0 then Sum.inr ⟨0, by omega⟩
          else if p.1 = 1 then Sum.inr ⟨1, by omega⟩
          else Sum.inl ⟨1, by omega⟩
        | ⟨2, _⟩, p =>
          if hp : p.1 = 0 then Sum.inl ⟨0, by omega⟩
          else Sum.inr ⟨p.1 + 1, by have := p.2; dsimp [ar] at this; omega⟩
        | ⟨3, _⟩, p =>
          if hp : p.1 = 0 then Sum.inl ⟨1, by omega⟩
          else Sum.inr ⟨p.1 + 1, by have := p.2; dsimp [ar] at this; omega⟩
      let M : AbstractSeatModNet K (d + 2) 0 Fin.elim0 (fun r => Fin.elim0 r) (Fin 2) (Fin 4) :=
        { modKind := fun _ => none
          trivArity := ar
          trivNet := nets
          hTriv := fun m => by
            fin_cases m
            · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
            · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
            · exact hT0
            · exact hT1
          wire := wires }
      obtain ⟨N, hNv, hNe, hNs⟩ := M.compile_exists
      have hTrivN : N.isTrivalent := fun v => (hNv v).elim id (fun ⟨r, _⟩ => Fin.elim0 r)
      have hEvalN : N.eval = (fun x => if x 0 = true then f (fun i => x i.succ) else 1) := by
        funext x
        rw [hNe]
        let aGood : Fin 2 → Bool := fun j => if j.1 = 0 then (x 0 && !x 1) else (x 0 && x 1)
        have hterm : ∀ assign : Fin 2 → Bool,
            (∏ m : Fin 4, (M.modNet m).eval (fun p => Sum.elim assign x (M.wire m p))) =
            if assign = aGood then
              (if x 0 = true then f (fun i => x i.succ) else 1)
            else 0 := by
          intro assign
          rw [Fin.prod_univ_four]
          have h0 : (M.modNet 0).eval (fun p => Sum.elim assign x (M.wire 0 p)) =
              if assign 0 = (x 0 && !x 1) then 1 else 0 := by
            rw [M.modNet_eval_none 0 rfl]; dsimp [M, nets, gateA0, wires]
            rw [singleVertNet_eval]; simp only [Fin.val_cast]; rfl
          have h1 : (M.modNet 1).eval (fun p => Sum.elim assign x (M.wire 1 p)) =
              if assign 1 = (x 0 && x 1) then 1 else 0 := by
            rw [M.modNet_eval_none 1 rfl]; dsimp [M, nets, gateA1, wires]
            rw [singleVertNet_eval]; simp only [Fin.val_cast]; rfl
          have h2 : (M.modNet 2).eval (fun p => Sum.elim assign x (M.wire 2 p)) =
              if assign 0 = true then f0 (fun i : Fin d => x i.succ.succ) else 1 := by
            rw [M.modNet_eval_none' 2 rfl assign x (wires 2) (fun _ => rfl)]
            dsimp [M, nets, wires]; rw [hE0]
            by_cases ha : assign 0 = true
            · simp [ha, Fin.succ]
            · simp [ha]
          have h3 : (M.modNet 3).eval (fun p => Sum.elim assign x (M.wire 3 p)) =
              if assign 1 = true then f1 (fun i : Fin d => x i.succ.succ) else 1 := by
            rw [M.modNet_eval_none' 3 rfl assign x (wires 3) (fun _ => rfl)]
            dsimp [M, nets, wires]; rw [hE1]
            by_cases ha : assign 1 = true
            · simp [ha, Fin.succ]
            · simp [ha]
          rw [h0, h1, h2, h3]
          by_cases ha : assign = aGood
          · rw [if_pos ha, ha]
            simp only [aGood, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, one_mul]
            cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp only [Bool.false_and, Bool.true_and,
              Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
            · dsimp [f0]; congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i
              · exact hx1.symm
              · rfl
            · dsimp [f1]; congr 1; funext i; refine Fin.cases ?_ (fun j => ?_) i
              · exact hx1.symm
              · rfl
          · rw [if_neg ha]
            have hne : assign 0 ≠ (x 0 && !x 1) ∨ assign 1 ≠ (x 0 && x 1) := by
              by_contra hall; push Not at hall; apply ha; funext j; fin_cases j
              · exact hall.1
              · exact hall.2
            rcases hne with hne0 | hne1
            · rw [if_neg hne0]; ring
            · rw [if_neg hne1]; ring
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hSizeN : N.size + 10 * (d + 1) + 40 ≤ 100 * 2 ^ (d + 1) := by
        have hsum : (∑ m : Fin 4, ((M.modNet m).numVerts + (M.modNet m).numIntEdges + 3 * M.arity m)) ≤
            20 + N0.size + N1.size + 6 * (d + 1) := by
          rw [Fin.sum_univ_four]
          have hb0 : (M.modNet 0).numVerts + (M.modNet 0).numIntEdges = 1 := M.modNet_baseSize 0
          have hb1 : (M.modNet 1).numVerts + (M.modNet 1).numIntEdges = 1 := M.modNet_baseSize 1
          have hb2 : (M.modNet 2).numVerts + (M.modNet 2).numIntEdges = N0.numVerts + N0.numIntEdges :=
            M.modNet_baseSize 2
          have hb3 : (M.modNet 3).numVerts + (M.modNet 3).numIntEdges = N1.numVerts + N1.numIntEdges :=
            M.modNet_baseSize 3
          have ha0 : M.arity 0 = 3 := rfl
          have ha1 : M.arity 1 = 3 := rfl
          have ha2 : M.arity 2 = d + 1 := rfl
          have ha3 : M.arity 3 = d + 1 := rfl
          unfold TensorNet.size at hS0 hS1 ⊢
          omega
        have hc2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
        rw [pow_succ]; omega
      exact ⟨N, hTrivN, hEvalN, hSizeN⟩

/-- Trivalent expansion of any `d`-bit table `f : (Fin d → Bool) → K`. -/
private lemma tableTreeNet_exists {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    ∃ N : TensorNet K d, N.isTrivalent ∧ N.eval = f ∧ N.size ≤ 100 * 2 ^ d + 5 * d + 15 := by
  obtain ⟨Ng, hTg, hEg, hSg⟩ := gatedTableTreeNet_exists d f
  let pinTrue : TensorNet K 1 := singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
  let ar : Fin 2 → ℕ
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => d + 1
  let nets : ∀ m : Fin 2, TensorNet K (ar m)
    | ⟨0, _⟩ => pinTrue
    | ⟨1, _⟩ => Ng
  let wires : ∀ m : Fin 2, Fin (ar m) → Fin 1 ⊕ Fin d
    | ⟨0, _⟩, _ => Sum.inl 0
    | ⟨1, _⟩, p => if hp : p.1 = 0 then Sum.inl 0 else Sum.inr ⟨p.1 - 1, by have := p.2; dsimp [ar] at this; omega⟩
  let M : AbstractSeatModNet K d 0 Fin.elim0 (fun r => Fin.elim0 r) (Fin 1) (Fin 2) :=
    { modKind := fun _ => none
      trivArity := ar
      trivNet := nets
      hTriv := fun m => by
        fin_cases m
        · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
        · exact hTg
      wire := wires }
  obtain ⟨N, hNv, hNe, hNs⟩ := M.compile_exists
  refine ⟨N, fun v => (hNv v).elim id (fun ⟨r, _⟩ => Fin.elim0 r), ?_, ?_⟩
  · funext x; rw [hNe]
    refine (Finset.sum_congr (s₂ := {(fun _ : Fin 1 => true), (fun _ : Fin 1 => false)})
      (by
        ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases ha : a 0
        · right; funext i; rw [Fin.eq_zero i, ha]
        · left; funext i; rw [Fin.eq_zero i, ha])
      (fun _ _ => rfl)).trans ?_
    rw [Finset.sum_pair (by intro h; have := congrFun h 0; cases this)]
    have hfalse : (∏ m : Fin 2, (M.modNet m).eval (fun p => Sum.elim (fun _ => false) x (M.wire m p))) = 0 := by
      rw [Fin.prod_univ_two]
      have h0 : (M.modNet 0).eval (fun p => Sum.elim (fun _ => false) x (M.wire 0 p)) = 0 := by
        rw [M.modNet_eval_none' 0 rfl _ x (wires 0) (fun _ => rfl)]; dsimp [M, nets, pinTrue, wires]; rw [singleVertNet_eval]; simp
      rw [h0, zero_mul]
    have htrue : (∏ m : Fin 2, (M.modNet m).eval (fun p => Sum.elim (fun _ => true) x (M.wire m p))) = f x := by
      rw [Fin.prod_univ_two]
      have h0 : (M.modNet 0).eval (fun p => Sum.elim (fun _ => true) x (M.wire 0 p)) = 1 := by
        rw [M.modNet_eval_none' 0 rfl _ x (wires 0) (fun _ => rfl)]; dsimp [M, nets, pinTrue, wires]; rw [singleVertNet_eval]; simp
      have h1 : (M.modNet 1).eval (fun p => Sum.elim (fun _ => true) x (M.wire 1 p)) = f x := by
        rw [M.modNet_eval_none' 1 rfl _ x (wires 1) (fun _ => rfl)]; dsimp [M, nets, wires]; rw [hEg]
        simp [Fin.succ]
      rw [h0, h1, one_mul]
    rw [htrue, hfalse, add_zero]
  · have hsum : (∑ m : Fin 2, ((M.modNet m).numVerts + (M.modNet m).numIntEdges + 3 * M.arity m)) ≤
        4 + Ng.size + 3 * (d + 1) := by
      rw [Fin.sum_univ_two]
      have hb0 : (M.modNet 0).numVerts + (M.modNet 0).numIntEdges = 1 := M.modNet_baseSize 0
      have hb1 : (M.modNet 1).numVerts + (M.modNet 1).numIntEdges = Ng.numVerts + Ng.numIntEdges :=
        M.modNet_baseSize 1
      have hng : Ng.numVerts + Ng.numIntEdges ≤ Ng.size := Nat.le_add_right _ _
      have ha0 : M.arity 0 = 1 := rfl
      have ha1 : M.arity 1 = d + 1 := rfl
      omega
    have hc1 : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    omega

private lemma netVol_exists_optimal {K : Type} [Field K] {n : ℕ}
    (U : (Fin n → Bool) → K) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U := by
  have hne : { s : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = s }.Nonempty := by
    obtain ⟨N, hT, hE, _⟩ := tableTreeNet_exists n U
    exact ⟨N.size, N, hT, hE, rfl⟩
  exact Nat.sInf_mem hne

private lemma sum_ite_eq_const {α K : Type} [Fintype α] [AddCommMonoid K] (c : α) (v : K) :
    (∑ x : α, if x = c then v else 0) = v := by
  rw [Finset.sum_eq_single c (fun _ _ hx => if_neg hx) (fun hc => absurd (Finset.mem_univ c) hc), if_pos rfl]

/-- Helper for Part 3: evaluating `modNet` matches `modEval` cleanly without dependent-motive issues. -/
private lemma modEval_eq_modNet_eval {K : Type} [Field K] {K_seat : ℕ}
    {u_seat : Fin K_seat → ℕ} {W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K}
    {trivA : ℕ} (trivN : TensorNet K trivA) :
    let ar : Option (Fin K_seat) → ℕ := fun opt =>
      match opt with | none => trivA | some r => u_seat r
    ∀ (opt : Option (Fin K_seat)) (y : Fin (ar opt) → Bool),
      (match h : opt with
        | none => reindexExt (finCongr (by simp [ar, h])) trivN
        | some r => singleVertNet (ar opt)
            (fun z => W_seat r (fun q => z (Fin.cast (by simp [ar, h]) q)))).eval y =
      (match h : opt with
        | none => fun (z : Fin (ar opt) → Bool) => trivN.eval (fun p => z (Fin.cast (by simp [ar, h]) p))
        | some r => fun (z : Fin (ar opt) → Bool) => W_seat r (fun p => z (Fin.cast (by simp [ar, h]) p))) y := by
  intro ar opt
  cases opt with
  | none => intro y; simp [reindexExt_eval]
  | some r => intro y; simp [singleVertNet_eval]

/-- Part 3 wrapper directly matching `SimpleOmega94.compression_prep` Part 3. -/
private lemma seat_mod_net_compile
    (K : Type) [Field K] (nExt K_seat : ℕ)
    (u_seat : Fin K_seat → ℕ)
    (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
    (modKind : Mod → Option (Fin K_seat))
    (trivArity : Mod → ℕ)
    (trivNet : ∀ m : Mod, TensorNet K (trivArity m))
    (hTriv : ∀ m : Mod, (trivNet m).isTrivalent) :
    let arity (m : Mod) : ℕ :=
      match modKind m with
      | none => trivArity m
      | some r => u_seat r
    let modEval (m : Mod) : (Fin (arity m) → Bool) → K :=
      match h : modKind m with
      | none => fun y => (trivNet m).eval (fun p => y (Fin.cast (by simp [arity, h]) p))
      | some r => fun y => W_seat r (fun p => y (Fin.cast (by simp [arity, h]) p))
    let modBaseSize (m : Mod) : ℕ :=
      match modKind m with
      | none => (trivNet m).numVerts + (trivNet m).numIntEdges
      | some _ => 1
    ∀ (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt),
      ∃ N : TensorNet K nExt,
        (∀ v : Fin N.numVerts,
          N.deg v ≤ 3 ∨
          ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
            ∀ y : Fin (N.deg v) → Bool,
              N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
        (∀ x : Fin nExt → Bool,
          N.eval x =
            ∑ assign : IntVar → Bool,
              ∏ m : Mod, modEval m (fun p => Sum.elim assign x (wire m p))) ∧
        N.size ≤ (∑ m : Mod, (modBaseSize m + 3 * arity m)) + Fintype.card IntVar + nExt := by
  intro arity modEval modBaseSize wire
  let M : AbstractSeatModNet K nExt K_seat u_seat W_seat IntVar Mod :=
    { modKind := modKind
      trivArity := trivArity
      trivNet := trivNet
      hTriv := hTriv
      wire := wire }
  obtain ⟨N, hNv, hNe, hNs⟩ := M.compile_exists
  refine ⟨N, hNv, fun x => ?_, ?_⟩
  · rw [hNe]
    refine Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun m _ => ?_
    exact modEval_eq_modNet_eval (W_seat := W_seat) (trivNet m) (modKind m) _
  · refine hNs.trans_eq ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [M.modNet_baseSize]; rfl

/-! ## Section 2: Part 1 — Greedy proper coloring of `Γ^R` -/

private lemma greedy_power_coloring
    (numHost g R numCols : ℕ) (hCols : (g + 1) ^ R ≤ numCols)
    (adj : Fin numHost → Fin numHost → Bool)
    (hSym : ∀ u v, adj u v = adj v u)
    (hIrr : ∀ u, adj u u = false)
    (hDeg : ∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) :
    let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
      Nat.rec (fun u v => u = v)
        (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
    ∃ col : Fin numHost → Fin numCols,
      ∀ u v, u ≠ v → walkReach R u v → col u ≠ col v := by
  intro walkReach
  have hRefl : ∀ r u, walkReach r u u := by
    intro r; induction r with
    | zero => intro u; rfl
    | succ r ih => intro u; exact Or.inl (ih u)
  have hStep : ∀ r u v w, adj u w = true → walkReach r w v → walkReach (r + 1) u v := by
    intro r; induction r with
    | zero =>
      intro u v w hadj hEq; subst hEq
      exact Or.inr ⟨u, rfl, hadj⟩
    | succ r ih =>
      intro u v w hadj hreach
      rcases hreach with hprev | ⟨z, hprev, hz⟩
      · exact Or.inl (ih u v w hadj hprev)
      · exact Or.inr ⟨z, ih u z w hadj hprev, hz⟩
  have hSymReach : ∀ r u v, walkReach r u v → walkReach r v u := by
    intro r; induction r with
    | zero => intro u v h; exact h.symm
    | succ r ih =>
      intro u v h
      rcases h with hprev | ⟨w, hprev, hadj⟩
      · exact Or.inl (ih u v hprev)
      · exact hStep r v u w (by rw [hSym]; exact hadj) (ih u w hprev)
  have hBall : ∀ r u, (Finset.univ.filter fun v => walkReach r u v).card ≤ (g + 1) ^ r := by
    intro r; induction r with
    | zero =>
      intro u
      have hset : (Finset.univ.filter fun v => walkReach 0 u v) = {u} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        change u = v ↔ v = u; exact eq_comm
      rw [hset]; simp
    | succ r ih =>
      intro u
      let B := Finset.univ.filter fun w => walkReach r u w
      let Nbr (w : Fin numHost) := insert w (Finset.univ.filter fun v => adj w v = true)
      have hsub : (Finset.univ.filter fun v => walkReach (r + 1) u v) ⊆ B.biUnion Nbr := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rw [Finset.mem_biUnion]
        rcases hv with hprev | ⟨w, hprev, hadj⟩
        · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩, Finset.mem_insert_self v _⟩
        · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩,
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩
      have hNbrCard : ∀ w, (Nbr w).card ≤ g + 1 := fun w =>
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hDeg w) 1)
      have hBcard : B.card ≤ (g + 1) ^ r := ih u
      have hcard_le : (Finset.univ.filter fun v => walkReach (r + 1) u v).card ≤ (g + 1) ^ (r + 1) :=
        calc (Finset.univ.filter fun v => walkReach (r + 1) u v).card
            ≤ (B.biUnion Nbr).card := Finset.card_le_card hsub
          _ ≤ ∑ w ∈ B, (Nbr w).card := Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ B, (g + 1) := Finset.sum_le_sum fun w _ => hNbrCard w
          _ = B.card * (g + 1) := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ (g + 1) ^ r * (g + 1) := Nat.mul_le_mul_right _ hBcard
          _ = (g + 1) ^ (r + 1) := by rw [pow_succ]
      exact by convert hcard_le
  -- Greedy coloring by induction on `k ≤ numHost`
  have hGreedy : ∀ (k : ℕ) (hk : k ≤ numHost),
      ∃ c : Fin k → Fin numCols,
        ∀ i j : Fin k, i ≠ j →
          walkReach R ⟨i.1, lt_of_lt_of_le i.2 hk⟩ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ →
          c i ≠ c j := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc⟩ := ih (by omega)
      let uk : Fin numHost := ⟨k, hk⟩
      let badIdx : Finset (Fin k) :=
        Finset.univ.filter fun i : Fin k => walkReach R uk ⟨i.1, by omega⟩
      let forb : Finset (Fin numCols) := badIdx.image c
      have hbad_card : badIdx.card < (g + 1) ^ R := by
        let emb : Fin k ↪ Fin numHost :=
          ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hsub : badIdx.map emb ⊆ (Finset.univ.filter fun v => walkReach R uk v).erase uk := by
          intro v hv
          rw [Finset.mem_map] at hv
          rcases hv with ⟨i, hi, rfl⟩
          simp only [badIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_erase]
          exact ⟨Fin.ne_of_val_ne (show i.1 ≠ k by have := i.2; omega),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        have hmem_uk : uk ∈ Finset.univ.filter fun v => walkReach R uk v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRefl R uk⟩
        have hcard1 : badIdx.card ≤ ((Finset.univ.filter fun v => walkReach R uk v).erase uk).card := by
          rw [← Finset.card_map emb]; exact Finset.card_le_card hsub
        have hcard2 := Finset.card_erase_add_one hmem_uk
        have hcard3 := hBall R uk
        omega
      have hforb_lt : forb.card < Fintype.card (Fin numCols) := by
        rw [Fintype.card_fin]
        exact (Finset.card_image_le).trans_lt (lt_of_lt_of_le hbad_card hCols)
      have hex_col : ∃ col_k : Fin numCols, col_k ∉ forb := by
        by_contra hall; push Not at hall
        have huniv : Finset.univ ⊆ forb := fun x _ => hall x
        have := Finset.card_le_card huniv
        rw [Finset.card_univ] at this
        omega
      obtain ⟨col_k, hcol_k⟩ := hex_col
      refine ⟨Fin.snoc c col_k, fun i j => ?_⟩
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij _; exact absurd rfl hij
      · intro _ hreach
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro heq; apply hcol_k
        rw [Finset.mem_image]
        refine ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq.symm⟩
        simpa [uk] using hreach
      · intro _ hreach
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        intro heq; apply hcol_k
        rw [Finset.mem_image]
        refine ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq⟩
        exact hSymReach R _ _ (by simpa [uk] using hreach)
      · intro hij hreach
        simp only [Fin.snoc_castSucc]
        exact hc i' j' (fun h => hij (congrArg Fin.castSucc h)) (by simpa using hreach)
  exact hGreedy numHost le_rfl

/-! ## Section 3: Part 4 — Trivalent arithmetic, sum-tree, and first-good selector -/

private lemma bitsToNat_succ {B : ℕ} (a : Fin (B + 1) → Bool) :
    bitsToNat a = bitsToNat (fun i : Fin B => a i.castSucc) + if a (Fin.last B) then 2 ^ B else 0 := by
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]; rfl

private lemma bitsToNat_injective {B : ℕ} : Function.Injective (bitsToNat (m := B)) := by
  induction B with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ B ih =>
    intro a b hab
    rw [bitsToNat_succ, bitsToNat_succ] at hab
    have hltA := bitsToNat_lt (fun i : Fin B => a i.castSucc)
    have hltB := bitsToNat_lt (fun i : Fin B => b i.castSucc)
    have hlast : a (Fin.last B) = b (Fin.last B) := by
      cases ha : a (Fin.last B) <;> cases hb : b (Fin.last B) <;> simp_all <;> omega
    have hlo : bitsToNat (fun i : Fin B => a i.castSucc) = bitsToNat (fun i : Fin B => b i.castSucc) := by
      rw [hlast] at hab; omega
    have hlo' := ih hlo
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hlo' j) i

private lemma bitsToNat_testBit_eq {B n : ℕ} :
    bitsToNat (fun i : Fin B => Nat.testBit n i.1) = n % 2 ^ B := by
  induction B with
  | zero => simp [bitsToNat, Nat.mod_one]
  | succ B ih =>
    rw [bitsToNat_succ]
    have hih : bitsToNat (fun i : Fin B => Nat.testBit n i.1) = n % 2 ^ B := ih
    change bitsToNat (fun i : Fin B => Nat.testBit n i.1) +
        (if Nat.testBit n B then 2 ^ B else 0) = n % 2 ^ (B + 1)
    rw [hih, Nat.testBit_eq_decide_div_mod_eq, Nat.mod_pow_succ]
    have hmod : n / 2 ^ B % 2 = 0 ∨ n / 2 ^ B % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1, add_comm]

private lemma bitsToNat_testBit_of_lt {B n : ℕ} (hn : n < 2 ^ B) :
    bitsToNat (fun i : Fin B => Nat.testBit n i.1) = n := by
  rw [bitsToNat_testBit_eq, Nat.mod_eq_of_lt hn]

/-- (4a) `B`-bit addition indicator `bitsToNat a + bitsToNat b = bitsToNat c`. -/
private lemma addFun_vol_le (K : Type) [Field K] (B : ℕ) :
    let addFun : (Fin (3 * B) → Bool) → K := fun x =>
      let a : Fin B → Bool := fun i => x ⟨i.1, by omega⟩
      let b : Fin B → Bool := fun i => x ⟨B + i.1, by omega⟩
      let c : Fin B → Bool := fun i => x ⟨2 * B + i.1, by omega⟩
      if bitsToNat a + bitsToNat b = bitsToNat c then 1 else 0
    netVol K addFun ≤ 4000 * (B + 1) := by
  intro addFun
  let fullAddTbl : (Fin 5 → Bool) → K := fun y =>
    let ai := if y 0 then 1 else 0
    let bi := if y 1 then 1 else 0
    let ci := if y 2 then 1 else 0
    let cin := if y 3 then 1 else 0
    let cout := if y 4 then 1 else 0
    if ai + bi + cin = ci + 2 * cout then 1 else 0
  obtain ⟨Nfa, hTfa, hEfa, hSfa⟩ := tableTreeNet_exists 5 fullAddTbl
  let pinZero : TensorNet K 1 := singleVertNet 1 (fun y => if y 0 = false then 1 else 0)
  let IntVar := Fin (B + 1)
  let Mod := Fin 2 ⊕ Fin B
  let ar : Mod → ℕ
    | Sum.inl _ => 1
    | Sum.inr _ => 5
  let nets : ∀ m : Mod, TensorNet K (ar m)
    | Sum.inl _ => pinZero
    | Sum.inr _ => Nfa
  let wires : ∀ m : Mod, Fin (ar m) → IntVar ⊕ Fin (3 * B)
    | Sum.inl ⟨0, _⟩, _ => Sum.inl ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩, _ => Sum.inl ⟨B, by omega⟩
    | Sum.inr i, p =>
      match p with
      | ⟨0, _⟩ => Sum.inr ⟨i.1, by omega⟩
      | ⟨1, _⟩ => Sum.inr ⟨B + i.1, by omega⟩
      | ⟨2, _⟩ => Sum.inr ⟨2 * B + i.1, by omega⟩
      | ⟨3, _⟩ => Sum.inl ⟨i.1, by omega⟩
      | ⟨4, _⟩ => Sum.inl ⟨i.1 + 1, by omega⟩
  let M : AbstractSeatModNet K (3 * B) 0 Fin.elim0 (fun r => Fin.elim0 r) IntVar Mod :=
    { modKind := fun _ => none
      trivArity := ar
      trivNet := nets
      hTriv := fun m => by
        rcases m with j | i
        · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
        · exact hTfa
      wire := wires }
  obtain ⟨N, hNv, hNe, hNs⟩ := M.compile_exists
  have hTrivN : N.isTrivalent := fun v => (hNv v).elim id (fun ⟨r, _⟩ => Fin.elim0 r)
  -- Helper: ripple-carry equivalence for any prefix `k ≤ B`
  have hRipple : ∀ (a b c : Fin B → Bool) (carry : Fin (B + 1) → Bool),
      carry ⟨0, by omega⟩ = false →
      (∀ i : Fin B, (if a i then 1 else 0) + (if b i then 1 else 0) + (if carry ⟨i.1, by omega⟩ then 1 else 0) =
        (if c i then 1 else 0) + 2 * (if carry ⟨i.1 + 1, by omega⟩ then 1 else 0)) →
      ∀ k : ℕ, (hk : k ≤ B) →
        (∑ i : Fin k, if a ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) +
        (∑ i : Fin k, if b ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) =
        (∑ i : Fin k, if c ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) +
        (if carry ⟨k, by omega⟩ then 2 ^ k else 0) := by
    intro a b c carry hc0 hstep k
    induction k with
    | zero => intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, hc0, Bool.false_eq_true, ↓reduceIte]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hs := hstep ⟨k, hk⟩
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      have hmul : ((if a ⟨k, hk⟩ then 1 else 0) + (if b ⟨k, hk⟩ then 1 else 0) +
          (if carry ⟨k, by omega⟩ then 1 else 0)) * 2 ^ k =
          ((if c ⟨k, hk⟩ then 1 else 0) + 2 * (if carry ⟨k + 1, by omega⟩ then 1 else 0)) * 2 ^ k := by
        rw [hs]
      have h1 : (if a ⟨k, hk⟩ then 1 else 0) * 2 ^ k = if a ⟨k, hk⟩ then 2 ^ k else 0 := by split_ifs <;> simp
      have h2 : (if b ⟨k, hk⟩ then 1 else 0) * 2 ^ k = if b ⟨k, hk⟩ then 2 ^ k else 0 := by split_ifs <;> simp
      have h3 : (if carry ⟨k, by omega⟩ then 1 else 0) * 2 ^ k = if carry ⟨k, by omega⟩ then 2 ^ k else 0 := by split_ifs <;> simp
      have h4 : (if c ⟨k, hk⟩ then 1 else 0) * 2 ^ k = if c ⟨k, hk⟩ then 2 ^ k else 0 := by split_ifs <;> simp
      have h5 : 2 * (if carry ⟨k + 1, by omega⟩ then 1 else 0) * 2 ^ k = if carry ⟨k + 1, by omega⟩ then 2 ^ (k + 1) else 0 := by
        rw [pow_succ]; split_ifs <;> ring
      linarith
  have hEvalN : N.eval = addFun := by
    funext x
    rw [hNe]
    let a : Fin B → Bool := fun i => x ⟨i.1, by omega⟩
    let b : Fin B → Bool := fun i => x ⟨B + i.1, by omega⟩
    let c : Fin B → Bool := fun i => x ⟨2 * B + i.1, by omega⟩
    let canonCarry : Fin (B + 1) → Bool := fun k =>
      decide (2 ^ k.1 ≤ (∑ i : Fin k.1, if a ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) +
        (∑ i : Fin k.1, if b ⟨i.1, by omega⟩ then 2 ^ i.1 else 0))
    have hprod_eval : ∀ carry : Fin (B + 1) → Bool,
        (∏ m : Mod, (M.modNet m).eval (fun p => Sum.elim carry x (M.wire m p))) =
        if carry ⟨0, by omega⟩ = false ∧ carry ⟨B, by omega⟩ = false ∧
          (∀ i : Fin B, (if a i then 1 else 0) + (if b i then 1 else 0) +
            (if carry ⟨i.1, by omega⟩ then 1 else 0) =
            (if c i then 1 else 0) + 2 * (if carry ⟨i.1 + 1, by omega⟩ then 1 else 0))
        then 1 else 0 := by
      intro carry
      rw [Fintype.prod_sum_type, Fin.prod_univ_two]
      have h0 : (M.modNet (Sum.inl 0)).eval (fun p => Sum.elim carry x (M.wire (Sum.inl 0) p)) =
          if carry ⟨0, by omega⟩ = false then 1 else 0 := by
        rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, pinZero, wires]; rw [singleVertNet_eval]
        simp only [Fin.cast_refl, id_eq]; rfl
      have h1 : (M.modNet (Sum.inl 1)).eval (fun p => Sum.elim carry x (M.wire (Sum.inl 1) p)) =
          if carry ⟨B, by omega⟩ = false then 1 else 0 := by
        rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, pinZero, wires]; rw [singleVertNet_eval]
      have h2 : ∀ i : Fin B, (M.modNet (Sum.inr i)).eval (fun p => Sum.elim carry x (M.wire (Sum.inr i) p)) =
          if (if a i then 1 else 0) + (if b i then 1 else 0) + (if carry ⟨i.1, by omega⟩ then 1 else 0) =
            (if c i then 1 else 0) + 2 * (if carry ⟨i.1 + 1, by omega⟩ then 1 else 0) then 1 else 0 := by
        intro i; rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, wires]; rw [hEfa]; rfl
      rw [h0, h1]; simp_rw [h2]
      by_cases hc : carry ⟨0, by omega⟩ = false ∧ carry ⟨B, by omega⟩ = false ∧
          ∀ i : Fin B, (if a i then 1 else 0) + (if b i then 1 else 0) +
            (if carry ⟨i.1, by omega⟩ then 1 else 0) =
            (if c i then 1 else 0) + 2 * (if carry ⟨i.1 + 1, by omega⟩ then 1 else 0)
      · rw [if_pos hc, if_pos hc.1, if_pos hc.2.1, one_mul, one_mul]
        exact Finset.prod_eq_one fun i _ => if_pos (hc.2.2 i)
      · rw [if_neg hc]
        by_cases h0' : carry ⟨0, by omega⟩ = false
        · by_cases h1' : carry ⟨B, by omega⟩ = false
          · have hex : ∃ i : Fin B, ¬ ((if a i then 1 else 0) + (if b i then 1 else 0) +
                (if carry ⟨i.1, by omega⟩ then 1 else 0) =
                (if c i then 1 else 0) + 2 * (if carry ⟨i.1 + 1, by omega⟩ then 1 else 0)) := by
              by_contra hall; push Not at hall; exact hc ⟨h0', h1', hall⟩
            rcases hex with ⟨i, hi⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
          · rw [if_neg h1']; ring
        · rw [if_neg h0']; ring
    simp_rw [hprod_eval]
    -- Show the condition holds iff `bitsToNat a + bitsToNat b = bitsToNat c ∧ carry = canonCarry`
    have hiff : ∀ carry : Fin (B + 1) → Bool,
        (carry ⟨0, by omega⟩ = false ∧ carry ⟨B, by omega⟩ = false ∧
          ∀ i : Fin B, (if a i then 1 else 0) + (if b i then 1 else 0) +
            (if carry ⟨i.1, by omega⟩ then 1 else 0) =
            (if c i then 1 else 0) + 2 * (if carry ⟨i.1 + 1, by omega⟩ then 1 else 0)) ↔
        (bitsToNat a + bitsToNat b = bitsToNat c ∧ carry = canonCarry) := by
      intro carry; constructor
      · rintro ⟨hc0, hcB, hstep⟩
        have hB := hRipple a b c carry hc0 hstep B le_rfl
        rw [hcB] at hB; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hB
        refine ⟨hB, funext fun k => ?_⟩
        have hk := hRipple a b c carry hc0 hstep k.1 (Nat.lt_succ_iff.mp k.2)
        have hltC : (∑ i : Fin k.1, if c ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) < 2 ^ k.1 :=
          bitsToNat_lt (fun i : Fin k.1 => c ⟨i.1, by omega⟩)
        dsimp only [canonCarry]
        cases hck : carry k <;> rw [hck] at hk <;> simp_all <;> omega
      · rintro ⟨heq, rfl⟩
        have hc0 : canonCarry ⟨0, by omega⟩ = false := by simp [canonCarry]
        have hcB : canonCarry ⟨B, by omega⟩ = false := by
          dsimp [canonCarry]
          have hltC : bitsToNat c < 2 ^ B := bitsToNat_lt c
          have hsum : (∑ i : Fin B, if a ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) +
              (∑ i : Fin B, if b ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) = bitsToNat c := heq
          rw [hsum]; simp [not_le.mpr hltC]
        refine ⟨hc0, hcB, fun i => ?_⟩
        -- For every `k ≤ B`, `(a_lo k + b_lo k) % 2^k = c_lo k` (since `a + b = c` and higher bits are multiples of `2^k`)
        have hmod : ∀ k : ℕ, (hk : k ≤ B) →
            (∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
            (∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) =
            (∑ j : Fin k, if c ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
            (if canonCarry ⟨k, by omega⟩ then 2 ^ k else 0) := by
          intro k hk
          have hsplit : ∀ f : Fin B → Bool,
              bitsToNat f = (∑ j : Fin k, if f ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
                2 ^ k * (∑ j : Fin (B - k), if f ⟨k + j.1, by omega⟩ then 2 ^ j.1 else 0) := by
            intro f
            unfold bitsToNat
            let e : Fin k ⊕ Fin (B - k) ≃ Fin B :=
              (finSumFinEquiv).trans (finCongr (by omega))
            rw [← Fintype.sum_equiv e _ (fun j => if f j then 2 ^ j.1 else 0) (fun _ => rfl)]
            rw [Fintype.sum_sum_type, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hv : (e (Sum.inr j)).1 = k + j.1 := by simp [e, finSumFinEquiv]
            have hfin : e (Sum.inr j) = ⟨k + j.1, by omega⟩ := Fin.ext hv
            rw [hfin]; split_ifs <;> simp [pow_add]
          have haS := hsplit a; have hbS := hsplit b; have hcS := hsplit c
          have hltA := bitsToNat_lt (fun j : Fin k => a ⟨j.1, by omega⟩)
          have hltB := bitsToNat_lt (fun j : Fin k => b ⟨j.1, by omega⟩)
          have hltC := bitsToNat_lt (fun j : Fin k => c ⟨j.1, by omega⟩)
          have hcongr : ((∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
              (∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0)) % 2 ^ k =
              (∑ j : Fin k, if c ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) := by
            have h1 := congrArg (· % 2 ^ k) heq
            rw [haS, hbS, hcS] at h1
            have h2 : ((∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
                2 ^ k * (∑ j : Fin (B - k), if a ⟨k + j.1, by omega⟩ then 2 ^ j.1 else 0) +
                ((∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
                2 ^ k * (∑ j : Fin (B - k), if b ⟨k + j.1, by omega⟩ then 2 ^ j.1 else 0))) =
                ((∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
                (∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0)) +
                2 ^ k * ((∑ j : Fin (B - k), if a ⟨k + j.1, by omega⟩ then 2 ^ j.1 else 0) +
                (∑ j : Fin (B - k), if b ⟨k + j.1, by omega⟩ then 2 ^ j.1 else 0)) := by ring
            have hltC' : (∑ j : Fin k, if c ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) < 2 ^ k := hltC
            rw [h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt hltC'] at h1
            exact h1
          by_cases hge : 2 ^ k ≤ (∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
              (∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0)
          · have hcT : canonCarry ⟨k, by omega⟩ = true := decide_eq_true hge
            rw [hcT, if_pos rfl]
            have hltA' : (∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) < 2 ^ k := hltA
            have hltB' : (∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) < 2 ^ k := hltB
            have hlt2 : (∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
                (∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) - 2 ^ k < 2 ^ k := by omega
            have hsub : ((∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
                (∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0)) % 2 ^ k =
                (∑ j : Fin k, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) +
                (∑ j : Fin k, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) - 2 ^ k := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
            omega
          · have hcF : canonCarry ⟨k, by omega⟩ = false := decide_eq_false hge
            rw [hcF, if_neg Bool.false_ne_true, add_zero]
            rw [Nat.mod_eq_of_lt (not_le.mp hge)] at hcongr
            exact hcongr
        have hm0 := hmod i.1 (le_of_lt i.2)
        have hm1 := hmod (i.1 + 1) i.2
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hm1
        simp only [Fin.coe_castSucc, Fin.val_last] at hm1
        have hpow_pos : 0 < 2 ^ i.1 := Nat.two_pow_pos i.1
        have heq_mul : ((if a i then 1 else 0) + (if b i then 1 else 0) +
            (if canonCarry ⟨i.1, by omega⟩ then 1 else 0)) * 2 ^ i.1 =
            ((if c i then 1 else 0) + 2 * (if canonCarry ⟨i.1 + 1, by omega⟩ then 1 else 0)) * 2 ^ i.1 := by
          have h1 : (if a i then 1 else 0) * 2 ^ i.1 = if a i then 2 ^ i.1 else 0 := by split_ifs <;> simp
          have h2 : (if b i then 1 else 0) * 2 ^ i.1 = if b i then 2 ^ i.1 else 0 := by split_ifs <;> simp
          have h3 : (if canonCarry ⟨i.1, by omega⟩ then 1 else 0) * 2 ^ i.1 =
              if canonCarry ⟨i.1, by omega⟩ then 2 ^ i.1 else 0 := by split_ifs <;> simp
          have h4 : (if c i then 1 else 0) * 2 ^ i.1 = if c i then 2 ^ i.1 else 0 := by split_ifs <;> simp
          have h5 : 2 * (if canonCarry ⟨i.1 + 1, by omega⟩ then 1 else 0) * 2 ^ i.1 =
              if canonCarry ⟨i.1 + 1, by omega⟩ then 2 ^ (i.1 + 1) else 0 := by
            rw [pow_succ]; split_ifs <;> ring
          linarith
        exact Nat.eq_of_mul_eq_mul_right hpow_pos heq_mul
    have hrew : ∀ carry : Fin (B + 1) → Bool,
        (if carry ⟨0, by omega⟩ = false ∧ carry ⟨B, by omega⟩ = false ∧
          (∀ i : Fin B, (if a i then 1 else 0) + (if b i then 1 else 0) +
            (if carry ⟨i.1, by omega⟩ then 1 else 0) =
            (if c i then 1 else 0) + 2 * (if carry ⟨i.1 + 1, by omega⟩ then 1 else 0))
        then (1 : K) else 0) =
        if bitsToNat a + bitsToNat b = bitsToNat c ∧ carry = canonCarry then 1 else 0 := by
      intro carry; congr 1; exact propext (hiff carry)
    simp_rw [hrew]
    by_cases hsum : bitsToNat a + bitsToNat b = bitsToNat c
    · simp only [hsum, true_and]
      refine (Finset.sum_eq_single canonCarry (fun _ _ hx => if_neg hx) (fun hc => by simp at hc)).trans ?_
      rw [if_pos rfl]; exact (if_pos hsum).symm
    · simp only [hsum, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact (if_neg hsum).symm
  refine (netVol_le_of_exists N hTrivN hEvalN).trans (hNs.trans ?_)
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  have hb0 : (M.modNet (Sum.inl 0)).numVerts + (M.modNet (Sum.inl 0)).numIntEdges = 1 := M.modNet_baseSize _
  have hb1 : (M.modNet (Sum.inl 1)).numVerts + (M.modNet (Sum.inl 1)).numIntEdges = 1 := M.modNet_baseSize _
  have hbi : ∀ i : Fin B, (M.modNet (Sum.inr i)).numVerts + (M.modNet (Sum.inr i)).numIntEdges ≤ Nfa.size := by
    intro i; rw [M.modNet_baseSize]; exact Nat.le_add_right _ _
  have hfa : Nfa.size ≤ 3300 := by
    have : 2 ^ 5 = 32 := by norm_num
    omega
  have hsumB : (∑ i : Fin B, ((M.modNet (Sum.inr i)).numVerts + (M.modNet (Sum.inr i)).numIntEdges +
      3 * M.arity (Sum.inr i))) ≤ B * 3315 := by
    calc _ ≤ ∑ _i : Fin B, (3300 + 15) := Finset.sum_le_sum fun i _ => by
          have := hbi i; have ha : M.arity (Sum.inr i) = 5 := rfl; omega
      _ = B * 3315 := by simp [Finset.sum_const, smul_eq_mul]
  have hcIV : Fintype.card IntVar = B + 1 := Fintype.card_fin (B + 1)
  have ha0 : M.arity (Sum.inl 0) = 1 := rfl
  have ha1 : M.arity (Sum.inl 1) = 1 := rfl
  omega

/-- (4b) `B`-bit `≤` comparison indicator `out = decide (bitsToNat a ≤ bitsToNat b)`. -/
private lemma leFun_vol_le (K : Type) [Field K] (B : ℕ) :
    let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
      let a : Fin B → Bool := fun i => x ⟨i.1, by omega⟩
      let b : Fin B → Bool := fun i => x ⟨B + i.1, by omega⟩
      let out : Bool := x ⟨2 * B, by omega⟩
      if out = decide (bitsToNat a ≤ bitsToNat b) then 1 else 0
    netVol K leFun ≤ 2000 * (B + 1) := by
  intro leFun
  let stepTbl : (Fin 4 → Bool) → K := fun y =>
    if y 3 = (if y 0 = y 1 then y 2 else y 1) then 1 else 0
  obtain ⟨Nst, hTst, hEst, hSst⟩ := tableTreeNet_exists 4 stepTbl
  let pinTrue : TensorNet K 1 := singleVertNet 1 (fun y => if y 0 = true then 1 else 0)
  let eqGate : TensorNet K 2 := singleVertNet 2 (fun y => if y 0 = y 1 then 1 else 0)
  let IntVar := Fin (B + 1)
  let Mod := Fin 2 ⊕ Fin B
  let ar : Mod → ℕ
    | Sum.inl ⟨0, _⟩ => 1
    | Sum.inl ⟨1, _⟩ => 2
    | Sum.inr _ => 4
  let nets : ∀ m : Mod, TensorNet K (ar m)
    | Sum.inl ⟨0, _⟩ => pinTrue
    | Sum.inl ⟨1, _⟩ => eqGate
    | Sum.inr _ => Nst
  let wires : ∀ m : Mod, Fin (ar m) → IntVar ⊕ Fin (2 * B + 1)
    | Sum.inl ⟨0, _⟩, _ => Sum.inl ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩, ⟨0, _⟩ => Sum.inl ⟨B, by omega⟩
    | Sum.inl ⟨1, _⟩, ⟨1, _⟩ => Sum.inr ⟨2 * B, by omega⟩
    | Sum.inr i, ⟨0, _⟩ => Sum.inr ⟨i.1, by omega⟩
    | Sum.inr i, ⟨1, _⟩ => Sum.inr ⟨B + i.1, by omega⟩
    | Sum.inr i, ⟨2, _⟩ => Sum.inl ⟨i.1, by omega⟩
    | Sum.inr i, ⟨3, _⟩ => Sum.inl ⟨i.1 + 1, by omega⟩
  let M : AbstractSeatModNet K (2 * B + 1) 0 Fin.elim0 (fun r => Fin.elim0 r) IntVar Mod :=
    { modKind := fun _ => none
      trivArity := ar
      trivNet := nets
      hTriv := fun m => by
        rcases m with j | i
        · fin_cases j <;> exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
        · exact hTst
      wire := wires }
  obtain ⟨N, hNv, hNe, hNs⟩ := M.compile_exists
  have hTrivN : N.isTrivalent := fun v => (hNv v).elim id (fun ⟨r, _⟩ => Fin.elim0 r)
  have hEvalN : N.eval = leFun := by
    funext x
    rw [hNe]
    let a : Fin B → Bool := fun i => x ⟨i.1, by omega⟩
    let b : Fin B → Bool := fun i => x ⟨B + i.1, by omega⟩
    let out : Bool := x ⟨2 * B, by omega⟩
    let canonLe : Fin (B + 1) → Bool := fun k =>
      decide ((∑ i : Fin k.1, if a ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) ≤
        (∑ i : Fin k.1, if b ⟨i.1, by omega⟩ then 2 ^ i.1 else 0))
    have hstep_canon : ∀ i : Fin B,
        canonLe ⟨i.1 + 1, by omega⟩ = if a i = b i then canonLe ⟨i.1, by omega⟩ else b i := by
      intro i
      dsimp only [canonLe]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      have hltA : (∑ j : Fin i.1, if a ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) < 2 ^ i.1 :=
        bitsToNat_lt (fun j : Fin i.1 => a ⟨j.1, by omega⟩)
      have hltB : (∑ j : Fin i.1, if b ⟨j.1, by omega⟩ then 2 ^ j.1 else 0) < 2 ^ i.1 :=
        bitsToNat_lt (fun j : Fin i.1 => b ⟨j.1, by omega⟩)
      cases ha : a i <;> cases hb : b i <;> simp <;> omega
    have hprod_eval : ∀ st : Fin (B + 1) → Bool,
        (∏ m : Mod, (M.modNet m).eval (fun p => Sum.elim st x (M.wire m p))) =
        if st ⟨0, by omega⟩ = true ∧ st ⟨B, by omega⟩ = out ∧
          (∀ i : Fin B, st ⟨i.1 + 1, by omega⟩ = if a i = b i then st ⟨i.1, by omega⟩ else b i)
        then 1 else 0 := by
      intro st
      rw [Fintype.prod_sum_type, Fin.prod_univ_two]
      have h0 : (M.modNet (Sum.inl 0)).eval (fun p => Sum.elim st x (M.wire (Sum.inl 0) p)) =
          if st ⟨0, by omega⟩ = true then 1 else 0 := by
        rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, pinTrue, wires]; rw [singleVertNet_eval]
        simp only [Fin.cast_refl, id_eq]; rfl
      have h1 : (M.modNet (Sum.inl 1)).eval (fun p => Sum.elim st x (M.wire (Sum.inl 1) p)) =
          if st ⟨B, by omega⟩ = out then 1 else 0 := by
        rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, eqGate, wires]; rw [singleVertNet_eval]
        simp only [Fin.cast_refl, id_eq]; rfl
      have h2 : ∀ i : Fin B, (M.modNet (Sum.inr i)).eval (fun p => Sum.elim st x (M.wire (Sum.inr i) p)) =
          if st ⟨i.1 + 1, by omega⟩ = (if a i = b i then st ⟨i.1, by omega⟩ else b i) then 1 else 0 := by
        intro i; rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, wires]; rw [hEst]; rfl
      rw [h0, h1]; simp_rw [h2]
      by_cases hc : st ⟨0, by omega⟩ = true ∧ st ⟨B, by omega⟩ = out ∧
          ∀ i : Fin B, st ⟨i.1 + 1, by omega⟩ = if a i = b i then st ⟨i.1, by omega⟩ else b i
      · rw [if_pos hc, if_pos hc.1, if_pos hc.2.1, one_mul, one_mul]
        exact Finset.prod_eq_one fun i _ => if_pos (hc.2.2 i)
      · rw [if_neg hc]
        by_cases h0' : st ⟨0, by omega⟩ = true
        · by_cases h1' : st ⟨B, by omega⟩ = out
          · have hex : ∃ i : Fin B, st ⟨i.1 + 1, by omega⟩ ≠ if a i = b i then st ⟨i.1, by omega⟩ else b i := by
              by_contra hall; push Not at hall; exact hc ⟨h0', h1', hall⟩
            rcases hex with ⟨i, hi⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
          · rw [if_neg h1']; ring
        · rw [if_neg h0']; ring
    simp_rw [hprod_eval]
    have hiff : ∀ st : Fin (B + 1) → Bool,
        (st ⟨0, by omega⟩ = true ∧ st ⟨B, by omega⟩ = out ∧
          ∀ i : Fin B, st ⟨i.1 + 1, by omega⟩ = if a i = b i then st ⟨i.1, by omega⟩ else b i) ↔
        (out = decide (bitsToNat a ≤ bitsToNat b) ∧ st = canonLe) := by
      intro st; constructor
      · rintro ⟨h0, hB, hstep⟩
        have heq_st : ∀ k : ℕ, (hk : k ≤ B) → st ⟨k, by omega⟩ = canonLe ⟨k, by omega⟩ := by
          intro k; induction k with
          | zero => intro _; rw [h0]; dsimp only [canonLe]; simp [Fin.sum_univ_zero]
          | succ k ih =>
            intro hk
            rw [hstep ⟨k, hk⟩, ih (by omega), ← hstep_canon ⟨k, hk⟩]
        have hst : st = canonLe := funext fun k => heq_st k.1 (Nat.lt_succ_iff.mp k.2)
        refine ⟨?_, hst⟩
        rw [← hB, hst]; rfl
      · rintro ⟨hout, rfl⟩
        exact ⟨by dsimp only [canonLe]; simp [Fin.sum_univ_zero], hout.symm, hstep_canon⟩
    have hrew : ∀ st : Fin (B + 1) → Bool,
        (if st ⟨0, by omega⟩ = true ∧ st ⟨B, by omega⟩ = out ∧
          ∀ i : Fin B, st ⟨i.1 + 1, by omega⟩ = if a i = b i then st ⟨i.1, by omega⟩ else b i
        then (1 : K) else 0) =
        if out = decide (bitsToNat a ≤ bitsToNat b) ∧ st = canonLe then 1 else 0 := by
      intro st; congr 1; exact propext (hiff st)
    simp_rw [hrew]
    by_cases hout : out = decide (bitsToNat a ≤ bitsToNat b)
    · simp only [hout, true_and]
      refine (Finset.sum_eq_single canonLe (fun _ _ hx => if_neg hx) (fun hc => by simp at hc)).trans ?_
      rw [if_pos rfl]; exact (if_pos hout).symm
    · simp only [hout, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact (if_neg hout).symm
  refine (netVol_le_of_exists N hTrivN hEvalN).trans (hNs.trans ?_)
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  have hb0 : (M.modNet (Sum.inl 0)).numVerts + (M.modNet (Sum.inl 0)).numIntEdges = 1 := M.modNet_baseSize _
  have hb1 : (M.modNet (Sum.inl 1)).numVerts + (M.modNet (Sum.inl 1)).numIntEdges = 1 := M.modNet_baseSize _
  have hbi : ∀ i : Fin B, (M.modNet (Sum.inr i)).numVerts + (M.modNet (Sum.inr i)).numIntEdges ≤ Nst.size := by
    intro i; rw [M.modNet_baseSize]; exact Nat.le_add_right _ _
  have hst_sz : Nst.size ≤ 1700 := by
    have : 2 ^ 4 = 16 := by norm_num
    omega
  have hsumB : (∑ i : Fin B, ((M.modNet (Sum.inr i)).numVerts + (M.modNet (Sum.inr i)).numIntEdges +
      3 * M.arity (Sum.inr i))) ≤ B * 1712 := by
    calc _ ≤ ∑ _i : Fin B, (1700 + 12) := Finset.sum_le_sum fun i _ => by
          have := hbi i; have ha : M.arity (Sum.inr i) = 4 := rfl; omega
      _ = B * 1712 := by simp [Finset.sum_const, smul_eq_mul]
  have hcIV : Fintype.card IntVar = B + 1 := Fintype.card_fin (B + 1)
  have ha0 : M.arity (Sum.inl 0) = 1 := rfl
  have ha1 : M.arity (Sum.inl 1) = 2 := rfl
  omega

/-- (4c) `P`-input `B`-bit sum indicator `∑ i, bitsToNat (a i) = bitsToNat tot`. -/
private lemma sumTreeFun_vol_le (K : Type) [Field K] (P B : ℕ) :
    let sumTreeFun : (Fin ((P + 1) * B) → Bool) → K := fun x =>
      let a (i : Fin P) : Fin B → Bool :=
        fun b => x ⟨i.1 * B + b.1, by
          have h1 : (i.1 + 1) * B ≤ (P + 1) * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, one_mul] at h1; omega⟩
      let tot : Fin B → Bool := fun b => x ⟨P * B + b.1, by rw [Nat.add_mul, one_mul]; omega⟩
      if (∑ i : Fin P, bitsToNat (a i)) = bitsToNat tot then 1 else 0
    netVol K sumTreeFun ≤ 4100 * (P + 1) * (B + 1) := by
  intro sumTreeFun
  let addFun : (Fin (3 * B) → Bool) → K := fun y =>
    if bitsToNat (fun b : Fin B => y ⟨b.1, by omega⟩) +
       bitsToNat (fun b : Fin B => y ⟨B + b.1, by omega⟩) =
       bitsToNat (fun b : Fin B => y ⟨2 * B + b.1, by omega⟩) then 1 else 0
  obtain ⟨Nadd, hTadd, hEadd, hSadd⟩ := netVol_exists_optimal addFun
  have hSadd_le : Nadd.size ≤ 4000 * (B + 1) := by rw [hSadd]; exact addFun_vol_le K B
  let pinZero : TensorNet K 1 := singleVertNet 1 (fun y => if y 0 = false then 1 else 0)
  let eqGate : TensorNet K 2 := singleVertNet 2 (fun y => if y 0 = y 1 then 1 else 0)
  let IntVar := Fin (P + 1) × Fin B
  let Mod := Fin B ⊕ Fin B ⊕ Fin P
  let ar : Mod → ℕ
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr _) => 3 * B
  let nets : ∀ m : Mod, TensorNet K (ar m)
    | Sum.inl _ => pinZero
    | Sum.inr (Sum.inl _) => eqGate
    | Sum.inr (Sum.inr _) => Nadd
  let wires : ∀ m : Mod, Fin (ar m) → IntVar ⊕ Fin ((P + 1) * B)
    | Sum.inl b, _ => Sum.inl (⟨0, by omega⟩, b)
    | Sum.inr (Sum.inl b), ⟨0, _⟩ => Sum.inl (⟨P, by omega⟩, b)
    | Sum.inr (Sum.inl b), ⟨1, _⟩ => Sum.inr ⟨P * B + b.1, by rw [Nat.add_mul, one_mul]; omega⟩
    | Sum.inr (Sum.inr i), p =>
      if h1 : p.1 < B then Sum.inl (⟨i.1, by omega⟩, ⟨p.1, h1⟩)
      else if h2 : p.1 < 2 * B then
        Sum.inr ⟨i.1 * B + (p.1 - B), by
          have hle : (i.1 + 1) * B ≤ (P + 1) * B := Nat.mul_le_mul_right B (by omega)
          rw [Nat.add_mul, one_mul] at hle; omega⟩
      else Sum.inl (⟨i.1 + 1, by omega⟩, ⟨p.1 - 2 * B, by have := p.2; dsimp [ar] at this; omega⟩)
  let M : AbstractSeatModNet K ((P + 1) * B) 0 Fin.elim0 (fun r => Fin.elim0 r) IntVar Mod :=
    { modKind := fun _ => none
      trivArity := ar
      trivNet := nets
      hTriv := fun m => by
        rcases m with b | b | i
        · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
        · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
        · exact hTadd
      wire := wires }
  obtain ⟨N, hNv, hNe, hNs⟩ := M.compile_exists
  have hTrivN : N.isTrivalent := fun v => (hNv v).elim id (fun ⟨r, _⟩ => Fin.elim0 r)
  have hEvalN : N.eval = sumTreeFun := by
    funext x
    rw [hNe]
    let a (i : Fin P) : Fin B → Bool :=
      fun b => x ⟨i.1 * B + b.1, by
        have h1 : (i.1 + 1) * B ≤ (P + 1) * B := Nat.mul_le_mul_right B (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    let tot : Fin B → Bool := fun b => x ⟨P * B + b.1, by rw [Nat.add_mul, one_mul]; omega⟩
    let canonAcc : IntVar → Bool := fun ⟨k, b⟩ =>
      Nat.testBit (∑ j : Fin k.1, bitsToNat (a ⟨j.1, by omega⟩)) b.1
    have hprod_eval : ∀ acc : IntVar → Bool,
        (∏ m : Mod, (M.modNet m).eval (fun p => Sum.elim acc x (M.wire m p))) =
        if (∀ b : Fin B, acc (⟨0, by omega⟩, b) = false) ∧
           (∀ b : Fin B, acc (⟨P, by omega⟩, b) = tot b) ∧
           (∀ i : Fin P,
             bitsToNat (fun b => acc (⟨i.1, by omega⟩, b)) + bitsToNat (a i) =
             bitsToNat (fun b => acc (⟨i.1 + 1, by omega⟩, b))) then 1 else 0 := by
      intro acc
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      have h0 : (∏ b : Fin B, (M.modNet (Sum.inl b)).eval (fun p => Sum.elim acc x (M.wire (Sum.inl b) p))) =
          if ∀ b : Fin B, acc (⟨0, by omega⟩, b) = false then 1 else 0 := by
        have h1 : ∀ b : Fin B, (M.modNet (Sum.inl b)).eval (fun p => Sum.elim acc x (M.wire (Sum.inl b) p)) =
            if acc (⟨0, by omega⟩, b) = false then 1 else 0 := by
          intro b; rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, pinZero, wires]; rw [singleVertNet_eval]
          simp only [Fin.cast_refl, id_eq]; rfl
        simp_rw [h1]
        by_cases h : ∀ b : Fin B, acc (⟨0, by omega⟩, b) = false
        · rw [if_pos h]; exact Finset.prod_eq_one fun b _ => if_pos (h b)
        · rw [if_neg h]; push Not at h; rcases h with ⟨b, hb⟩
          exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
      have h1 : (∏ b : Fin B, (M.modNet (Sum.inr (Sum.inl b))).eval
            (fun p => Sum.elim acc x (M.wire (Sum.inr (Sum.inl b)) p))) =
          if ∀ b : Fin B, acc (⟨P, by omega⟩, b) = tot b then 1 else 0 := by
        have hb : ∀ b : Fin B, (M.modNet (Sum.inr (Sum.inl b))).eval
            (fun p => Sum.elim acc x (M.wire (Sum.inr (Sum.inl b)) p)) =
            if acc (⟨P, by omega⟩, b) = tot b then 1 else 0 := by
          intro b; rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, eqGate, wires]; rw [singleVertNet_eval]
          simp only [Fin.cast_refl, id_eq]; rfl
        simp_rw [hb]
        by_cases h : ∀ b : Fin B, acc (⟨P, by omega⟩, b) = tot b
        · rw [if_pos h]; exact Finset.prod_eq_one fun b _ => if_pos (h b)
        · rw [if_neg h]; push Not at h; rcases h with ⟨b, hb⟩
          exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
      have h2 : (∏ i : Fin P, (M.modNet (Sum.inr (Sum.inr i))).eval
            (fun p => Sum.elim acc x (M.wire (Sum.inr (Sum.inr i)) p))) =
          if ∀ i : Fin P, bitsToNat (fun b => acc (⟨i.1, by omega⟩, b)) + bitsToNat (a i) =
              bitsToNat (fun b => acc (⟨i.1 + 1, by omega⟩, b)) then 1 else 0 := by
        have hi : ∀ i : Fin P, (M.modNet (Sum.inr (Sum.inr i))).eval
            (fun p => Sum.elim acc x (M.wire (Sum.inr (Sum.inr i)) p)) =
            if bitsToNat (fun b => acc (⟨i.1, by omega⟩, b)) + bitsToNat (a i) =
              bitsToNat (fun b => acc (⟨i.1 + 1, by omega⟩, b)) then 1 else 0 := by
          intro i; rw [M.modNet_eval_none' _ rfl acc x (wires (Sum.inr (Sum.inr i))) (fun _ => rfl)]
          dsimp [M, nets, wires]; rw [hEadd]
          dsimp only [addFun]
          have hA1 : (fun b : Fin B =>
              Sum.elim acc x (if h1 : b.1 < B then Sum.inl (⟨i.1, by omega⟩, ⟨b.1, h1⟩)
                else if h2 : b.1 < 2 * B then
                  Sum.inr ⟨i.1 * B + (b.1 - B), by
                    have hle : (i.1 + 1) * B ≤ (P + 1) * B := Nat.mul_le_mul_right B (by omega)
                    rw [Nat.add_mul, one_mul] at hle; omega⟩
                else Sum.inl (⟨i.1 + 1, by omega⟩, ⟨b.1 - 2 * B, by omega⟩))) =
              (fun b : Fin B => acc (⟨i.1, by omega⟩, b)) := by
            funext b; simp [b.2]
          have hA2 : (fun b : Fin B =>
              Sum.elim acc x (if h1 : B + b.1 < B then Sum.inl (⟨i.1, by omega⟩, ⟨B + b.1, h1⟩)
                else if h2 : B + b.1 < 2 * B then
                  Sum.inr ⟨i.1 * B + (B + b.1 - B), by
                    have hle : (i.1 + 1) * B ≤ (P + 1) * B := Nat.mul_le_mul_right B (by omega)
                    rw [Nat.add_mul, one_mul] at hle; omega⟩
                else Sum.inl (⟨i.1 + 1, by omega⟩, ⟨B + b.1 - 2 * B, by omega⟩))) = a i := by
            funext b
            have hnot : ¬ (B + b.1 < B) := by omega
            have hlt : B + b.1 < 2 * B := by omega
            simp [hnot, hlt, a]
          have hA3 : (fun b : Fin B =>
              Sum.elim acc x (if h1 : 2 * B + b.1 < B then Sum.inl (⟨i.1, by omega⟩, ⟨2 * B + b.1, h1⟩)
                else if h2 : 2 * B + b.1 < 2 * B then
                  Sum.inr ⟨i.1 * B + (2 * B + b.1 - B), by
                    have hle : (i.1 + 1) * B ≤ (P + 1) * B := Nat.mul_le_mul_right B (by omega)
                    rw [Nat.add_mul, one_mul] at hle; omega⟩
                else Sum.inl (⟨i.1 + 1, by omega⟩, ⟨2 * B + b.1 - 2 * B, by omega⟩))) =
              (fun b : Fin B => acc (⟨i.1 + 1, by omega⟩, b)) := by
            funext b
            have hnot1 : ¬ (2 * B + b.1 < B) := by omega
            have hnot2 : ¬ (2 * B + b.1 < 2 * B) := by omega
            simp only [hnot1, hnot2, ↓reduceDIte, Sum.elim_inl, Nat.add_sub_cancel_left]
          simp only [hA1, hA2, hA3]
        simp_rw [hi]
        by_cases h : ∀ i : Fin P, bitsToNat (fun b => acc (⟨i.1, by omega⟩, b)) + bitsToNat (a i) =
            bitsToNat (fun b => acc (⟨i.1 + 1, by omega⟩, b))
        · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (h i)
        · rw [if_neg h]; push Not at h; rcases h with ⟨i, hi⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      rw [h0, h1, h2]
      split_ifs <;> simp_all
    simp_rw [hprod_eval]
    have hiff : ∀ acc : IntVar → Bool,
        ((∀ b : Fin B, acc (⟨0, by omega⟩, b) = false) ∧
         (∀ b : Fin B, acc (⟨P, by omega⟩, b) = tot b) ∧
         (∀ i : Fin P, bitsToNat (fun b => acc (⟨i.1, by omega⟩, b)) + bitsToNat (a i) =
           bitsToNat (fun b => acc (⟨i.1 + 1, by omega⟩, b)))) ↔
        ((∑ i : Fin P, bitsToNat (a i)) = bitsToNat tot ∧ acc = canonAcc) := by
      intro acc; constructor
      · rintro ⟨h0, hP, hstep⟩
        have hind : ∀ k : ℕ, (hk : k ≤ P) →
            bitsToNat (fun b => acc (⟨k, by omega⟩, b)) = ∑ j : Fin k, bitsToNat (a ⟨j.1, by omega⟩) := by
          intro k; induction k with
          | zero => intro _; rw [Fin.sum_univ_zero]; simp only [bitsToNat, h0, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
          | succ k ih =>
            intro hk
            rw [← hstep ⟨k, hk⟩, ih (by omega), Fin.sum_univ_castSucc]; rfl
        have htot : (∑ i : Fin P, bitsToNat (a i)) = bitsToNat tot := by
          have h1 := hind P le_rfl
          have h2 : (fun b => acc (⟨P, by omega⟩, b)) = tot := funext hP
          rw [h2] at h1; exact h1.symm
        refine ⟨htot, funext fun ⟨k, b⟩ => ?_⟩
        have hbits : (fun b' => acc (k, b')) = (fun b' => canonAcc (k, b')) := by
          apply bitsToNat_injective
          rw [hind k.1 (Nat.lt_succ_iff.mp k.2)]
          have hlt : (∑ j : Fin k.1, bitsToNat (a ⟨j.1, by omega⟩)) < 2 ^ B := by
            have hle : (∑ j : Fin k.1, bitsToNat (a ⟨j.1, by omega⟩)) ≤ ∑ i : Fin P, bitsToNat (a i) := by
              let emb : Fin k.1 ↪ Fin P := ⟨fun j => ⟨j.1, by omega⟩, fun u v h => Fin.ext (by simpa using congrArg Fin.val h)⟩
              have h1 : (∑ j : Fin k.1, bitsToNat (a ⟨j.1, by omega⟩)) =
                  ∑ i ∈ Finset.univ.map emb, bitsToNat (a i) := by
                rw [Finset.sum_map]; rfl
              rw [h1]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            exact lt_of_le_of_lt (hle.trans_eq htot) (bitsToNat_lt tot)
          exact (bitsToNat_testBit_of_lt hlt).symm
        exact congrFun hbits b
      · rintro ⟨htot, rfl⟩
        have hle_lt : ∀ k : ℕ, (hk : k ≤ P) →
            (∑ j : Fin k, bitsToNat (a ⟨j.1, by omega⟩)) < 2 ^ B := by
          intro k hk
          have hle : (∑ j : Fin k, bitsToNat (a ⟨j.1, by omega⟩)) ≤ ∑ i : Fin P, bitsToNat (a i) := by
            let emb : Fin k ↪ Fin P := ⟨fun j => ⟨j.1, by omega⟩, fun u v h => Fin.ext (by simpa using congrArg Fin.val h)⟩
            have h1 : (∑ j : Fin k, bitsToNat (a ⟨j.1, by omega⟩)) =
                ∑ i ∈ Finset.univ.map emb, bitsToNat (a i) := by
              rw [Finset.sum_map]; rfl
            rw [h1]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          exact lt_of_le_of_lt (hle.trans_eq htot) (bitsToNat_lt tot)
        refine ⟨fun b => by dsimp only [canonAcc]; simp [Fin.sum_univ_zero], fun b => ?_, fun i => ?_⟩
        · have hfn : (fun b' => canonAcc (⟨P, by omega⟩, b')) = tot := by
            apply bitsToNat_injective
            dsimp only [canonAcc]
            rw [bitsToNat_testBit_of_lt (hle_lt P le_rfl)]
            exact htot
          exact congrFun hfn b
        · dsimp only [canonAcc]
          rw [bitsToNat_testBit_of_lt (hle_lt i.1 (le_of_lt i.2)),
              bitsToNat_testBit_of_lt (hle_lt (i.1 + 1) i.2),
              Fin.sum_univ_castSucc]
          rfl
    have hrew : ∀ acc : IntVar → Bool,
        (if (∀ b : Fin B, acc (⟨0, by omega⟩, b) = false) ∧
           (∀ b : Fin B, acc (⟨P, by omega⟩, b) = tot b) ∧
           (∀ i : Fin P, bitsToNat (fun b => acc (⟨i.1, by omega⟩, b)) + bitsToNat (a i) =
             bitsToNat (fun b => acc (⟨i.1 + 1, by omega⟩, b))) then (1 : K) else 0) =
        if (∑ i : Fin P, bitsToNat (a i)) = bitsToNat tot ∧ acc = canonAcc then 1 else 0 := by
      intro acc; congr 1; exact propext (hiff acc)
    simp_rw [hrew]
    by_cases hsum : (∑ i : Fin P, bitsToNat (a i)) = bitsToNat tot
    · simp only [hsum, true_and]
      refine (Finset.sum_eq_single canonAcc (fun _ _ hx => if_neg hx) (fun hc => by simp at hc)).trans ?_
      rw [if_pos rfl]; exact (if_pos hsum).symm
    · simp only [hsum, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact (if_neg hsum).symm
  refine (netVol_le_of_exists N hTrivN hEvalN).trans (hNs.trans ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs1 : (∑ b : Fin B, ((M.modNet (Sum.inl b)).numVerts + (M.modNet (Sum.inl b)).numIntEdges +
      3 * M.arity (Sum.inl b))) = 4 * B := by
    have h1 : ∀ b : Fin B, (M.modNet (Sum.inl b)).numVerts + (M.modNet (Sum.inl b)).numIntEdges +
        3 * M.arity (Sum.inl b) = 4 := fun b => by rw [M.modNet_baseSize]; rfl
    simp_rw [h1]; simp [Finset.sum_const, smul_eq_mul]; ring
  have hs2 : (∑ b : Fin B, ((M.modNet (Sum.inr (Sum.inl b))).numVerts +
      (M.modNet (Sum.inr (Sum.inl b))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inl b)))) = 7 * B := by
    have h1 : ∀ b : Fin B, (M.modNet (Sum.inr (Sum.inl b))).numVerts +
        (M.modNet (Sum.inr (Sum.inl b))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inl b)) = 7 :=
      fun b => by rw [M.modNet_baseSize]; rfl
    simp_rw [h1]; simp [Finset.sum_const, smul_eq_mul]; ring
  have hs3 : (∑ i : Fin P, ((M.modNet (Sum.inr (Sum.inr i))).numVerts +
      (M.modNet (Sum.inr (Sum.inr i))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inr i)))) ≤
      P * (4000 * (B + 1) + 9 * B) := by
    calc _ ≤ ∑ _i : Fin P, (4000 * (B + 1) + 9 * B) := Finset.sum_le_sum fun i _ => by
          have hb : (M.modNet (Sum.inr (Sum.inr i))).numVerts +
              (M.modNet (Sum.inr (Sum.inr i))).numIntEdges ≤ Nadd.size := by
            rw [M.modNet_baseSize]; exact Nat.le_add_right _ _
          have ha : M.arity (Sum.inr (Sum.inr i)) = 3 * B := rfl
          omega
      _ = P * (4000 * (B + 1) + 9 * B) := by simp [Finset.sum_const, smul_eq_mul]
  have hcIV : Fintype.card IntVar = (P + 1) * B := by simp [IntVar]
  rw [hs1, hs2, hcIV]
  have h4100 : 4 * B + 7 * B + P * (4000 * (B + 1) + 9 * B) + (P + 1) * B + (P + 1) * B ≤
      4100 * (P + 1) * (B + 1) := by
    nlinarith
  omega

/-- (4d) `C_cand`-candidate `L_c`-bit lexicographically-first-good selector. -/
private lemma firstGoodFun_vol_le (K : Type) [Field K] (C_cand L_c : ℕ) :
    let firstGoodFun : (Fin (C_cand + L_c) → Bool) → K := fun x =>
      let good (j : Fin C_cand) : Bool := x ⟨j.1, by omega⟩
      let idx : ℕ := bitsToNat (fun b : Fin L_c => x ⟨C_cand + b.1, by omega⟩)
      if hlt : idx < C_cand then
        if good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false then 1
        else 0
      else 0
    netVol K firstGoodFun ≤ 50 * (C_cand + 1) * (L_c + 1) := by
  intro firstGoodFun
  let pinFalse : TensorNet K 1 := singleVertNet 1 (fun y => if y 0 = false then 1 else 0)
  let pinTrue : TensorNet K 1 := singleVertNet 1 (fun y => if y 0 = true then 1 else 0)
  let orGate : TensorNet K 3 := singleVertNet 3 (fun y => if y 2 = (y 0 || y 1) then 1 else 0)
  let rngGate (j : Fin C_cand) : TensorNet K 2 :=
    singleVertNet 2 (fun y => if y 1 && !y 0 then (if j.1 < 2 ^ L_c then 1 else 0) else 1)
  let bitGate (j : Fin C_cand) (b : Fin L_c) : TensorNet K 3 :=
    singleVertNet 3 (fun y => if y 1 && !y 0 then (if y 2 = Nat.testBit j.1 b.1 then 1 else 0) else 1)
  let IntVar := Fin (C_cand + 1)
  let Mod := Fin 2 ⊕ Fin C_cand ⊕ Fin C_cand ⊕ (Fin C_cand × Fin L_c)
  let ar : Mod → ℕ
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr (Sum.inl _)) => 2
    | Sum.inr (Sum.inr (Sum.inr _)) => 3
  let nets : ∀ m : Mod, TensorNet K (ar m)
    | Sum.inl ⟨0, _⟩ => pinFalse
    | Sum.inl ⟨1, _⟩ => pinTrue
    | Sum.inr (Sum.inl _) => orGate
    | Sum.inr (Sum.inr (Sum.inl j)) => rngGate j
    | Sum.inr (Sum.inr (Sum.inr ⟨j, b⟩)) => bitGate j b
  let wires : ∀ m : Mod, Fin (ar m) → IntVar ⊕ Fin (C_cand + L_c)
    | Sum.inl ⟨0, _⟩, _ => Sum.inl ⟨0, by omega⟩
    | Sum.inl ⟨1, _⟩, _ => Sum.inl ⟨C_cand, by omega⟩
    | Sum.inr (Sum.inl j), ⟨0, _⟩ => Sum.inl ⟨j.1, by omega⟩
    | Sum.inr (Sum.inl j), ⟨1, _⟩ => Sum.inr ⟨j.1, by omega⟩
    | Sum.inr (Sum.inl j), ⟨2, _⟩ => Sum.inl ⟨j.1 + 1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl j)), ⟨0, _⟩ => Sum.inl ⟨j.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl j)), ⟨1, _⟩ => Sum.inr ⟨j.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr ⟨j, _⟩)), ⟨0, _⟩ => Sum.inl ⟨j.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr ⟨j, _⟩)), ⟨1, _⟩ => Sum.inr ⟨j.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr ⟨_, b⟩)), ⟨2, _⟩ => Sum.inr ⟨C_cand + b.1, by omega⟩
  let M : AbstractSeatModNet K (C_cand + L_c) 0 Fin.elim0 (fun r => Fin.elim0 r) IntVar Mod :=
    { modKind := fun _ => none
      trivArity := ar
      trivNet := nets
      hTriv := fun m => by
        rcases m with u | j | j | ⟨j, b⟩
        · fin_cases u <;> exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
        · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
        · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
        · exact singleVertNet_isTrivalent (by dsimp [ar]; omega) _
      wire := wires }
  obtain ⟨N, hNv, hNe, hNs⟩ := M.compile_exists
  have hTrivN : N.isTrivalent := fun v => (hNv v).elim id (fun ⟨r, _⟩ => Fin.elim0 r)
  have hEvalN : N.eval = firstGoodFun := by
    funext x
    rw [hNe]
    let good (j : Fin C_cand) : Bool := x ⟨j.1, by omega⟩
    let idxBits : Fin L_c → Bool := fun b => x ⟨C_cand + b.1, by omega⟩
    let idx : ℕ := bitsToNat idxBits
    let canonSeen : Fin (C_cand + 1) → Bool := fun k =>
      decide (∃ j : Fin C_cand, j.1 < k.1 ∧ good j = true)
    have hprod_eval : ∀ seen : Fin (C_cand + 1) → Bool,
        (∏ m : Mod, (M.modNet m).eval (fun p => Sum.elim seen x (M.wire m p))) =
        if seen ⟨0, by omega⟩ = false ∧ seen ⟨C_cand, by omega⟩ = true ∧
          (∀ j : Fin C_cand, seen ⟨j.1 + 1, by omega⟩ = (seen ⟨j.1, by omega⟩ || good j)) ∧
          (∀ j : Fin C_cand, good j = true → seen ⟨j.1, by omega⟩ = false →
            j.1 < 2 ^ L_c ∧ ∀ b : Fin L_c, idxBits b = Nat.testBit j.1 b.1)
        then 1 else 0 := by
      intro seen
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_two]
      have h0 : (M.modNet (Sum.inl 0)).eval (fun p => Sum.elim seen x (M.wire (Sum.inl 0) p)) =
          if seen ⟨0, by omega⟩ = false then 1 else 0 := by
        rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, pinFalse, wires]; rw [singleVertNet_eval]
        simp only [Fin.cast_refl, id_eq]; rfl
      have h1 : (M.modNet (Sum.inl 1)).eval (fun p => Sum.elim seen x (M.wire (Sum.inl 1) p)) =
          if seen ⟨C_cand, by omega⟩ = true then 1 else 0 := by
        rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, pinTrue, wires]; rw [singleVertNet_eval]
      have h2 : ∀ j : Fin C_cand, (M.modNet (Sum.inr (Sum.inl j))).eval
            (fun p => Sum.elim seen x (M.wire (Sum.inr (Sum.inl j)) p)) =
          if seen ⟨j.1 + 1, by omega⟩ = (seen ⟨j.1, by omega⟩ || good j) then 1 else 0 := by
        intro j; rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, orGate, wires]; rw [singleVertNet_eval]
        simp only [Fin.cast_refl, id_eq]; rfl
      have h3 : ∀ j : Fin C_cand, (M.modNet (Sum.inr (Sum.inr (Sum.inl j)))).eval
            (fun p => Sum.elim seen x (M.wire (Sum.inr (Sum.inr (Sum.inl j))) p)) =
          if good j && !seen ⟨j.1, by omega⟩ then (if j.1 < 2 ^ L_c then 1 else 0) else 1 := by
        intro j; rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, rngGate, wires]; rw [singleVertNet_eval]
        simp only [Fin.cast_refl, id_eq]; rfl
      have h4 : ∀ jb : Fin C_cand × Fin L_c, (M.modNet (Sum.inr (Sum.inr (Sum.inr jb)))).eval
            (fun p => Sum.elim seen x (M.wire (Sum.inr (Sum.inr (Sum.inr jb))) p)) =
          if good jb.1 && !seen ⟨jb.1.1, by omega⟩ then
            (if idxBits jb.2 = Nat.testBit jb.1.1 jb.2.1 then 1 else 0) else 1 := by
        rintro ⟨j, b⟩; rw [M.modNet_eval_none _ rfl]; dsimp [M, nets, bitGate, wires]; rw [singleVertNet_eval]
        simp only [Fin.cast_refl, id_eq]; rfl
      rw [h0, h1]; simp_rw [h2, h3, h4]
      by_cases hc : seen ⟨0, by omega⟩ = false ∧ seen ⟨C_cand, by omega⟩ = true ∧
          (∀ j : Fin C_cand, seen ⟨j.1 + 1, by omega⟩ = (seen ⟨j.1, by omega⟩ || good j)) ∧
          (∀ j : Fin C_cand, good j = true → seen ⟨j.1, by omega⟩ = false →
            j.1 < 2 ^ L_c ∧ ∀ b : Fin L_c, idxBits b = Nat.testBit j.1 b.1)
      · rw [if_pos hc, if_pos hc.1, if_pos hc.2.1, one_mul, one_mul]
        have hp2 : (∏ j : Fin C_cand, if seen ⟨j.1 + 1, by omega⟩ = (seen ⟨j.1, by omega⟩ || good j) then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun j _ => if_pos (hc.2.2.1 j)
        have hp3 : (∏ j : Fin C_cand, if good j && !seen ⟨j.1, by omega⟩ then (if j.1 < 2 ^ L_c then (1 : K) else 0) else 1) = 1 :=
          Finset.prod_eq_one fun j _ => by
            cases hg : good j <;> cases hs : seen ⟨j.1, by omega⟩ <;> simp
            exact (hc.2.2.2 j hg hs).1
        have hp4 : (∏ jb : Fin C_cand × Fin L_c, if good jb.1 && !seen ⟨jb.1.1, by omega⟩ then
            (if idxBits jb.2 = Nat.testBit jb.1.1 jb.2.1 then (1 : K) else 0) else 1) = 1 :=
          Finset.prod_eq_one fun ⟨j, b⟩ _ => by
            cases hg : good j <;> cases hs : seen ⟨j.1, by omega⟩ <;> simp
            exact (hc.2.2.2 j hg hs).2 b
        rw [hp2, hp3, hp4]; ring
      · rw [if_neg hc]
        by_contra hne
        have h1ne : (if seen ⟨0, by omega⟩ = false then (1 : K) else 0) ≠ 0 := fun hz => hne (by rw [hz]; ring)
        have h2ne : (if seen ⟨C_cand, by omega⟩ = true then (1 : K) else 0) ≠ 0 := fun hz => hne (by rw [hz]; ring)
        have hs0 : seen ⟨0, by omega⟩ = false := by by_contra h; exact h1ne (if_neg h)
        have hsC : seen ⟨C_cand, by omega⟩ = true := by by_contra h; exact h2ne (if_neg h)
        have hor : ∀ j : Fin C_cand, seen ⟨j.1 + 1, by omega⟩ = (seen ⟨j.1, by omega⟩ || good j) := by
          intro j; by_contra hj
          apply hne
          have hz : (∏ j : Fin C_cand, if seen ⟨j.1 + 1, by omega⟩ = (seen ⟨j.1, by omega⟩ || good j) then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
          rw [hz]; ring
        have hbits : ∀ j : Fin C_cand, good j = true → seen ⟨j.1, by omega⟩ = false →
            j.1 < 2 ^ L_c ∧ ∀ b : Fin L_c, idxBits b = Nat.testBit j.1 b.1 := by
          intro j hg hs; constructor
          · by_contra hrng; apply hne
            have hz : (∏ j' : Fin C_cand, if good j' && !seen ⟨j'.1, by omega⟩ then
                (if j'.1 < 2 ^ L_c then (1 : K) else 0) else 1) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hg, hs, hrng])
            rw [hz]; ring
          · intro b; by_contra hb; apply hne
            have hz : (∏ jb : Fin C_cand × Fin L_c, if good jb.1 && !seen ⟨jb.1.1, by omega⟩ then
                (if idxBits jb.2 = Nat.testBit jb.1.1 jb.2.1 then (1 : K) else 0) else 1) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (j, b)) (by simp [hg, hs, hb])
            rw [hz]; ring
        exact hc ⟨hs0, hsC, hor, hbits⟩
    simp_rw [hprod_eval]
    have hcanon_step : ∀ j : Fin C_cand,
        canonSeen ⟨j.1 + 1, by omega⟩ = (canonSeen ⟨j.1, by omega⟩ || good j) := by
      intro j; dsimp only [canonSeen]
      cases h1 : decide (∃ j' : Fin C_cand, j'.1 < j.1 ∧ good j' = true) <;> cases h2 : good j
      · simp only [Bool.false_or, decide_eq_false_iff_not]
        rintro ⟨j', hj', hgj'⟩
        have hlt : j'.1 < j.1 ∨ j' = j := by
          have : j'.1 < j.1 ∨ j'.1 = j.1 := by omega
          rcases this with h | h; exact Or.inl h; exact Or.inr (Fin.ext h)
        rcases hlt with h | rfl
        · exact (decide_eq_false_iff_not.mp h1) ⟨j', h, hgj'⟩
        · rw [h2] at hgj'; cases hgj'
      · simp only [Bool.false_or, decide_eq_true_eq]
        exact ⟨j, by omega, h2⟩
      · simp only [Bool.true_or, decide_eq_true_eq]
        obtain ⟨j', hj', hgj'⟩ := decide_eq_true_eq.mp h1
        exact ⟨j', by omega, hgj'⟩
      · simp only [Bool.true_or, decide_eq_true_eq]
        exact ⟨j, by omega, h2⟩
    have hiff : ∀ seen : Fin (C_cand + 1) → Bool,
        (seen ⟨0, by omega⟩ = false ∧ seen ⟨C_cand, by omega⟩ = true ∧
          (∀ j : Fin C_cand, seen ⟨j.1 + 1, by omega⟩ = (seen ⟨j.1, by omega⟩ || good j)) ∧
          (∀ j : Fin C_cand, good j = true → seen ⟨j.1, by omega⟩ = false →
            j.1 < 2 ^ L_c ∧ ∀ b : Fin L_c, idxBits b = Nat.testBit j.1 b.1)) ↔
        ((∃ hlt : idx < C_cand, good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false) ∧
         seen = canonSeen) := by
      intro seen; constructor
      · rintro ⟨hs0, hsC, hor, hbits⟩
        have heq_seen : ∀ k : ℕ, (hk : k ≤ C_cand) → seen ⟨k, by omega⟩ = canonSeen ⟨k, by omega⟩ := by
          intro k; induction k with
          | zero => intro _; rw [hs0]; simp [canonSeen]
          | succ k ih => intro hk; rw [hor ⟨k, hk⟩, ih (by omega), ← hcanon_step ⟨k, hk⟩]
        have hseen : seen = canonSeen := funext fun k => heq_seen k.1 (Nat.lt_succ_iff.mp k.2)
        rw [hseen] at hsC hbits
        obtain ⟨j₁, _, hgj₁⟩ := decide_eq_true_eq.mp hsC
        have hexN : ∃ m : ℕ, ∃ hm : m < C_cand, good ⟨m, hm⟩ = true := ⟨j₁.1, j₁.2, hgj₁⟩
        let m₀ : ℕ := Nat.find hexN
        obtain ⟨hm₀, hgm₀⟩ := Nat.find_spec hexN
        have hmin : ∀ j : Fin C_cand, j.1 < m₀ → good j = false := by
          intro j hj
          have hnot := Nat.find_min hexN hj
          cases hgj : good j
          · rfl
          · exact absurd ⟨j.2, hgj⟩ hnot
        have hcs0 : canonSeen ⟨m₀, by omega⟩ = false := by
          simp only [canonSeen, decide_eq_false_iff_not]; rintro ⟨j, hj, hgj⟩
          have := hmin j hj; rw [this] at hgj; cases hgj
        obtain ⟨hlt2, hbitEq⟩ := hbits ⟨m₀, hm₀⟩ hgm₀ hcs0
        have hidx_eq : idx = m₀ := by
          dsimp only [idx]
          have hfn : idxBits = fun b : Fin L_c => Nat.testBit m₀ b.1 := funext hbitEq
          rw [hfn, bitsToNat_testBit_of_lt hlt2]
        refine ⟨⟨hidx_eq.symm ▸ hm₀, ?_, fun j hj => hmin j (hidx_eq ▸ hj)⟩, hseen⟩
        simpa [hidx_eq] using hgm₀
      · rintro ⟨⟨hlt, hgi, hmin⟩, rfl⟩
        refine ⟨by simp [canonSeen], ?_, hcanon_step, ?_⟩
        · simp only [canonSeen, decide_eq_true_eq]; exact ⟨⟨idx, hlt⟩, hlt, hgi⟩
        · intro j hgj hcs
          have hj_eq : j.1 = idx := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt' | hgt'
            · have := hmin j hlt'; rw [this] at hgj; cases hgj
            · have htr : canonSeen ⟨j.1, by omega⟩ = true := by
                simp only [canonSeen, decide_eq_true_eq]; exact ⟨⟨idx, hlt⟩, hgt', hgi⟩
              rw [htr] at hcs; cases hcs
          refine ⟨hj_eq.symm ▸ bitsToNat_lt idxBits, fun b => ?_⟩
          have hfn : idxBits = fun b' : Fin L_c => Nat.testBit j.1 b'.1 := by
            apply bitsToNat_injective
            rw [bitsToNat_testBit_of_lt (hj_eq.symm ▸ bitsToNat_lt idxBits), hj_eq]
          exact congrFun hfn b
    have hrew : ∀ seen : Fin (C_cand + 1) → Bool,
        (if seen ⟨0, by omega⟩ = false ∧ seen ⟨C_cand, by omega⟩ = true ∧
          (∀ j : Fin C_cand, seen ⟨j.1 + 1, by omega⟩ = (seen ⟨j.1, by omega⟩ || good j)) ∧
          (∀ j : Fin C_cand, good j = true → seen ⟨j.1, by omega⟩ = false →
            j.1 < 2 ^ L_c ∧ ∀ b : Fin L_c, idxBits b = Nat.testBit j.1 b.1)
        then (1 : K) else 0) =
        if (∃ hlt : idx < C_cand, good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false) ∧
           seen = canonSeen then 1 else 0 := by
      intro seen; congr 1; exact propext (hiff seen)
    simp_rw [hrew]
    by_cases hlt : idx < C_cand
    · by_cases hok : good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false
      · have hex : ∃ hlt' : idx < C_cand, good ⟨idx, hlt'⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false :=
          ⟨hlt, hok⟩
        simp only [hex, true_and]
        refine (Finset.sum_eq_single canonSeen (fun _ _ hx => if_neg hx) (fun hc => by simp at hc)).trans ?_
        rw [if_pos rfl]; dsimp only [firstGoodFun]; rw [dif_pos hlt, if_pos hok]
      · have hnex : ¬ (∃ hlt' : idx < C_cand, good ⟨idx, hlt'⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false) := by
          rintro ⟨_, h1, h2⟩; exact hok ⟨h1, h2⟩
        simp only [hnex, false_and, ↓reduceIte, Finset.sum_const_zero]
        dsimp only [firstGoodFun]; rw [dif_pos hlt, if_neg hok]
    · have hnex : ¬ (∃ hlt' : idx < C_cand, good ⟨idx, hlt'⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false) := by
        rintro ⟨h', _, _⟩; exact hlt h'
      simp only [hnex, false_and, ↓reduceIte, Finset.sum_const_zero]
      dsimp only [firstGoodFun]; rw [dif_neg hlt]
  refine (netVol_le_of_exists N hTrivN hEvalN).trans (hNs.trans ?_)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hs0 : (M.modNet (Sum.inl 0)).numVerts + (M.modNet (Sum.inl 0)).numIntEdges + 3 * M.arity (Sum.inl 0) = 4 := by
    rw [M.modNet_baseSize]; rfl
  have hs1 : (M.modNet (Sum.inl 1)).numVerts + (M.modNet (Sum.inl 1)).numIntEdges + 3 * M.arity (Sum.inl 1) = 4 := by
    rw [M.modNet_baseSize]; rfl
  have hs2 : (∑ j : Fin C_cand, ((M.modNet (Sum.inr (Sum.inl j))).numVerts +
      (M.modNet (Sum.inr (Sum.inl j))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inl j)))) = 10 * C_cand := by
    have h1 : ∀ j : Fin C_cand, (M.modNet (Sum.inr (Sum.inl j))).numVerts +
        (M.modNet (Sum.inr (Sum.inl j))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inl j)) = 10 :=
      fun j => by rw [M.modNet_baseSize]; rfl
    simp_rw [h1]; simp [Finset.sum_const, smul_eq_mul]; ring
  have hs3 : (∑ j : Fin C_cand, ((M.modNet (Sum.inr (Sum.inr (Sum.inl j)))).numVerts +
      (M.modNet (Sum.inr (Sum.inr (Sum.inl j)))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inr (Sum.inl j))))) = 7 * C_cand := by
    have h1 : ∀ j : Fin C_cand, (M.modNet (Sum.inr (Sum.inr (Sum.inl j)))).numVerts +
        (M.modNet (Sum.inr (Sum.inr (Sum.inl j)))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inr (Sum.inl j))) = 7 :=
      fun j => by rw [M.modNet_baseSize]; rfl
    simp_rw [h1]; simp [Finset.sum_const, smul_eq_mul]; ring
  have hs4 : (∑ jb : Fin C_cand × Fin L_c, ((M.modNet (Sum.inr (Sum.inr (Sum.inr jb)))).numVerts +
      (M.modNet (Sum.inr (Sum.inr (Sum.inr jb)))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inr (Sum.inr jb))))) =
      10 * (C_cand * L_c) := by
    have h1 : ∀ jb : Fin C_cand × Fin L_c, (M.modNet (Sum.inr (Sum.inr (Sum.inr jb)))).numVerts +
        (M.modNet (Sum.inr (Sum.inr (Sum.inr jb)))).numIntEdges + 3 * M.arity (Sum.inr (Sum.inr (Sum.inr jb))) = 10 :=
      fun jb => by rw [M.modNet_baseSize]; rfl
    simp_rw [h1]; simp [Finset.sum_const, smul_eq_mul]; ring
  have hcIV : Fintype.card IntVar = C_cand + 1 := Fintype.card_fin (C_cand + 1)
  rw [hs0, hs1, hs2, hs3, hs4, hcIV]
  nlinarith

/-! ## Section 4: Part 5 — Wide active-chunk bijection router -/

/-- Combinatorial equivalence: matching active `(true, pay)` multisets equals full permutation
bijection after zero-masking inactive slots and padding with `(false, 0^w)` to `2^h_c`. -/
private lemma active_bij_iff_padded_perm {N_src N_dst P w : ℕ}
    (hsrc : N_src ≤ P) (hdst : N_dst ≤ P)
    (act_out : Fin N_src → Bool) (pay_out : Fin N_src → Fin w → Bool)
    (act_in : Fin N_dst → Bool) (pay_in : Fin N_dst → Fin w → Bool) :
    let eff_out (i : Fin P) (b : Fin (w + 1)) : Bool :=
      if h : i.1 < N_src then
        if hb : b.1 = 0 then act_out ⟨i.1, h⟩
        else act_out ⟨i.1, h⟩ && pay_out ⟨i.1, h⟩ ⟨b.1 - 1, by omega⟩
      else false
    let eff_in (j : Fin P) (b : Fin (w + 1)) : Bool :=
      if h : j.1 < N_dst then
        if hb : b.1 = 0 then act_in ⟨j.1, h⟩
        else act_in ⟨j.1, h⟩ && pay_in ⟨j.1, h⟩ ⟨b.1 - 1, by omega⟩
      else false
    (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
      ∀ i, pay_in (e i).1 = pay_out i.1) ↔
    (∃ π : Fin P ≃ Fin P, ∀ j, eff_in j = eff_out (π j)) := by
  intro eff_out eff_in
  let A_out := { i : Fin P // ∃ h : i.1 < N_src, act_out ⟨i.1, h⟩ = true }
  let A_in := { j : Fin P // ∃ h : j.1 < N_dst, act_in ⟨j.1, h⟩ = true }
  let heO : { i : Fin N_src // act_out i = true } ≃ A_out :=
    { toFun := fun ⟨i, hi⟩ => ⟨⟨i.1, lt_of_lt_of_le i.2 hsrc⟩, ⟨i.2, hi⟩⟩
      invFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.2.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let heI : { j : Fin N_dst // act_in j = true } ≃ A_in :=
    { toFun := fun ⟨j, hj⟩ => ⟨⟨j.1, lt_of_lt_of_le j.2 hdst⟩, ⟨j.2, hj⟩⟩
      invFun := fun p => ⟨⟨p.1.1, p.2.1⟩, p.2.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hbit0_out : ∀ i : Fin P, eff_out i ⟨0, Nat.succ_pos w⟩ = true ↔
      ∃ h : i.1 < N_src, act_out ⟨i.1, h⟩ = true := by
    intro i; dsimp only [eff_out]; simp only [↓reduceDIte]
    by_cases h : i.1 < N_src
    · rw [dif_pos h]; exact ⟨fun ha => ⟨h, ha⟩, fun ⟨_, ha⟩ => ha⟩
    · rw [dif_neg h]; exact ⟨fun hf => (by cases hf), fun ⟨h', _⟩ => absurd h' h⟩
  have hbit0_in : ∀ j : Fin P, eff_in j ⟨0, Nat.succ_pos w⟩ = true ↔
      ∃ h : j.1 < N_dst, act_in ⟨j.1, h⟩ = true := by
    intro j; dsimp only [eff_in]; simp only [↓reduceDIte]
    by_cases h : j.1 < N_dst
    · rw [dif_pos h]; exact ⟨fun ha => ⟨h, ha⟩, fun ⟨_, ha⟩ => ha⟩
    · rw [dif_neg h]; exact ⟨fun hf => (by cases hf), fun ⟨h', _⟩ => absurd h' h⟩
  constructor
  · rintro ⟨e, he⟩
    let eA : A_in ≃ A_out := heI.symm.trans (e.symm.trans heO)
    have hcard_eq : Fintype.card { j : Fin P // ¬ (∃ h : j.1 < N_dst, act_in ⟨j.1, h⟩ = true) } =
        Fintype.card { i : Fin P // ¬ (∃ h : i.1 < N_src, act_out ⟨i.1, h⟩ = true) } := by
      have hcA : Fintype.card { j : Fin P // ∃ h : j.1 < N_dst, act_in ⟨j.1, h⟩ = true } =
          Fintype.card { i : Fin P // ∃ h : i.1 < N_src, act_out ⟨i.1, h⟩ = true } := Fintype.card_congr eA
      have h1 := Fintype.card_subtype_compl (fun j : Fin P => ∃ h : j.1 < N_dst, act_in ⟨j.1, h⟩ = true)
      have h2 := Fintype.card_subtype_compl (fun i : Fin P => ∃ h : i.1 < N_src, act_out ⟨i.1, h⟩ = true)
      omega
    let eC : { j : Fin P // ¬ (∃ h : j.1 < N_dst, act_in ⟨j.1, h⟩ = true) } ≃
        { i : Fin P // ¬ (∃ h : i.1 < N_src, act_out ⟨i.1, h⟩ = true) } :=
      Fintype.equivOfCardEq hcard_eq
    let π : Fin P ≃ Fin P :=
      (Equiv.sumCompl _).symm.trans ((Equiv.sumCongr eA eC).trans (Equiv.sumCompl _))
    refine ⟨π, fun j => ?_⟩
    by_cases hj : ∃ h : j.1 < N_dst, act_in ⟨j.1, h⟩ = true
    · have hπ : π j = (eA ⟨j, hj⟩).1 := by
        dsimp only [π]; rw [Equiv.trans_apply, Equiv.trans_apply]
        have hsc : (Equiv.sumCompl (fun j' : Fin P => ∃ h : j'.1 < N_dst, act_in ⟨j'.1, h⟩ = true)).symm j =
            Sum.inl ⟨j, hj⟩ :=
          @Equiv.sumCompl_symm_apply_of_pos _ (fun j' : Fin P => ∃ h : j'.1 < N_dst, act_in ⟨j'.1, h⟩ = true) _ j hj
        rw [hsc]; rfl
      rw [hπ]
      obtain ⟨hj_lt, hj_act⟩ := hj
      obtain ⟨hi_lt, hi_act⟩ := (eA ⟨j, ⟨hj_lt, hj_act⟩⟩).2
      have hpay : pay_in ⟨j.1, hj_lt⟩ = pay_out ⟨(eA ⟨j, ⟨hj_lt, hj_act⟩⟩).1.1, hi_lt⟩ := by
        have h1 := he (e.symm ⟨⟨j.1, hj_lt⟩, hj_act⟩)
        rw [e.apply_symm_apply] at h1
        exact h1
      funext b; dsimp only [eff_in, eff_out]
      rw [dif_pos hj_lt, dif_pos hi_lt]
      by_cases hb0 : b.1 = 0
      · rw [dif_pos hb0, dif_pos hb0, hj_act, hi_act]
      · rw [dif_neg hb0, dif_neg hb0, hj_act, hi_act, Bool.true_and, Bool.true_and]
        exact congrFun hpay ⟨b.1 - 1, by omega⟩
    · have hπ : π j = (eC ⟨j, hj⟩).1 := by
        dsimp only [π]; rw [Equiv.trans_apply, Equiv.trans_apply]
        have hsc : (Equiv.sumCompl (fun j' : Fin P => ∃ h : j'.1 < N_dst, act_in ⟨j'.1, h⟩ = true)).symm j =
            Sum.inr ⟨j, hj⟩ :=
          @Equiv.sumCompl_symm_apply_of_neg _ (fun j' : Fin P => ∃ h : j'.1 < N_dst, act_in ⟨j'.1, h⟩ = true) _ j hj
        rw [hsc]; rfl
      rw [hπ]
      have hi : ¬ (∃ h : (eC ⟨j, hj⟩).1.1 < N_src, act_out ⟨(eC ⟨j, hj⟩).1.1, h⟩ = true) := (eC ⟨j, hj⟩).2
      funext b; dsimp only [eff_in, eff_out]
      have hL : (if h : j.1 < N_dst then if hb : b.1 = 0 then act_in ⟨j.1, h⟩ else act_in ⟨j.1, h⟩ && pay_in ⟨j.1, h⟩ ⟨b.1 - 1, by omega⟩ else false) = false := by
        by_cases h1 : j.1 < N_dst
        · rw [dif_pos h1]
          have ha : act_in ⟨j.1, h1⟩ = false := by
            cases hact : act_in ⟨j.1, h1⟩
            · rfl
            · exact absurd ⟨h1, hact⟩ hj
          by_cases h2 : b.1 = 0
          · rw [dif_pos h2, ha]
          · rw [dif_neg h2, ha]; rfl
        · rw [dif_neg h1]
      have hR : (if h : (eC ⟨j, hj⟩).1.1 < N_src then if hb : b.1 = 0 then act_out ⟨(eC ⟨j, hj⟩).1.1, h⟩ else act_out ⟨(eC ⟨j, hj⟩).1.1, h⟩ && pay_out ⟨(eC ⟨j, hj⟩).1.1, h⟩ ⟨b.1 - 1, by omega⟩ else false) = false := by
        by_cases h1 : (eC ⟨j, hj⟩).1.1 < N_src
        · rw [dif_pos h1]
          have ha : act_out ⟨(eC ⟨j, hj⟩).1.1, h1⟩ = false := by
            cases hact : act_out ⟨(eC ⟨j, hj⟩).1.1, h1⟩
            · rfl
            · exact absurd ⟨h1, hact⟩ hi
          by_cases h2 : b.1 = 0
          · rw [dif_pos h2, ha]
          · rw [dif_neg h2, ha]; rfl
        · rw [dif_neg h1]
      exact hL.trans hR.symm
  · rintro ⟨π, hπ⟩
    let eA : A_out ≃ A_in :=
      { toFun := fun ⟨i, hi⟩ =>
          ⟨π.symm i, (hbit0_in (π.symm i)).mp (by
            have h1 := congrFun (hπ (π.symm i)) ⟨0, Nat.succ_pos w⟩
            rw [π.apply_symm_apply] at h1
            exact h1.trans ((hbit0_out i).mpr hi))⟩
        invFun := fun ⟨j, hj⟩ =>
          ⟨π j, (hbit0_out (π j)).mp ((congrFun (hπ j) ⟨0, Nat.succ_pos w⟩).symm.trans ((hbit0_in j).mpr hj))⟩
        left_inv := fun ⟨i, _⟩ => Subtype.ext (π.apply_symm_apply i)
        right_inv := fun ⟨j, _⟩ => Subtype.ext (π.symm_apply_apply j) }
    let e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true } :=
      heO.trans (eA.trans heI.symm)
    refine ⟨e, fun ⟨i, hi⟩ => ?_⟩
    funext b
    let jP : Fin P := π.symm ⟨i.1, lt_of_lt_of_le i.2 hsrc⟩
    have hj_act : ∃ h : jP.1 < N_dst, act_in ⟨jP.1, h⟩ = true := (eA (heO ⟨i, hi⟩)).2
    have h1 := congrFun (hπ jP) ⟨b.1 + 1, by omega⟩
    have hπj : π jP = ⟨i.1, lt_of_lt_of_le i.2 hsrc⟩ := π.apply_symm_apply _
    rw [hπj] at h1
    dsimp only [eff_in, eff_out] at h1
    rw [dif_pos hj_act.1, dif_pos i.2, dif_neg (by omega), dif_neg (by omega),
      hj_act.2, hi, Bool.true_and, Bool.true_and] at h1
    simpa [e, heO, heI, eA, jP] using h1

private lemma wide_chunk_router
    (K : Type) [Field K] (a : ℕ) (C ζ : ℝ) (ha : 2 ≤ a) (hC : 0 < C) (hζ : 0 < ζ)
    (hBij : ∀ (h w : ℕ), 1 ≤ h → h ^ a ≤ w →
      let bijFun : (Fin (2 ^ h * (2 * w)) → Bool) → K := fun input =>
        let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
          input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
        let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
          input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
        if ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i) then 1 else 0
      (netVol K bijFun : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∃ C_rt : ℝ, 0 < C_rt ∧
      ∀ (N_src N_dst w : ℕ),
        let M : ℕ := max 1 (max N_src N_dst)
        let h_c : ℕ := max 1 (Nat.clog 2 M)
        h_c ^ a ≤ w + 1 →
        let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
          let act_out (i : Fin N_src) : Bool :=
            input ⟨i.1 * (w + 1), by
              have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at this; omega⟩
          let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
            input ⟨i.1 * (w + 1) + 1 + b.1, by
              have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at this; omega⟩
          let act_in (j : Fin N_dst) : Bool :=
            input ⟨(N_src + j.1) * (w + 1), by
              have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at this; omega⟩
          let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
            input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
              have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at this; omega⟩
          if ∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
              ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0
        (netVol K activeBijFun : ℝ) ≤
          C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ := by
  refine ⟨2 * C + 80, by linarith, fun N_src N_dst w => ?_⟩
  intro M h_c hwa activeBijFun
  have hh1 : 1 ≤ h_c := le_max_left _ _
  have hM1 : 1 ≤ M := le_max_left _ _
  have hP_ge_M : M ≤ 2 ^ h_c :=
    (Nat.le_pow_clog (by omega : 1 < 2) M).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hP_le_2M : 2 ^ h_c ≤ 2 * M := by
    by_cases hM_eq : M = 1
    · have hc : Nat.clog 2 1 = 0 := by simp
      have hh : h_c = 1 := by dsimp [h_c]; rw [hM_eq, hc]; simp
      rw [hh, hM_eq]; norm_num
    · have hclog1 : 1 ≤ Nat.clog 2 M := by
        have hlt : 2 ^ 0 < M := by omega
        by_contra h0; push Not at h0
        have hc0 : Nat.clog 2 M = 0 := by omega
        have hle := Nat.le_pow_clog (by omega : 1 < 2) M
        rw [hc0] at hle; omega
      have hh : h_c = Nat.clog 2 M := max_eq_right hclog1
      rw [hh]
      have hpred : 2 ^ (Nat.clog 2 M - 1) < M := Nat.pow_pred_clog_lt_self (by omega) (by omega)
      have h2 : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hclog1]
      omega
  have hsrc_le : N_src ≤ 2 ^ h_c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP_ge_M
  have hdst_le : N_dst ≤ 2 ^ h_c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hP_ge_M
  let bijFun : (Fin (2 ^ h_c * (2 * (w + 1))) → Bool) → K := fun input =>
    let src (i : Fin (2 ^ h_c)) (b : Fin (w + 1)) : Bool :=
      input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    let dst (i : Fin (2 ^ h_c)) (b : Fin (w + 1)) : Bool :=
      input (finProdFinEquiv (i, ⟨(w + 1) + b.1, by omega⟩))
    if ∃ π : Fin (2 ^ h_c) ≃ Fin (2 ^ h_c), ∀ i, dst i = src (π i) then 1 else 0
  obtain ⟨Nbij, hTbij, hEbij, hSbij⟩ := netVol_exists_optimal bijFun
  have hBijBd : (Nbij.size : ℝ) ≤ C * (2 ^ h_c : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ := by
    rw [hSbij]; exact hBij h_c (w + 1) hh1 hwa
  -- Build `AbstractSeatModNet` connecting `input` to `Nbij` via zero-masking & padding!
  let IntVar := Fin (2 ^ h_c * (2 * (w + 1)))
  let pinZero3 : TensorNet K 3 := singleVertNet 3 (fun y => if y 2 = false then 1 else 0)
  let eqGate3 : TensorNet K 3 := singleVertNet 3 (fun y => if y 2 = y 0 then 1 else 0)
  let andGate3 : TensorNet K 3 := singleVertNet 3 (fun y => if y 2 = (y 0 && y 1) then 1 else 0)
  let Mod := Unit ⊕ (Fin (2 ^ h_c) × Fin (w + 1)) ⊕ (Fin (2 ^ h_c) × Fin (w + 1))
  let ar : Mod → ℕ
    | Sum.inl () => 2 ^ h_c * (2 * (w + 1))
    | Sum.inr _ => 3
  let nets : ∀ m : Mod, TensorNet K (ar m)
    | Sum.inl () => Nbij
    | Sum.inr (Sum.inl (i, b)) =>
      if i.1 < N_src then (if b.1 = 0 then eqGate3 else andGate3) else pinZero3
    | Sum.inr (Sum.inr (j, b)) =>
      if j.1 < N_dst then (if b.1 = 0 then eqGate3 else andGate3) else pinZero3
  let wires : ∀ m : Mod, Fin (ar m) → IntVar ⊕ Fin ((N_src + N_dst) * (w + 1))
    | Sum.inl (), q => Sum.inl q
    | Sum.inr (Sum.inl (i, b)), ⟨0, _⟩ =>
      if h1 : i.1 < N_src then
        Sum.inr ⟨i.1 * (w + 1), by
          have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩
      else Sum.inl (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    | Sum.inr (Sum.inl (i, b)), ⟨1, _⟩ =>
      if h1 : i.1 < N_src then
        if h2 : b.1 = 0 then Sum.inl (finProdFinEquiv (i, ⟨b.1, by omega⟩))
        else Sum.inr ⟨i.1 * (w + 1) + 1 + (b.1 - 1), by
          have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩
      else Sum.inl (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    | Sum.inr (Sum.inl (i, b)), ⟨2, _⟩ => Sum.inl (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    | Sum.inr (Sum.inr (j, b)), ⟨0, _⟩ =>
      if h1 : j.1 < N_dst then
        Sum.inr ⟨(N_src + j.1) * (w + 1), by
          have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩
      else Sum.inl (finProdFinEquiv (j, ⟨(w + 1) + b.1, by omega⟩))
    | Sum.inr (Sum.inr (j, b)), ⟨1, _⟩ =>
      if h1 : j.1 < N_dst then
        if h2 : b.1 = 0 then Sum.inl (finProdFinEquiv (j, ⟨(w + 1) + b.1, by omega⟩))
        else Sum.inr ⟨(N_src + j.1) * (w + 1) + 1 + (b.1 - 1), by
          have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at this; omega⟩
      else Sum.inl (finProdFinEquiv (j, ⟨(w + 1) + b.1, by omega⟩))
    | Sum.inr (Sum.inr (j, b)), ⟨2, _⟩ => Sum.inl (finProdFinEquiv (j, ⟨(w + 1) + b.1, by omega⟩))
  let Mnet : AbstractSeatModNet K ((N_src + N_dst) * (w + 1)) 0 Fin.elim0 (fun r => Fin.elim0 r) IntVar Mod :=
    { modKind := fun _ => none
      trivArity := ar
      trivNet := nets
      hTriv := fun m => by
        rcases m with ⟨⟩ | ⟨i, b⟩ | ⟨j, b⟩
        · exact hTbij
        · dsimp only [nets, ar]; split_ifs <;> exact singleVertNet_isTrivalent (by omega) _
        · dsimp only [nets, ar]; split_ifs <;> exact singleVertNet_isTrivalent (by omega) _
      wire := wires }
  obtain ⟨N, hNv, hNe, hNs⟩ := Mnet.compile_exists
  have hTrivN : N.isTrivalent := fun v => (hNv v).elim id (fun ⟨r, _⟩ => Fin.elim0 r)
  have hEvalN : N.eval = activeBijFun := by
    funext input
    rw [hNe]
    let act_out (i : Fin N_src) : Bool :=
      input ⟨i.1 * (w + 1), by
        have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; omega⟩
    let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
      input ⟨i.1 * (w + 1) + 1 + b.1, by
        have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; omega⟩
    let act_in (j : Fin N_dst) : Bool :=
      input ⟨(N_src + j.1) * (w + 1), by
        have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; omega⟩
    let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
      input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
        have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this; omega⟩
    let eff_out (i : Fin (2 ^ h_c)) (b : Fin (w + 1)) : Bool :=
      if h : i.1 < N_src then
        if hb : b.1 = 0 then act_out ⟨i.1, h⟩
        else act_out ⟨i.1, h⟩ && pay_out ⟨i.1, h⟩ ⟨b.1 - 1, by omega⟩
      else false
    let eff_in (j : Fin (2 ^ h_c)) (b : Fin (w + 1)) : Bool :=
      if h : j.1 < N_dst then
        if hb : b.1 = 0 then act_in ⟨j.1, h⟩
        else act_in ⟨j.1, h⟩ && pay_in ⟨j.1, h⟩ ⟨b.1 - 1, by omega⟩
      else false
    let canonA : IntVar → Bool := fun q =>
      let pq := finProdFinEquiv.symm q
      if h : pq.2.1 < w + 1 then eff_out pq.1 ⟨pq.2.1, h⟩
      else eff_in pq.1 ⟨pq.2.1 - (w + 1), by omega⟩
    have hterm : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (Mnet.modNet m).eval (fun p => Sum.elim assign input (Mnet.wire m p))) =
        if assign = canonA then bijFun canonA else 0 := by
      intro assign
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
      have h0 : (Mnet.modNet (Sum.inl ())).eval (fun p => Sum.elim assign input (Mnet.wire (Sum.inl ()) p)) =
          bijFun assign := by
        rw [Mnet.modNet_eval_none _ rfl]; dsimp [Mnet, nets, wires]; rw [hEbij]; rfl
      have hS : ∀ ib : Fin (2 ^ h_c) × Fin (w + 1),
          (Mnet.modNet (Sum.inr (Sum.inl ib))).eval
            (fun p => Sum.elim assign input (Mnet.wire (Sum.inr (Sum.inl ib)) p)) =
          if assign (finProdFinEquiv (ib.1, ⟨ib.2.1, by omega⟩)) = eff_out ib.1 ib.2 then 1 else 0 := by
        rintro ⟨i, b⟩
        rw [Mnet.modNet_eval_none' _ rfl assign input (wires (Sum.inr (Sum.inl (i, b)))) (fun _ => rfl)]
        dsimp only [Mnet, nets, wires, eff_out]
        by_cases h1 : i.1 < N_src
        · by_cases h2 : b.1 = 0
          · rw [if_pos h1, if_pos h2]; dsimp only [eqGate3]; rw [singleVertNet_eval]
            simp [h1, h2, act_out]
          · rw [if_pos h1, if_neg h2]; dsimp only [andGate3]; rw [singleVertNet_eval]
            simp [h1, h2, act_out, pay_out]
        · rw [if_neg h1]; dsimp only [pinZero3]; rw [singleVertNet_eval]
          simp [h1]; rfl
      have hD : ∀ jb : Fin (2 ^ h_c) × Fin (w + 1),
          (Mnet.modNet (Sum.inr (Sum.inr jb))).eval
            (fun p => Sum.elim assign input (Mnet.wire (Sum.inr (Sum.inr jb)) p)) =
          if assign (finProdFinEquiv (jb.1, ⟨(w + 1) + jb.2.1, by omega⟩)) = eff_in jb.1 jb.2 then 1 else 0 := by
        rintro ⟨j, b⟩
        rw [Mnet.modNet_eval_none' _ rfl assign input (wires (Sum.inr (Sum.inr (j, b)))) (fun _ => rfl)]
        dsimp only [Mnet, nets, wires, eff_in]
        by_cases h1 : j.1 < N_dst
        · by_cases h2 : b.1 = 0
          · rw [if_pos h1, if_pos h2]; dsimp only [eqGate3]; rw [singleVertNet_eval]
            simp [h1, h2, act_in]
          · rw [if_pos h1, if_neg h2]; dsimp only [andGate3]; rw [singleVertNet_eval]
            simp [h1, h2, act_in, pay_in]
        · rw [if_neg h1]; dsimp only [pinZero3]; rw [singleVertNet_eval]
          simp [h1]; rfl
      rw [show (default : Unit) = () from rfl, h0]; simp_rw [hS, hD]
      have hcanon_eq : assign = canonA ↔
          (∀ ib : Fin (2 ^ h_c) × Fin (w + 1),
            assign (finProdFinEquiv (ib.1, ⟨ib.2.1, by omega⟩)) = eff_out ib.1 ib.2) ∧
          (∀ jb : Fin (2 ^ h_c) × Fin (w + 1),
            assign (finProdFinEquiv (jb.1, ⟨(w + 1) + jb.2.1, by omega⟩)) = eff_in jb.1 jb.2) := by
        constructor
        · rintro rfl; constructor
          · rintro ⟨i, b⟩
            have hp := finProdFinEquiv.symm_apply_apply (i, (⟨b.1, by omega⟩ : Fin (2 * (w + 1))))
            dsimp only [canonA]; simp only [hp, b.2, ↓reduceDIte]
          · rintro ⟨j, b⟩
            have hp := finProdFinEquiv.symm_apply_apply (j, (⟨(w + 1) + b.1, by omega⟩ : Fin (2 * (w + 1))))
            have hnot : ¬ ((w + 1) + b.1 < w + 1) := by omega
            dsimp only [canonA]; simp only [hp, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        · rintro ⟨h1, h2⟩; funext q
          let pq := finProdFinEquiv.symm q
          have hq : finProdFinEquiv pq = q := finProdFinEquiv.apply_symm_apply q
          dsimp only [canonA]
          by_cases hlt : pq.2.1 < w + 1
          · rw [dif_pos hlt]
            have h1' := h1 (pq.1, ⟨pq.2.1, hlt⟩)
            have heq : finProdFinEquiv (pq.1, (⟨pq.2.1, by omega⟩ : Fin (2 * (w + 1)))) = q := by
              convert hq using 1
            rw [heq] at h1'; exact h1'
          · rw [dif_neg hlt]
            have h2' := h2 (pq.1, ⟨pq.2.1 - (w + 1), by omega⟩)
            have heq : finProdFinEquiv (pq.1, (⟨(w + 1) + (pq.2.1 - (w + 1)), by omega⟩ : Fin (2 * (w + 1)))) = q := by
              refine (congrArg finProdFinEquiv ?_).trans hq
              exact Prod.ext rfl (Fin.ext (by dsimp; omega))
            rw [heq] at h2'; exact h2'
      by_cases ha : assign = canonA
      · rw [if_pos ha, ha]
        have ⟨h1, h2⟩ := hcanon_eq.mp ha
        have hp1 : (∏ ib : Fin (2 ^ h_c) × Fin (w + 1),
            if canonA (finProdFinEquiv (ib.1, ⟨ib.2.1, by omega⟩)) = eff_out ib.1 ib.2 then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun ib _ => if_pos (ha ▸ h1 ib)
        have hp2 : (∏ jb : Fin (2 ^ h_c) × Fin (w + 1),
            if canonA (finProdFinEquiv (jb.1, ⟨(w + 1) + jb.2.1, by omega⟩)) = eff_in jb.1 jb.2 then (1 : K) else 0) = 1 :=
          Finset.prod_eq_one fun jb _ => if_pos (ha ▸ h2 jb)
        rw [hp1, hp2]; ring
      · rw [if_neg ha]
        have hnot : ¬ ((∀ ib : Fin (2 ^ h_c) × Fin (w + 1),
            assign (finProdFinEquiv (ib.1, ⟨ib.2.1, by omega⟩)) = eff_out ib.1 ib.2) ∧
          (∀ jb : Fin (2 ^ h_c) × Fin (w + 1),
            assign (finProdFinEquiv (jb.1, ⟨(w + 1) + jb.2.1, by omega⟩)) = eff_in jb.1 jb.2)) :=
          fun h => ha (hcanon_eq.mpr h)
        by_cases h1 : ∀ ib : Fin (2 ^ h_c) × Fin (w + 1),
            assign (finProdFinEquiv (ib.1, ⟨ib.2.1, by omega⟩)) = eff_out ib.1 ib.2
        · have h2 : ∃ jb : Fin (2 ^ h_c) × Fin (w + 1),
              assign (finProdFinEquiv (jb.1, ⟨(w + 1) + jb.2.1, by omega⟩)) ≠ eff_in jb.1 jb.2 := by
            by_contra hall; push Not at hall; exact hnot ⟨h1, hall⟩
          rcases h2 with ⟨jb, hjb⟩
          have hz : (∏ jb' : Fin (2 ^ h_c) × Fin (w + 1),
              if assign (finProdFinEquiv (jb'.1, ⟨(w + 1) + jb'.2.1, by omega⟩)) = eff_in jb'.1 jb'.2 then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ jb) (if_neg hjb)
          rw [hz]; ring
        · push Not at h1; rcases h1 with ⟨ib, hib⟩
          have hz : (∏ ib' : Fin (2 ^ h_c) × Fin (w + 1),
              if assign (finProdFinEquiv (ib'.1, ⟨ib'.2.1, by omega⟩)) = eff_out ib'.1 ib'.2 then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ib) (if_neg hib)
          rw [hz]; ring
    simp_rw [hterm]
    refine (Finset.sum_eq_single canonA (fun _ _ hx => if_neg hx) (fun hc => by simp at hc)).trans ?_
    rw [if_pos rfl]
    -- Show `bijFun canonA = activeBijFun input` using `active_bij_iff_padded_perm`!
    dsimp only [bijFun, activeBijFun]
    congr 1; apply propext
    have hsrc_c : ∀ i, (fun b : Fin (w + 1) => canonA (finProdFinEquiv (i, ⟨b.1, by omega⟩))) = eff_out i := by
      intro i; funext b
      have hp := finProdFinEquiv.symm_apply_apply (i, (⟨b.1, by omega⟩ : Fin (2 * (w + 1))))
      dsimp only [canonA]; simp only [hp, b.2, ↓reduceDIte]
    have hdst_c : ∀ j, (fun b : Fin (w + 1) => canonA (finProdFinEquiv (j, ⟨(w + 1) + b.1, by omega⟩))) = eff_in j := by
      intro j; funext b
      have hp := finProdFinEquiv.symm_apply_apply (j, (⟨(w + 1) + b.1, by omega⟩ : Fin (2 * (w + 1))))
      have hnot : ¬ ((w + 1) + b.1 < w + 1) := by omega
      dsimp only [canonA]; simp only [hp, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    simp_rw [hsrc_c, hdst_c]
    exact (active_bij_iff_padded_perm hsrc_le hdst_le act_out pay_out act_in pay_in).symm
  -- Volume bound
  have hvol_nat : netVol K activeBijFun ≤
      Nbij.size + 32 * (2 ^ h_c * (w + 1)) := by
    refine (netVol_le_of_exists N hTrivN hEvalN).trans (hNs.trans ?_)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    have h0 : (Mnet.modNet (Sum.inl ())).numVerts + (Mnet.modNet (Sum.inl ())).numIntEdges +
        3 * Mnet.arity (Sum.inl ()) ≤ Nbij.size + 6 * (2 ^ h_c * (w + 1)) := by
      have hb : (Mnet.modNet (Sum.inl ())).numVerts + (Mnet.modNet (Sum.inl ())).numIntEdges ≤ Nbij.size := by
        rw [Mnet.modNet_baseSize]; exact Nat.le_add_right _ _
      have ha : 3 * Mnet.arity (Sum.inl ()) = 6 * (2 ^ h_c * (w + 1)) := by
        dsimp only [Mnet, ar, AbstractSeatModNet.arity]; ring
      omega
    have h1 : (∑ ib : Fin (2 ^ h_c) × Fin (w + 1),
        ((Mnet.modNet (Sum.inr (Sum.inl ib))).numVerts +
         (Mnet.modNet (Sum.inr (Sum.inl ib))).numIntEdges + 3 * Mnet.arity (Sum.inr (Sum.inl ib)))) ≤
        10 * (2 ^ h_c * (w + 1)) := by
      calc _ ≤ ∑ _ib : Fin (2 ^ h_c) × Fin (w + 1), 10 := Finset.sum_le_sum fun ib _ => by
            have hb : (Mnet.modNet (Sum.inr (Sum.inl ib))).numVerts +
                (Mnet.modNet (Sum.inr (Sum.inl ib))).numIntEdges = 1 := by
              rw [Mnet.modNet_baseSize]; dsimp only [Mnet, nets]; split_ifs <;> rfl
            have ha : Mnet.arity (Sum.inr (Sum.inl ib)) = 3 := rfl
            omega
        _ = 10 * (2 ^ h_c * (w + 1)) := by simp [Finset.sum_const, smul_eq_mul]; ring
    have h2 : (∑ jb : Fin (2 ^ h_c) × Fin (w + 1),
        ((Mnet.modNet (Sum.inr (Sum.inr jb))).numVerts +
         (Mnet.modNet (Sum.inr (Sum.inr jb))).numIntEdges + 3 * Mnet.arity (Sum.inr (Sum.inr jb)))) ≤
        10 * (2 ^ h_c * (w + 1)) := by
      calc _ ≤ ∑ _jb : Fin (2 ^ h_c) × Fin (w + 1), 10 := Finset.sum_le_sum fun jb _ => by
            have hb : (Mnet.modNet (Sum.inr (Sum.inr jb))).numVerts +
                (Mnet.modNet (Sum.inr (Sum.inr jb))).numIntEdges = 1 := by
              rw [Mnet.modNet_baseSize]; dsimp only [Mnet, nets]; split_ifs <;> rfl
            have ha : Mnet.arity (Sum.inr (Sum.inr jb)) = 3 := rfl
            omega
        _ = 10 * (2 ^ h_c * (w + 1)) := by simp [Finset.sum_const, smul_eq_mul]; ring
    have hcIV : Fintype.card IntVar = 2 * (2 ^ h_c * (w + 1)) := by
      rw [Fintype.card_fin]; ring
    have hExtLe : (N_src + N_dst) * (w + 1) ≤ 2 * (2 ^ h_c * (w + 1)) := by
      have : N_src + N_dst ≤ 2 * 2 ^ h_c := by omega
      calc (N_src + N_dst) * (w + 1) ≤ (2 * 2 ^ h_c) * (w + 1) := Nat.mul_le_mul_right _ this
        _ = 2 * (2 ^ h_c * (w + 1)) := by ring
    rw [show (default : Unit) = () from rfl, hcIV]
    omega
  have hvol_R : (netVol K activeBijFun : ℝ) ≤
      (Nbij.size : ℝ) + 32 * ((2 ^ h_c : ℝ) * ((w + 1 : ℕ) : ℝ)) := by
    exact_mod_cast hvol_nat
  have hh_ge1 : (1 : ℝ) ≤ (h_c : ℝ) := by exact_mod_cast hh1
  have hhz : (1 : ℝ) ≤ (h_c : ℝ) ^ ζ := Real.one_le_rpow hh_ge1 (le_of_lt hζ)
  have h2M_R : (2 ^ h_c : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hP_le_2M
  have h32 : 32 * ((2 ^ h_c : ℝ) * ((w + 1 : ℕ) : ℝ)) ≤
      32 * ((2 ^ h_c : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) := by
    have hnn : (0 : ℝ) ≤ (2 ^ h_c : ℝ) * ((w + 1 : ℕ) : ℝ) := by positivity
    nlinarith only [hhz, hnn]
  have hcomb : (netVol K activeBijFun : ℝ) ≤
      (C + 32) * (2 ^ h_c : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ := by
    linarith only [hvol_R, hBijBd, h32]
  have hC2 : (C + 32) * (2 ^ h_c : ℝ) ≤ (2 * C + 80) * (M : ℝ) := by
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by positivity
    nlinarith only [h2M_R, hC, hM_nn]
  calc (netVol K activeBijFun : ℝ)
      ≤ ((C + 32) * (2 ^ h_c : ℝ)) * (((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) := by linarith only [hcomb]
    _ ≤ ((2 * C + 80) * (M : ℝ)) * (((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) :=
        mul_le_mul_of_nonneg_right hC2 (by positivity)
    _ = (2 * C + 80) * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ := by ring

/-! ## Section 5: Part 2 — Binary relay-tree degree-`≤ 4` reduction & canonical bundling -/

/-- Helper 5.1: Canonical `(col, locIdx, j)` port ordering for any loopless adjacent-hosted edge graph. -/
private lemma canonicalBundle_of_edgeGraph
    (numHost numCols locCap nExt numVerts numIntEdges : ℕ)
    (adj : Fin numHost → Fin numHost → Bool)
    (hSym : ∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁)
    (col : Fin numHost → Fin numCols)
    (hDist2 : ∀ h₁ h₂, h₁ ≠ h₂ →
      (adj h₁ h₂ = true ∨ ∃ h₀, adj h₁ h₀ = true ∧ adj h₀ h₂ = true) →
      col h₁ ≠ col h₂)
    (hostOf : Fin numVerts → Fin numHost)
    (locIdx : Fin numVerts → Fin locCap)
    (hInjLoc : ∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w)
    (extDeg : Fin numVerts → ℕ)
    (extWire : ∀ v : Fin numVerts, Fin (extDeg v) → Fin nExt)
    (hExtInj : ∀ v₁ p₁ v₂ p₂, extWire v₁ p₁ = extWire v₂ p₂ →
      (⟨v₁, p₁⟩ : Σ v, Fin (extDeg v)) = ⟨v₂, p₂⟩)
    (ep1 ep2 : Fin numIntEdges → Fin numVerts)
    (hNoLoop : ∀ e, ep1 e ≠ ep2 e)
    (hAdjEdge : ∀ e, hostOf (ep1 e) = hostOf (ep2 e) ∨
      adj (hostOf (ep1 e)) (hostOf (ep2 e)) = true) :
    ∃ (deg : Fin numVerts → ℕ)
      (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
      (inBundleW : Fin numVerts → Fin numVerts → ℕ)
      (portEdge : ∀ v : Fin numVerts,
        Fin (deg v) ≃ Fin (extDeg v) ⊕ { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v }),
      (∀ e : Fin numIntEdges,
        (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inl e).card ≤ 2) ∧
      (∀ e : Fin numIntEdges,
        1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inl e).card) ∧
      (∀ b : Fin nExt,
        (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
          wire vp.1 vp.2 = Sum.inr b).card ≤ 1) ∧
      (∀ u v, inBundleW u v = inBundleW v u) ∧
      (∀ u, inBundleW u u = 0) ∧
      (∀ u v, 0 < inBundleW u v →
        hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
      (∀ v, deg v = extDeg v + ∑ u : Fin numVerts, inBundleW v u) ∧
      (∀ v (p : Fin (deg v)), p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b) ∧
      (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
        ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
          pv.1 = extDeg v +
            (∑ u' ∈ Finset.univ.filter (fun u' =>
              (col (hostOf u')).1 * locCap + (locIdx u').1 <
              (col (hostOf u)).1 * locCap + (locIdx u).1),
              inBundleW v u') + j ∧
          pu.1 = extDeg u +
            (∑ v' ∈ Finset.univ.filter (fun v' =>
              (col (hostOf v')).1 * locCap + (locIdx v').1 <
              (col (hostOf v)).1 * locCap + (locIdx v).1),
              inBundleW u v') + j ∧
          wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) ∧
      (∀ v₁ p₁ v₂ p₂ e,
        wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
        hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
      (∀ v q, wire v ((portEdge v).symm (Sum.inl q)) = Sum.inr (extWire v q)) ∧
      (∀ v (e : Fin numIntEdges) (he : ep1 e = v ∨ ep2 e = v),
        wire v ((portEdge v).symm (Sum.inr ⟨e, he⟩)) = Sum.inl e) := by
  let edgeSet (v u : Fin numVerts) : Finset (Fin numIntEdges) :=
    Finset.univ.filter fun e => (ep1 e = v ∧ ep2 e = u) ∨ (ep1 e = u ∧ ep2 e = v)
  have hedgeSet_symm : ∀ v u, edgeSet v u = edgeSet u v := fun v u => by
    ext e; simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact or_comm
  have hedgeSet_diag : ∀ v, edgeSet v v = ∅ := fun v => by
    ext e; simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hNoLoop e (h1.trans h2.symm)
  let inBundleW (v u : Fin numVerts) : ℕ := (edgeSet v u).card
  have hinBW_symm : ∀ v u, inBundleW v u = inBundleW u v := fun v u =>
    congrArg Finset.card (hedgeSet_symm v u)
  have hinBW_diag : ∀ v, inBundleW v v = 0 := fun v => by
    dsimp only [inBundleW]; rw [hedgeSet_diag]; rfl
  have hinBW_adj : ∀ v u, 0 < inBundleW v u →
      hostOf v = hostOf u ∨ adj (hostOf v) (hostOf u) = true := by
    intro v u hpos
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hAdjEdge e
    · rcases hAdjEdge e with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr (by rw [hSym]; exact hadj)
  let key (u : Fin numVerts) : ℕ := (col (hostOf u)).1 * locCap + (locIdx u).1
  have hKeyInj : ∀ v u₁ u₂, 0 < inBundleW v u₁ → 0 < inBundleW v u₂ → key u₁ = key u₂ → u₁ = u₂ := by
    intro v u₁ u₂ h1 h2 hkeq
    by_contra hne
    have hloc1 := (locIdx u₁).2
    have hloc2 := (locIdx u₂).2
    have hcol_eq : col (hostOf u₁) = col (hostOf u₂) := by
      apply Fin.ext
      have hdiv1 : key u₁ / locCap = (col (hostOf u₁)).1 := by
        dsimp only [key]
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < locCap), Nat.div_eq_of_lt hloc1, add_zero]
      have hdiv2 : key u₂ / locCap = (col (hostOf u₂)).1 := by
        dsimp only [key]
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < locCap), Nat.div_eq_of_lt hloc2, add_zero]
      rw [← hdiv1, ← hdiv2, hkeq]
    have hhost_eq : hostOf u₁ = hostOf u₂ := by
      by_contra hneH
      have ha1 := hinBW_adj v u₁ h1
      have ha2 := hinBW_adj v u₂ h2
      have hreach : adj (hostOf u₁) (hostOf u₂) = true ∨
          ∃ h₀, adj (hostOf u₁) h₀ = true ∧ adj h₀ (hostOf u₂) = true := by
        rcases ha1 with heq1 | hadj1
        · rcases ha2 with heq2 | hadj2
          · exact absurd (heq1.symm.trans heq2) hneH
          · exact Or.inl (heq1 ▸ hadj2)
        · rcases ha2 with heq2 | hadj2
          · exact Or.inl (by rw [← heq2, hSym]; exact hadj1)
          · exact Or.inr ⟨hostOf v, by rw [hSym]; exact hadj1, hadj2⟩
      exact hDist2 (hostOf u₁) (hostOf u₂) hneH hreach hcol_eq
    have hloc_eq : locIdx u₁ = locIdx u₂ := by
      apply Fin.ext
      dsimp only [key] at hkeq
      rw [hhost_eq] at hkeq
      omega
    exact hne (hInjLoc u₁ u₂ hhost_eq hloc_eq)
  let deg (v : Fin numVerts) : ℕ := extDeg v + ∑ u : Fin numVerts, inBundleW v u
  let offset (v u : Fin numVerts) : ℕ :=
    extDeg v + ∑ u' ∈ Finset.univ.filter (fun u' => key u' < key u), inBundleW v u'
  have hoff_lt : ∀ v u (j : Fin (inBundleW v u)), offset v u + j.1 < deg v := by
    intro v u j
    let s := Finset.univ.filter (fun u' : Fin numVerts => key u' < key u)
    have hu_not : u ∉ s := by simp [s]
    have hsub : insert u s ⊆ Finset.univ := Finset.subset_univ _
    have hle : inBundleW v u + ∑ u' ∈ s, inBundleW v u' ≤ ∑ u' : Fin numVerts, inBundleW v u' := by
      rw [← Finset.sum_insert hu_not]
      exact Finset.sum_le_sum_of_subset hsub
    have hj := j.2
    dsimp only [offset, deg, s] at hle ⊢
    omega
  let portFun (v : Fin numVerts) :
      Fin (extDeg v) ⊕ (Σ u : Fin numVerts, Fin (inBundleW v u)) → Fin (deg v)
    | Sum.inl q => ⟨q.1, by dsimp [deg]; omega⟩
    | Sum.inr ⟨u, j⟩ => ⟨offset v u + j.1, hoff_lt v u j⟩
  have hPortInj : ∀ v, Function.Injective (portFun v) := by
    intro v a b hab
    have hval : (portFun v a).1 = (portFun v b).1 := congrArg Fin.val hab
    rcases a with q₁ | ⟨u₁, j₁⟩ <;> rcases b with q₂ | ⟨u₂, j₂⟩
    · exact congrArg Sum.inl (Fin.ext hval)
    · dsimp [portFun, offset] at hval; have := q₁.2; omega
    · dsimp [portFun, offset] at hval; have := q₂.2; omega
    · dsimp [portFun] at hval
      have hpos1 : 0 < inBundleW v u₁ := Nat.zero_lt_of_lt j₁.2
      have hpos2 : 0 < inBundleW v u₂ := Nat.zero_lt_of_lt j₂.2
      by_cases hu : u₁ = u₂
      · subst hu
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval))))
      · exfalso
        have hk_ne : key u₁ ≠ key u₂ := fun h => hu (hKeyInj v u₁ u₂ hpos1 hpos2 h)
        have hstep : ∀ a b : Fin numVerts, key a < key b →
            offset v a + inBundleW v a ≤ offset v b := by
          intro a b hlt
          let sa := Finset.univ.filter (fun u' : Fin numVerts => key u' < key a)
          let sb := Finset.univ.filter (fun u' : Fin numVerts => key u' < key b)
          have ha_not : a ∉ sa := by simp [sa]
          have hsub : insert a sa ⊆ sb := by
            intro x hx
            simp only [Finset.mem_insert, sa, sb, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with rfl | hx' <;> omega
          have hle := Finset.sum_le_sum_of_subset (f := fun u' => inBundleW v u') hsub
          rw [Finset.sum_insert ha_not] at hle
          dsimp only [offset, sa, sb] at hle ⊢; omega
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have := hstep u₁ u₂ hlt; have := j₁.2; omega
        · have := hstep u₂ u₁ hgt; have := j₂.2; omega
  let portSplit (v : Fin numVerts) :
      Fin (extDeg v) ⊕ (Σ u : Fin numVerts, Fin (inBundleW v u)) ≃ Fin (deg v) :=
    Equiv.ofBijective (portFun v) ((Fintype.bijective_iff_injective_and_card (portFun v)).mpr
      ⟨hPortInj v, by simp [deg]⟩)
  let edgeAt (v u : Fin numVerts) (j : Fin (inBundleW v u)) : Fin numIntEdges :=
    ((edgeSet v u).orderIsoOfFin rfl j).1
  have hedgeAt_mem : ∀ v u j, edgeAt v u j ∈ edgeSet v u := fun v u j =>
    ((edgeSet v u).orderIsoOfFin rfl j).2
  have hedgeAt_symm : ∀ (v u : Fin numVerts) (j : ℕ) (h1 : j < inBundleW v u) (h2 : j < inBundleW u v),
      edgeAt v u ⟨j, h1⟩ = edgeAt u v ⟨j, h2⟩ := by
    intro v u j h1 h2
    have hset : edgeSet v u = edgeSet u v := hedgeSet_symm v u
    dsimp only [edgeAt]
    have heq : ∀ (s₁ s₂ : Finset (Fin numIntEdges)) (hs : s₁ = s₂) (h1' : j < s₁.card) (h2' : j < s₂.card),
        (s₁.orderIsoOfFin rfl ⟨j, h1'⟩).1 = (s₂.orderIsoOfFin rfl ⟨j, h2'⟩).1 := by
      rintro s₁ _ rfl _ _; rfl
    exact heq (edgeSet v u) (edgeSet u v) hset h1 h2
  -- Bijection between `Σ u, Fin (inBundleW v u)` and incident edges `{ e // ep1 e = v ∨ ep2 e = v }`
  let incToEdge (v : Fin numVerts) :
      (Σ u : Fin numVerts, Fin (inBundleW v u)) → { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v } :=
    fun ⟨u, j⟩ =>
      ⟨edgeAt v u j, by
        have hm := hedgeAt_mem v u j
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2⟩
  let edgeToInc (v : Fin numVerts) :
      { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v } → (Σ u : Fin numVerts, Fin (inBundleW v u)) :=
    fun ⟨e, he⟩ =>
      let u : Fin numVerts := if ep1 e = v then ep2 e else ep1 e
      have hmem : e ∈ edgeSet v u := by
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, u]
        by_cases h1 : ep1 e = v
        · rw [if_pos h1]; exact Or.inl ⟨h1, rfl⟩
        · rw [if_neg h1]; exact Or.inr ⟨rfl, he.resolve_left h1⟩
      ⟨u, ((edgeSet v u).orderIsoOfFin rfl).symm ⟨e, hmem⟩⟩
  let incEquiv (v : Fin numVerts) :
      (Σ u : Fin numVerts, Fin (inBundleW v u)) ≃ { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v } :=
    { toFun := incToEdge v
      invFun := edgeToInc v
      left_inv := fun ⟨u, j⟩ => by
        dsimp only [incToEdge, edgeToInc]
        have hm := hedgeAt_mem v u j
        simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have hu : (if ep1 (edgeAt v u j) = v then ep2 (edgeAt v u j) else ep1 (edgeAt v u j)) = u := by
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [if_pos h1]; exact h2
          · rw [if_neg (fun h => hNoLoop _ (h.trans h2.symm))]; exact h1
        refine Sigma.ext hu ?_
        have hheq : ∀ (u' : Fin numVerts) (hu' : u' = u) (hm' : edgeAt v u j ∈ edgeSet v u'),
            HEq (((edgeSet v u').orderIsoOfFin rfl).symm ⟨edgeAt v u j, hm'⟩) j := by
          intro u' hu' hm'; subst hu'
          exact heq_of_eq (by
            have : (⟨edgeAt v u' j, hm'⟩ : edgeSet v u') = (edgeSet v u').orderIsoOfFin rfl j :=
              Subtype.ext rfl
            rw [this]; exact ((edgeSet v u').orderIsoOfFin rfl).symm_apply_apply j)
        exact hheq _ hu _
      right_inv := fun ⟨e, he⟩ => by
        apply Subtype.ext
        dsimp only [incToEdge, edgeToInc, edgeAt]
        exact congrArg Subtype.val (((edgeSet v _).orderIsoOfFin rfl).apply_symm_apply _) }
  let portEdge (v : Fin numVerts) :
      Fin (deg v) ≃ Fin (extDeg v) ⊕ { e : Fin numIntEdges // ep1 e = v ∨ ep2 e = v } :=
    (portSplit v).symm.trans (Equiv.sumCongr (Equiv.refl _) (incEquiv v))
  let wire (v : Fin numVerts) (p : Fin (deg v)) : Fin numIntEdges ⊕ Fin nExt :=
    match portEdge v p with
    | Sum.inl q => Sum.inr (extWire v q)
    | Sum.inr ⟨e, _⟩ => Sum.inl e
  have hwire_ext : ∀ v q, wire v ((portEdge v).symm (Sum.inl q)) = Sum.inr (extWire v q) := by
    intro v q; dsimp only [wire]; rw [(portEdge v).apply_symm_apply]
  have hwire_int : ∀ v (e : Fin numIntEdges) (he : ep1 e = v ∨ ep2 e = v),
      wire v ((portEdge v).symm (Sum.inr ⟨e, he⟩)) = Sum.inl e := by
    intro v e he; dsimp only [wire]; rw [(portEdge v).apply_symm_apply]
  have hwire_split_inr : ∀ v u j, wire v (portSplit v (Sum.inr ⟨u, j⟩)) = Sum.inl (edgeAt v u j) := by
    intro v u j
    dsimp only [wire, portEdge]
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
  refine ⟨deg, wire, inBundleW, portEdge, ?_, ?_, ?_, hinBW_symm, hinBW_diag, hinBW_adj,
    fun _ => rfl, ?_, ?_, ?_, hwire_ext, hwire_int⟩
  · -- `hInt`: every `e` has at most 2 endpoints (`ep1 e` and `ep2 e`)
    intro e
    let vp1 : Σ v : Fin numVerts, Fin (deg v) := ⟨ep1 e, (portEdge (ep1 e)).symm (Sum.inr ⟨e, Or.inl rfl⟩)⟩
    let vp2 : Σ v : Fin numVerts, Fin (deg v) := ⟨ep2 e, (portEdge (ep2 e)).symm (Sum.inr ⟨e, Or.inr rfl⟩)⟩
    have hsub : (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e) ⊆
        {vp1, vp2} := by
      rintro ⟨v, p⟩ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      dsimp only [wire] at hv
      cases hpe : portEdge v p with
      | inl q => rw [hpe] at hv; cases hv
      | inr eh =>
        rw [hpe] at hv
        injection hv with heq
        obtain ⟨e', he'⟩ := eh
        dsimp only at heq; subst heq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases he' with rfl | rfl
        · left; refine Sigma.ext rfl (heq_of_eq ?_)
          exact (portEdge (ep1 e')).injective (by rw [hpe, (portEdge _).apply_symm_apply])
        · right; refine Sigma.ext rfl (heq_of_eq ?_)
          exact (portEdge (ep2 e')).injective (by rw [hpe, (portEdge _).apply_symm_apply])
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · -- `hIntPos`: every `e` has at least 1 endpoint (`ep1 e`)
    intro e
    let vp1 : Σ v : Fin numVerts, Fin (deg v) := ⟨ep1 e, (portEdge (ep1 e)).symm (Sum.inr ⟨e, Or.inl rfl⟩)⟩
    have hmem : vp1 ∈ Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) => wire vp.1 vp.2 = Sum.inl e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwire_int (ep1 e) e (Or.inl rfl)⟩
    exact Finset.card_pos.mpr ⟨vp1, hmem⟩
  · -- `hExt`: every `b` has at most 1 endpoint
    intro b
    refine Finset.card_le_one.mpr ?_
    rintro ⟨v₁, p₁⟩ h1 ⟨v₂, p₂⟩ h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    dsimp only [wire] at h1 h2
    cases hpe1 : portEdge v₁ p₁ with
    | inr _ => rw [hpe1] at h1; cases h1
    | inl q₁ =>
      cases hpe2 : portEdge v₂ p₂ with
      | inr _ => rw [hpe2] at h2; cases h2
      | inl q₂ =>
        rw [hpe1] at h1; rw [hpe2] at h2
        injection h1 with hb1; injection h2 with hb2
        have hq := hExtInj v₁ q₁ v₂ q₂ (hb1.trans hb2.symm)
        have hv : v₁ = v₂ := congrArg Sigma.fst hq
        subst hv
        have hq' : q₁ = q₂ := eq_of_heq (Sigma.ext_iff.mp hq).2
        subst hq'
        exact Sigma.ext rfl (heq_of_eq ((portEdge v₁).injective (hpe1.trans hpe2.symm)))
  · -- `p.1 < extDeg v ↔ ∃ b, wire v p = Sum.inr b`
    intro v p
    constructor
    · intro hlt
      have hpe : portEdge v p = Sum.inl ⟨p.1, hlt⟩ := by
        have hsp : portSplit v (Sum.inl ⟨p.1, hlt⟩) = p := Fin.ext rfl
        dsimp only [portEdge]; conv_lhs => rw [← hsp]
        rw [Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      refine ⟨extWire v ⟨p.1, hlt⟩, ?_⟩
      dsimp only [wire]; rw [hpe]
    · rintro ⟨b, hb⟩
      dsimp only [wire] at hb
      cases hpe : portEdge v p with
      | inr _ => rw [hpe] at hb; cases hb
      | inl q =>
        have hsp : (portSplit v).symm p = Sum.inl q := by
          dsimp only [portEdge] at hpe
          cases h' : (portSplit v).symm p with
          | inl q' =>
            rw [Equiv.trans_apply, h'] at hpe
            injection hpe with hqq
            exact congrArg Sum.inl hqq
          | inr _ => rw [Equiv.trans_apply, h'] at hpe; cases hpe
        have hp : p = portSplit v (Sum.inl q) := ((portSplit v).symm_apply_eq).mp hsp
        rw [hp]; exact q.2
  · -- Canonical bundling property
    intro v u j hj
    have hj' : j < inBundleW u v := by rw [hinBW_symm]; exact hj
    refine ⟨edgeAt v u ⟨j, hj⟩, portSplit v (Sum.inr ⟨u, ⟨j, hj⟩⟩),
      portSplit u (Sum.inr ⟨v, ⟨j, hj'⟩⟩), rfl, rfl, hwire_split_inr v u ⟨j, hj⟩, ?_⟩
    rw [hwire_split_inr u v ⟨j, hj'⟩, hedgeAt_symm v u j hj hj']
  · -- Adjacent hosts on shared internal wire
    intro v₁ p₁ v₂ p₂ e h1 h2
    have hmem : ∀ v p, wire v p = Sum.inl e → v = ep1 e ∨ v = ep2 e := by
      intro v p hp; dsimp only [wire] at hp
      cases hpe : portEdge v p with
      | inl _ => rw [hpe] at hp; cases hp
      | inr eh =>
        rw [hpe] at hp; injection hp with heq; subst heq
        exact eh.2.imp Eq.symm Eq.symm
    rcases hmem v₁ p₁ h1 with rfl | rfl <;> rcases hmem v₂ p₂ h2 with rfl | rfl
    · exact Or.inl rfl
    · exact hAdjEdge e
    · rcases hAdjEdge e with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [hSym]; exact h)
    · exact Or.inl rfl

/-! ### Helper 5.2: Binary heap and balanced mod-slice arithmetic -/

private lemma div_pow_two_log_eq_one {j : ℕ} (hj : 1 ≤ j) : j / 2 ^ Nat.log 2 j = 1 := by
  have h1 : 1 * 2 ^ Nat.log 2 j ≤ j := by
    rw [one_mul]; exact Nat.pow_log_le_self 2 (by omega)
  have h2 : j < (1 + 1) * 2 ^ Nat.log 2 j := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) j
    rw [pow_succ'] at this; exact this
  exact Nat.div_eq_of_lt_le h1 h2

private lemma div_pow_two_bounds {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ Nat.log 2 j) :
    1 ≤ j / 2 ^ k ∧ j / 2 ^ k ≤ j := by
  refine ⟨?_, Nat.div_le_self _ _⟩
  have h1 : 2 ^ k ≤ 2 ^ Nat.log 2 j := Nat.pow_le_pow_right (by omega) hk
  have h2 : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
  exact Nat.div_pos (le_trans h1 h2) (Nat.two_pow_pos k)

private lemma log_succ_le_clog {j D_rel : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 * D_rel) :
    Nat.log 2 j + 1 ≤ 1 + Nat.clog 2 D_rel := by
  have h1 : D_rel ≤ 2 ^ Nat.clog 2 D_rel := Nat.le_pow_clog (by omega : 1 < 2) D_rel
  have h2 : j < 2 ^ (1 + Nat.clog 2 D_rel) := by
    rw [pow_add, pow_one]; omega
  have h3 : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 (by omega)
  have hlt : Nat.log 2 j < 1 + Nat.clog 2 D_rel :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt h3 h2)
  omega

private lemma div_pow_two_same_level_inj {j k₁ k₂ ℓ : ℕ}
    (h1 : 2 ^ ℓ ≤ j / 2 ^ k₁ ∧ j / 2 ^ k₁ < 2 ^ (ℓ + 1))
    (h2 : 2 ^ ℓ ≤ j / 2 ^ k₂ ∧ j / 2 ^ k₂ < 2 ^ (ℓ + 1)) : k₁ = k₂ := by
  have hlo1 : 2 ^ (ℓ + k₁) ≤ j := by
    rw [pow_add]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos k₁)).mp h1.1
  have hhi1 : j < 2 ^ (ℓ + 1 + k₁) := by
    rw [pow_add]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k₁)).mp h1.2
  have hlo2 : 2 ^ (ℓ + k₂) ≤ j := by
    rw [pow_add]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos k₂)).mp h2.1
  have hhi2 : j < 2 ^ (ℓ + 1 + k₂) := by
    rw [pow_add]; exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k₂)).mp h2.2
  have hlt1 : ℓ + k₁ < ℓ + 1 + k₂ :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hlo1 hhi2)
  have hlt2 : ℓ + k₂ < ℓ + 1 + k₁ :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hlo2 hhi1)
  omega

private lemma div_pow_two_eq_inj {j k₁ k₂ : ℕ} (hpos : 1 ≤ j / 2 ^ k₁)
    (heq : j / 2 ^ k₁ = j / 2 ^ k₂) : k₁ = k₂ := by
  let ℓ := Nat.log 2 (j / 2 ^ k₁)
  have h1 : 2 ^ ℓ ≤ j / 2 ^ k₁ ∧ j / 2 ^ k₁ < 2 ^ (ℓ + 1) :=
    ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) _⟩
  exact div_pow_two_same_level_inj h1 (heq ▸ h1)

private lemma sum_sq_le_sq_sum {α : Type} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc f a ^ 2 + ∑ i ∈ s, f i ^ 2
        ≤ f a ^ 2 + (∑ i ∈ s, f i) ^ 2 := Nat.add_le_add_left ih _
      _ ≤ (f a + ∑ i ∈ s, f i) ^ 2 := by rw [add_sq]; omega

private lemma sum_div_le_div_sum {α : Type} (s : Finset α) (f : α → ℕ) (S : ℕ) (hS : 1 ≤ S) :
    (∑ i ∈ s, f i / S) ≤ (∑ i ∈ s, f i) / S := by
  refine (Nat.le_div_iff_mul_le (by omega : 0 < S)).mpr ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [mul_comm]; exact Nat.mul_div_le (f i) S

private lemma balanced_mod_sq_bound (W S : ℕ) (hS : 1 ≤ S) :
    let cnt (s : Fin S) : ℕ := (Finset.univ.filter fun t : Fin W => t.1 % S = s.1).card
    (∑ s : Fin S, cnt s) = W ∧
    (∑ s : Fin S, (2 * cnt s) ^ 2) ≤ (4 * W ^ 2) / S + 4 * W := by
  intro cnt
  have hcnt : ∀ s : Fin S, cnt s = W / S + if s.1 < W % S then 1 else 0 := by
    intro s
    have hW : W = S * (W / S) + W % S := (Nat.div_add_mod W S).symm
    let M := W / S + if s.1 < W % S then 1 else 0
    let fwd : Fin M → { t : Fin W // t.1 % S = s.1 } := fun q =>
      ⟨⟨S * q.1 + s.1, by
        have hq := q.2; have hs := s.2
        by_cases hlt : s.1 < W % S
        · simp only [M, if_pos hlt] at hq
          have : S * q.1 ≤ S * (W / S) := Nat.mul_le_mul_left S (by omega)
          omega
        · simp only [M, if_neg hlt] at hq
          have : S * (q.1 + 1) ≤ S * (W / S) := Nat.mul_le_mul_left S (by omega)
          rw [Nat.mul_add, mul_one] at this; omega⟩,
       by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]⟩
    let bwd : { t : Fin W // t.1 % S = s.1 } → Fin M := fun ⟨t, ht⟩ =>
      ⟨t.1 / S, by
        have ht_eq : t.1 = S * (t.1 / S) + s.1 := by rw [← ht]; exact (Nat.div_add_mod t.1 S).symm
        have ht_lt := t.2
        by_cases hlt : s.1 < W % S
        · simp only [M, if_pos hlt]
          by_contra hge; push Not at hge
          have : S * (W / S + 1) ≤ S * (t.1 / S) := Nat.mul_le_mul_left S hge
          have hrem : W % S < S := Nat.mod_lt W (by omega)
          rw [Nat.mul_add, mul_one] at this; omega
        · simp only [M, if_neg hlt]
          by_contra hge; push Not at hge
          have : S * (W / S) ≤ S * (t.1 / S) := Nat.mul_le_mul_left S hge
          omega⟩
    have he : Fin M ≃ { t : Fin W // t.1 % S = s.1 } :=
      { toFun := fwd, invFun := bwd
        left_inv := fun q => Fin.ext (by
          dsimp only [fwd, bwd]
          rw [Nat.mul_add_div (by omega : 0 < S), Nat.div_eq_of_lt s.2, add_zero])
        right_inv := fun ⟨t, ht⟩ => Subtype.ext (Fin.ext (by
          dsimp only [fwd, bwd]
          rw [← ht, Nat.div_add_mod])) }
    calc cnt s = Fintype.card { t : Fin W // t.1 % S = s.1 } := (Fintype.card_subtype _).symm
      _ = Fintype.card (Fin M) := (Fintype.card_congr he).symm
      _ = M := Fintype.card_fin M
  have hsum_cnt : (∑ s : Fin S, cnt s) = W := by
    have hr : (Finset.univ.filter fun s : Fin S => s.1 < W % S).card = W % S := by
      let emb : Fin (W % S) ↪ Fin S :=
        ⟨fun i => ⟨i.1, lt_trans i.2 (Nat.mod_lt W (by omega))⟩,
         fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hset : Finset.univ.filter (fun s : Fin S => s.1 < W % S) = Finset.univ.map emb := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hlt; exact ⟨⟨s.1, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.2
      rw [hset, Finset.card_map, Finset.card_fin]
    simp_rw [hcnt, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_boole, hr, Nat.cast_id]
    exact Nat.div_add_mod W S
  refine ⟨hsum_cnt, ?_⟩
  let q := W / S
  let r := W % S
  have hr_lt : r < S := Nat.mod_lt W (by omega)
  have hW_eq : S * q + r = W := Nat.div_add_mod W S
  have hcard_r : (Finset.univ.filter fun s : Fin S => s.1 < r).card = r := by
    let emb : Fin r ↪ Fin S :=
      ⟨fun i => ⟨i.1, lt_trans i.2 hr_lt⟩,
       fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hset : Finset.univ.filter (fun s : Fin S => s.1 < r) = Finset.univ.map emb := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hlt; exact ⟨⟨s.1, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [hset, Finset.card_map, Finset.card_fin]
  have hsum_sq : (∑ s : Fin S, (2 * cnt s) ^ 2) =
      4 * (S * q ^ 2 + 2 * q * r) + 4 * r := by
    have hterm : ∀ s : Fin S, (2 * cnt s) ^ 2 =
        4 * q ^ 2 + if s.1 < r then 8 * q + 4 else 0 := by
      intro s; rw [hcnt s]
      by_cases h : s.1 < r
      · rw [if_pos h, if_pos h]; dsimp only [q]; ring
      · rw [if_neg h, if_neg h]; dsimp only [q]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, hcard_r]
    ring
  rw [hsum_sq]
  have hdiv : 4 * (S * q ^ 2 + 2 * q * r) ≤ (4 * W ^ 2) / S := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < S)).mpr ?_
    rw [← hW_eq]; nlinarith
  have hrW : r ≤ W := by omega
  omega

/-! ### Helper 5.3: Binary relay-tree degree-`≤ 4` reduction & canonical bundling -/

private abbrev RelPort {H E : ℕ} (src dst : Fin E → Fin H) (isKeep : Fin E → Bool) (v : Fin H) :=
  { e : Fin E // isKeep e = false ∧ src e = v } ⊕ { e : Fin E // isKeep e = false ∧ dst e = v }

private def relEdge {H E : ℕ} {src dst : Fin E → Fin H} {isKeep : Fin E → Bool} {v : Fin H} :
    RelPort src dst isKeep v → Fin E
  | Sum.inl ⟨e, _⟩ => e
  | Sum.inr ⟨e, _⟩ => e

private lemma relNotKeep {H E : ℕ} {src dst : Fin E → Fin H} {isKeep : Fin E → Bool} {v : Fin H}
    (p : RelPort src dst isKeep v) : isKeep (relEdge p) = false := by
  rcases p with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact h

/-- Bundled host & edge configuration for binary relay-tree degree reduction. -/
private structure RelayData where
  H : ℕ
  E : ℕ
  D_rel : ℕ
  hD_rel : 1 ≤ D_rel
  src : Fin E → Fin H
  dst : Fin E → Fin H
  width : Fin E → ℕ
  isKeep : Fin E → Bool
  hKeepSimple : ∀ e, isKeep e = true → src e ≠ dst e
  hKeepDeg : ∀ v : Fin H,
    (Finset.univ.filter fun e => isKeep e = true ∧ (src e = v ∨ dst e = v)).card ≤ 3
  hRelDeg : ∀ v : Fin H,
    (Finset.univ.filter fun e => isKeep e = false ∧ src e = v).card +
    (Finset.univ.filter fun e => isKeep e = false ∧ dst e = v).card ≤ D_rel

namespace RelayData

private abbrev RP (R : RelayData) (v : Fin R.H) := RelPort R.src R.dst R.isKeep v

private noncomputable def d_rel (R : RelayData) (v : Fin R.H) : ℕ := Fintype.card (R.RP v)

private lemma d_rel_le (R : RelayData) (v : Fin R.H) : R.d_rel v ≤ R.D_rel := by
  have hc : R.d_rel v =
      (Finset.univ.filter fun e => R.isKeep e = false ∧ R.src e = v).card +
      (Finset.univ.filter fun e => R.isKeep e = false ∧ R.dst e = v).card := by
    dsimp only [d_rel, RP, RelPort]
    rw [Fintype.card_sum, Fintype.card_subtype, Fintype.card_subtype]
  rw [hc]; exact R.hRelDeg v

private noncomputable def eRel (R : RelayData) (v : Fin R.H) : R.RP v ≃ Fin (R.d_rel v) :=
  Fintype.equivFin (R.RP v)

private noncomputable def treeSz (R : RelayData) (v : Fin R.H) : ℕ :=
  if R.d_rel v = 0 then 0 else 2 * R.d_rel v - 1

private lemma treeSz_le (R : RelayData) (v : Fin R.H) : R.treeSz v ≤ 2 * R.D_rel := by
  have := R.d_rel_le v; dsimp only [treeSz]; split_ifs <;> omega

private noncomputable def leafOf (R : RelayData) (v : Fin R.H) (p : R.RP v) : ℕ :=
  R.d_rel v + (R.eRel v p).1

private lemma leaf_ge (R : RelayData) (v : Fin R.H) (p : R.RP v) : R.d_rel v ≤ R.leafOf v p :=
  Nat.le_add_right _ _

private lemma leaf_pos (R : RelayData) (v : Fin R.H) (p : R.RP v) : 1 ≤ R.leafOf v p := by
  have hpos : 0 < R.d_rel v := Fintype.card_pos_iff.mpr ⟨p⟩
  have := R.leaf_ge v p; omega

private lemma leaf_le (R : RelayData) (v : Fin R.H) (p : R.RP v) : R.leafOf v p ≤ R.treeSz v := by
  have hpos : 0 < R.d_rel v := Fintype.card_pos_iff.mpr ⟨p⟩
  have hlt := (R.eRel v p).2
  dsimp only [treeSz, leafOf]; rw [if_neg (by omega)]; omega

private lemma leaf_lt_two_D (R : RelayData) (v : Fin R.H) (p : R.RP v) : R.leafOf v p < 2 * R.D_rel := by
  have hpos : 0 < R.d_rel v := Fintype.card_pos_iff.mpr ⟨p⟩
  have h1 := R.leaf_le v p; have h2 := R.d_rel_le v
  dsimp only [treeSz] at h1; rw [if_neg (by omega)] at h1; omega

private lemma leaf_inj (R : RelayData) (v : Fin R.H) {p₁ p₂ : R.RP v}
    (h : R.leafOf v p₁ = R.leafOf v p₂) : p₁ = p₂ :=
  (R.eRel v).injective (Fin.ext (by dsimp only [leafOf] at h; omega))

private abbrev HostT (R : RelayData) := Fin R.H ⊕ Σ v : Fin R.H, Fin (R.treeSz v)

private noncomputable def numHost (R : RelayData) : ℕ := Fintype.card R.HostT

private noncomputable def eHost (R : RelayData) : R.HostT ≃ Fin R.numHost :=
  Fintype.equivFin R.HostT

private noncomputable def origHost (R : RelayData) : Fin R.H ↪ Fin R.numHost :=
  ⟨fun v => R.eHost (Sum.inl v), fun _ _ h => by have := R.eHost.injective h; injection this⟩

private lemma origHost_apply (R : RelayData) (v : Fin R.H) :
    R.origHost v = R.eHost (Sum.inl v) := rfl

private noncomputable def relayRoot (R : RelayData) (h : Fin R.numHost) : Fin R.H :=
  match R.eHost.symm h with
  | Sum.inl v => v
  | Sum.inr ⟨v, _⟩ => v

private def relWidth (R : RelayData) (v : Fin R.H) : ℕ :=
  (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.src e = v), R.width e) +
  (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ R.dst e = v), R.width e)

private def keepWidth (R : RelayData) (v : Fin R.H) : ℕ :=
  (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.src e = v), R.width e) +
  (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ R.dst e = v), R.width e)

private def L_t (R : RelayData) : ℕ := 1 + Nat.clog 2 R.D_rel

private def isCross (R : RelayData) (v₁ : Fin R.H) (i₁ : Fin (R.treeSz v₁))
    (v₂ : Fin R.H) (i₂ : Fin (R.treeSz v₂)) : Prop :=
  ∃ (e : Fin R.E) (hnk : R.isKeep e = false),
    (∃ (hs : R.src e = v₁) (hd : R.dst e = v₂),
      i₁.1 + 1 = R.leafOf v₁ (Sum.inl ⟨e, hnk, hs⟩) ∧
      i₂.1 + 1 = R.leafOf v₂ (Sum.inr ⟨e, hnk, hd⟩)) ∨
    (∃ (hs : R.src e = v₂) (hd : R.dst e = v₁),
      i₂.1 + 1 = R.leafOf v₂ (Sum.inl ⟨e, hnk, hs⟩) ∧
      i₁.1 + 1 = R.leafOf v₁ (Sum.inr ⟨e, hnk, hd⟩))

private noncomputable def adjH (R : RelayData) : R.HostT → R.HostT → Bool
  | Sum.inl u, Sum.inl v =>
      decide (∃ e : Fin R.E, R.isKeep e = true ∧
        ((R.src e = u ∧ R.dst e = v) ∨ (R.src e = v ∧ R.dst e = u)))
  | Sum.inl u, Sum.inr ⟨v, i⟩ => decide (u = v ∧ i.1 = 0)
  | Sum.inr ⟨u, i⟩, Sum.inl v => decide (v = u ∧ i.1 = 0)
  | Sum.inr ⟨v₁, i₁⟩, Sum.inr ⟨v₂, i₂⟩ =>
      decide ((v₁ = v₂ ∧ ((i₁.1 + 1) / 2 = i₂.1 + 1 ∨ (i₂.1 + 1) / 2 = i₁.1 + 1)) ∨
        R.isCross v₁ i₁ v₂ i₂)

private noncomputable def adj (R : RelayData) (h₁ h₂ : Fin R.numHost) : Bool :=
  R.adjH (R.eHost.symm h₁) (R.eHost.symm h₂)

private noncomputable def crossPartnerOf (R : RelayData) {v : Fin R.H} : R.RP v → R.HostT
  | Sum.inl ⟨e, hnk, _⟩ =>
      let p' : R.RP (R.dst e) := Sum.inr ⟨e, hnk, rfl⟩
      Sum.inr ⟨R.dst e, ⟨R.leafOf (R.dst e) p' - 1, by
        have := R.leaf_pos (R.dst e) p'; have := R.leaf_le (R.dst e) p'; omega⟩⟩
  | Sum.inr ⟨e, hnk, _⟩ =>
      let p' : R.RP (R.src e) := Sum.inl ⟨e, hnk, rfl⟩
      Sum.inr ⟨R.src e, ⟨R.leafOf (R.src e) p' - 1, by
        have := R.leaf_pos (R.src e) p'; have := R.leaf_le (R.src e) p'; omega⟩⟩

/-- Lemma A: Host graph size, symmetry, irreflexivity, and degree `≤ 4`. -/
private lemma host_props (R : RelayData) :
    R.numHost ≤ R.H * (1 + 2 * R.D_rel) ∧
    (∀ h₁ h₂, R.adj h₁ h₂ = R.adj h₂ h₁) ∧
    (∀ h₁, R.adj h₁ h₁ = false) ∧
    (∀ h₁, (Finset.univ.filter fun h₂ => R.adj h₁ h₂ = true).card ≤ 4) ∧
    (∀ v : Fin R.H, R.relayRoot (R.origHost v) = v) := by
  have hnum : R.numHost ≤ R.H * (1 + 2 * R.D_rel) := by
    have hc : R.numHost = R.H + ∑ v : Fin R.H, R.treeSz v := by
      dsimp only [numHost, HostT]; rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
      congr 1; exact Finset.sum_congr rfl fun v _ => Fintype.card_fin (R.treeSz v)
    have hsum : (∑ v : Fin R.H, R.treeSz v) ≤ R.H * (2 * R.D_rel) := by
      calc (∑ v : Fin R.H, R.treeSz v) ≤ ∑ _v : Fin R.H, (2 * R.D_rel) :=
            Finset.sum_le_sum fun v _ => R.treeSz_le v
        _ = R.H * (2 * R.D_rel) := by simp [Finset.sum_const, smul_eq_mul]
    rw [hc, Nat.mul_add, mul_one]; omega
  have hSymH : ∀ a b : R.HostT, R.adjH a b = R.adjH b a := by
    intro a b
    rcases a with u | ⟨v₁, i₁⟩ <;> rcases b with v | ⟨v₂, i₂⟩
    · dsimp only [adjH]; congr 1; apply propext
      constructor <;> (rintro ⟨e, hk, h | h⟩; exact ⟨e, hk, Or.inr h⟩; exact ⟨e, hk, Or.inl h⟩)
    · rfl
    · rfl
    · dsimp only [adjH]; congr 1; apply propext
      have hcr : R.isCross v₁ i₁ v₂ i₂ ↔ R.isCross v₂ i₂ v₁ i₁ := by
        constructor <;> (rintro ⟨e, hnk, h | h⟩; exact ⟨e, hnk, Or.inr h⟩; exact ⟨e, hnk, Or.inl h⟩)
      constructor
      · rintro (⟨rfl, h | h⟩ | h)
        · exact Or.inl ⟨rfl, Or.inr h⟩
        · exact Or.inl ⟨rfl, Or.inl h⟩
        · exact Or.inr (hcr.mp h)
      · rintro (⟨rfl, h | h⟩ | h)
        · exact Or.inl ⟨rfl, Or.inr h⟩
        · exact Or.inl ⟨rfl, Or.inl h⟩
        · exact Or.inr (hcr.mpr h)
  have hIrrH : ∀ a : R.HostT, R.adjH a a = false := by
    intro a
    rcases a with u | ⟨v, i⟩
    · dsimp only [adjH]; rw [decide_eq_false_iff_not]
      rintro ⟨e, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact R.hKeepSimple e hk (h1.trans h2.symm)
    · dsimp only [adjH]; rw [decide_eq_false_iff_not]
      rintro (⟨_, h | h⟩ | ⟨e, hnk, ⟨hs, hd, h1, h2⟩ | ⟨hs, hd, h1, h2⟩⟩)
      · omega
      · omega
      · exact Sum.inl_ne_inr (R.leaf_inj v (h1.symm.trans h2))
      · exact Sum.inl_ne_inr (R.leaf_inj v (h1.symm.trans h2))
  have hDegH : ∀ a : R.HostT, (Finset.univ.filter fun b : R.HostT => R.adjH a b = true).card ≤ 4 := by
    intro a
    rcases a with v | ⟨v, i⟩
    · let keepNbrs : Finset R.HostT :=
        (Finset.univ.filter fun e : Fin R.E => R.isKeep e = true ∧ (R.src e = v ∨ R.dst e = v)).image
          fun e => Sum.inl (if R.src e = v then R.dst e else R.src e)
      let rootSet : Finset R.HostT :=
        if hpos : 0 < R.treeSz v then {Sum.inr ⟨v, ⟨0, hpos⟩⟩} else ∅
      have hsub : (Finset.univ.filter fun b : R.HostT => R.adjH (Sum.inl v) b = true) ⊆
          keepNbrs ∪ rootSet := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [Finset.mem_union]
        rcases b with u | ⟨v', i'⟩
        · left; simp only [adjH, decide_eq_true_eq] at hb
          rcases hb with ⟨e, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · rw [Finset.mem_image]
            refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, Or.inl h1⟩, ?_⟩
            rw [if_pos h1, h2]
          · rw [Finset.mem_image]
            refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, Or.inr h2⟩, ?_⟩
            rw [if_neg (fun hs => R.hKeepSimple e hk (hs.trans h2.symm)), h1]
        · right; simp only [adjH, decide_eq_true_eq] at hb
          rcases hb with ⟨rfl, hi0⟩
          have hpos : 0 < R.treeSz v := lt_of_le_of_lt (Nat.zero_le _) i'.2
          simp only [rootSet, dif_pos hpos, Finset.mem_singleton]
          have hi_eq : i' = ⟨0, hpos⟩ := Fin.ext hi0
          rw [hi_eq]
      have hkCard : keepNbrs.card ≤ 3 := (Finset.card_image_le).trans (R.hKeepDeg v)
      have hrCard : rootSet.card ≤ 1 := by dsimp only [rootSet]; split_ifs <;> simp
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    · have hts_pos : 0 < R.treeSz v := lt_of_le_of_lt (Nat.zero_le _) i.2
      have hd_pos : 0 < R.d_rel v := by
        by_contra h0; push Not at h0
        have : R.treeSz v = 0 := by dsimp [treeSz]; rw [if_pos (by omega)]
        omega
      have hts_eq : R.treeSz v = 2 * R.d_rel v - 1 := by dsimp [treeSz]; rw [if_neg (by omega)]
      let par : R.HostT :=
        if hi0 : i.1 = 0 then Sum.inl v
        else Sum.inr ⟨v, ⟨(i.1 + 1) / 2 - 1, by have := i.2; omega⟩⟩
      by_cases hLeaf : R.d_rel v ≤ i.1 + 1
      · let p : R.RP v := (R.eRel v).symm ⟨i.1 + 1 - R.d_rel v, by have := i.2; omega⟩
        have hp_leaf : R.leafOf v p = i.1 + 1 := by
          dsimp only [leafOf, p]; rw [(R.eRel v).apply_symm_apply]; dsimp only; omega
        have hsub : (Finset.univ.filter fun b : R.HostT => R.adjH (Sum.inr ⟨v, i⟩) b = true) ⊆
            {par, R.crossPartnerOf p} := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases b with u | ⟨v₂, i₂⟩
          · left; simp only [adjH, decide_eq_true_eq] at hb
            rcases hb with ⟨rfl, hi0⟩
            dsimp only [par]; rw [dif_pos hi0]
          · simp only [adjH, decide_eq_true_eq] at hb
            rcases hb with ⟨rfl, hup | hdn⟩ | ⟨e, hnk, ⟨hs, hd, h1, h2⟩ | ⟨hs, hd, h1, h2⟩⟩
            · left
              have hi0 : i.1 ≠ 0 := by omega
              dsimp only [par]; rw [dif_neg hi0]
              have heq : i₂ = ⟨(i.1 + 1) / 2 - 1, by have := i.2; omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]
            · exfalso; have := i₂.2; omega
            · right
              have hp_eq : p = Sum.inl ⟨e, hnk, hs⟩ := R.leaf_inj v (hp_leaf.trans h1)
              subst hd; rw [hp_eq]; dsimp only [crossPartnerOf]
              have heq : i₂ = ⟨R.leafOf (R.dst e) (Sum.inr ⟨e, hnk, rfl⟩) - 1, by
                  have := R.leaf_pos (R.dst e) (Sum.inr ⟨e, hnk, rfl⟩)
                  have := R.leaf_le (R.dst e) (Sum.inr ⟨e, hnk, rfl⟩); omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq]
            · right
              have hp_eq : p = Sum.inr ⟨e, hnk, hd⟩ := R.leaf_inj v (hp_leaf.trans h2)
              subst hs; rw [hp_eq]; dsimp only [crossPartnerOf]
              have heq : i₂ = ⟨R.leafOf (R.src e) (Sum.inl ⟨e, hnk, rfl⟩) - 1, by
                  have := R.leaf_pos (R.src e) (Sum.inl ⟨e, hnk, rfl⟩)
                  have := R.leaf_le (R.src e) (Sum.inl ⟨e, hnk, rfl⟩); omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq]
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))
      · let chL : R.HostT := Sum.inr ⟨v, ⟨2 * (i.1 + 1) - 1, by omega⟩⟩
        let chR : R.HostT := Sum.inr ⟨v, ⟨2 * (i.1 + 1), by omega⟩⟩
        have hsub : (Finset.univ.filter fun b : R.HostT => R.adjH (Sum.inr ⟨v, i⟩) b = true) ⊆
            {par, chL, chR} := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases b with u | ⟨v₂, i₂⟩
          · left; simp only [adjH, decide_eq_true_eq] at hb
            rcases hb with ⟨rfl, hi0⟩
            dsimp only [par]; rw [dif_pos hi0]
          · simp only [adjH, decide_eq_true_eq] at hb
            rcases hb with ⟨rfl, hup | hdn⟩ | ⟨e, hnk, ⟨hs, hd, h1, _⟩ | ⟨hs, hd, _, h2⟩⟩
            · left
              have hi0 : i.1 ≠ 0 := by omega
              dsimp only [par]; rw [dif_neg hi0]
              have heq : i₂ = ⟨(i.1 + 1) / 2 - 1, by have := i.2; omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]
            · right
              have hcases : i₂.1 + 1 = 2 * (i.1 + 1) ∨ i₂.1 + 1 = 2 * (i.1 + 1) + 1 := by omega
              rcases hcases with hL | hR
              · left
                have heq : i₂ = ⟨2 * (i.1 + 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq]
              · right
                have heq : i₂ = ⟨2 * (i.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                rw [heq]
            · exfalso; have := R.leaf_ge v (Sum.inl ⟨e, hnk, hs⟩); omega
            · exfalso; have := R.leaf_ge v (Sum.inr ⟨e, hnk, hd⟩); omega
        have hcard3 : ({par, chL, chR} : Finset R.HostT).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        exact (Finset.card_le_card hsub).trans (hcard3.trans (by omega))
  refine ⟨hnum, fun _ _ => hSymH _ _, fun _ => hIrrH _, fun h₁ => ?_, fun v => ?_⟩
  · have hcard : (Finset.univ.filter fun h₂ : Fin R.numHost => R.adj h₁ h₂ = true).card =
        (Finset.univ.filter fun b : R.HostT => R.adjH (R.eHost.symm h₁) b = true).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun ⟨h₂, hh₂⟩ => ⟨R.eHost.symm h₂, hh₂⟩
          invFun := fun ⟨b, hb⟩ => ⟨R.eHost b, by simpa [adj] using hb⟩
          left_inv := fun ⟨h₂, _⟩ => Subtype.ext (R.eHost.apply_symm_apply h₂)
          right_inv := fun ⟨b, _⟩ => Subtype.ext (R.eHost.symm_apply_apply b) }
    rw [hcard]; exact hDegH _
  · dsimp only [relayRoot]; rw [origHost_apply, R.eHost.symm_apply_apply]

/-! #### Vertices, mod-slices, and 3-constructor internal edges on `RelayData` -/

private abbrev VertT (R : RelayData) (S_split : ℕ) :=
  Fin R.H ⊕ Σ v : Fin R.H, Fin (R.treeSz v) × Fin S_split

private noncomputable def numVerts (R : RelayData) (S_split : ℕ) : ℕ :=
  Fintype.card (R.VertT S_split)

private noncomputable def eVert (R : RelayData) (S_split : ℕ) :
    R.VertT S_split ≃ Fin (R.numVerts S_split) :=
  Fintype.equivFin (R.VertT S_split)

private noncomputable def origVert (R : RelayData) (S_split : ℕ) :
    Fin R.H ↪ Fin (R.numVerts S_split) :=
  ⟨fun v => R.eVert S_split (Sum.inl v),
   fun _ _ h => by have := (R.eVert S_split).injective h; injection this⟩

private lemma origVert_apply (R : RelayData) (S_split : ℕ) (v : Fin R.H) :
    R.origVert S_split v = R.eVert S_split (Sum.inl v) := rfl

private abbrev WNode (R : RelayData) (v : Fin R.H) (i : Fin (R.treeSz v)) :=
  { pbk : Σ p : R.RP v, Fin (R.width (relEdge p)) × Fin (Nat.log 2 (R.leafOf v p) + 1) //
    R.leafOf v pbk.1 / 2 ^ pbk.2.2.1 = i.1 + 1 }

private noncomputable def subW (R : RelayData) (v : Fin R.H) (i : Fin (R.treeSz v)) : ℕ :=
  Fintype.card (R.WNode v i)

private noncomputable def eW (R : RelayData) (v : Fin R.H) (i : Fin (R.treeSz v)) :
    R.WNode v i ≃ Fin (R.subW v i) :=
  Fintype.equivFin (R.WNode v i)

private abbrev WAssigned (R : RelayData) (S_split : ℕ) (v : Fin R.H)
    (i : Fin (R.treeSz v)) (s : Fin S_split) :=
  { x : R.WNode v i // (R.eW v i x).1 % S_split = s.1 }

private noncomputable def sliceOf (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    (v : Fin R.H) (p : R.RP v) (b : Fin (R.width (relEdge p)))
    (k : Fin (Nat.log 2 (R.leafOf v p) + 1)) : Fin S_split :=
  let cur := R.leafOf v p / 2 ^ k.1
  have hbd := div_pow_two_bounds (R.leaf_pos v p) (Nat.lt_succ_iff.mp k.2)
  have hle := R.leaf_le v p
  let i : Fin (R.treeSz v) := ⟨cur - 1, by omega⟩
  let x : R.WNode v i := ⟨⟨p, b, k⟩, by dsimp [i, cur]; omega⟩
  ⟨(R.eW v i x).1 % S_split, Nat.mod_lt _ (by omega)⟩

private noncomputable def relayVertAt (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    (v : Fin R.H) (p : R.RP v) (b : Fin (R.width (relEdge p)))
    (k : Fin (Nat.log 2 (R.leafOf v p) + 1)) : Fin (R.numVerts S_split) :=
  let cur := R.leafOf v p / 2 ^ k.1
  have hbd := div_pow_two_bounds (R.leaf_pos v p) (Nat.lt_succ_iff.mp k.2)
  have hle := R.leaf_le v p
  R.eVert S_split (Sum.inr ⟨v, ⟨cur - 1, by omega⟩, R.sliceOf S_split hS v p b k⟩)

private abbrev EdgeT (R : RelayData) :=
  (Σ' (e : Fin R.E) (_ : R.isKeep e = true), Fin (R.width e)) ⊕
  (Σ' (e : Fin R.E) (_ : R.isKeep e = false), Fin (R.width e)) ⊕
  (Σ (v : Fin R.H) (p : R.RP v), Fin (R.width (relEdge p)) × Fin (Nat.log 2 (R.leafOf v p) + 1))

private noncomputable def numIntEdges (R : RelayData) : ℕ := Fintype.card R.EdgeT

private noncomputable def eEdge (R : RelayData) : R.EdgeT ≃ Fin R.numIntEdges :=
  Fintype.equivFin R.EdgeT

private noncomputable def ep1T (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split) :
    R.EdgeT → Fin (R.numVerts S_split)
  | Sum.inl ⟨e, _, _⟩ => R.origVert S_split (R.src e)
  | Sum.inr (Sum.inl ⟨e, hnk, b⟩) =>
      R.relayVertAt S_split hS (R.src e) (Sum.inl ⟨e, hnk, rfl⟩) b ⟨0, Nat.succ_pos _⟩
  | Sum.inr (Sum.inr ⟨v, p, b, k⟩) => R.relayVertAt S_split hS v p b k

private noncomputable def ep2T (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split) :
    R.EdgeT → Fin (R.numVerts S_split)
  | Sum.inl ⟨e, _, _⟩ => R.origVert S_split (R.dst e)
  | Sum.inr (Sum.inl ⟨e, hnk, b⟩) =>
      R.relayVertAt S_split hS (R.dst e) (Sum.inr ⟨e, hnk, rfl⟩) b ⟨0, Nat.succ_pos _⟩
  | Sum.inr (Sum.inr ⟨v, p, b, k⟩) =>
      if hk : k.1 = Nat.log 2 (R.leafOf v p) then R.origVert S_split v
      else R.relayVertAt S_split hS v p b ⟨k.1 + 1, by have := k.2; omega⟩

private noncomputable def ep1 (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    (e : Fin R.numIntEdges) : Fin (R.numVerts S_split) :=
  R.ep1T S_split hS (R.eEdge.symm e)

private noncomputable def ep2 (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    (e : Fin R.numIntEdges) : Fin (R.numVerts S_split) :=
  R.ep2T S_split hS (R.eEdge.symm e)

private noncomputable def hostOf (R : RelayData) (S_split : ℕ)
    (v : Fin (R.numVerts S_split)) : Fin R.numHost :=
  match (R.eVert S_split).symm v with
  | Sum.inl u => R.origHost u
  | Sum.inr ⟨u, i, _⟩ => R.eHost (Sum.inr ⟨u, i⟩)

private noncomputable def locIdx (R : RelayData) (S_split locCap : ℕ) (hS : 1 ≤ S_split)
    (hLoc : S_split ≤ locCap) (v : Fin (R.numVerts S_split)) : Fin locCap :=
  match (R.eVert S_split).symm v with
  | Sum.inl _ => ⟨0, by omega⟩
  | Sum.inr ⟨_, _, s⟩ => ⟨s.1, lt_of_lt_of_le s.2 hLoc⟩

private noncomputable def upEdgeOf (R : RelayData) {S_split : ℕ} {v : Fin R.H}
    {i : Fin (R.treeSz v)} {s : Fin S_split} (w : R.WAssigned S_split v i s) :
    Fin R.numIntEdges :=
  R.eEdge (Sum.inr (Sum.inr ⟨v, w.1.1.1, w.1.1.2.1, w.1.1.2.2⟩))

private noncomputable def dnEdgeOf (R : RelayData) {S_split : ℕ} {v : Fin R.H}
    {i : Fin (R.treeSz v)} {s : Fin S_split} (w : R.WAssigned S_split v i s) :
    Fin R.numIntEdges :=
  if hk0 : w.1.1.2.2.1 = 0 then
    R.eEdge (Sum.inr (Sum.inl ⟨relEdge w.1.1.1, relNotKeep w.1.1.1, w.1.1.2.1⟩))
  else
    R.eEdge (Sum.inr (Sum.inr ⟨v, w.1.1.1, w.1.1.2.1,
      ⟨w.1.1.2.2.1 - 1, by have := w.1.1.2.2.2; omega⟩⟩))

private lemma hostOf_orig (R : RelayData) (S_split : ℕ) (u : Fin R.H) :
    R.hostOf S_split (R.origVert S_split u) = R.origHost u := by
  dsimp only [hostOf]; rw [origVert_apply, (R.eVert S_split).symm_apply_apply]

private lemma hostOf_relayAt (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    (v : Fin R.H) (p : R.RP v) (b : Fin (R.width (relEdge p)))
    (k : Fin (Nat.log 2 (R.leafOf v p) + 1)) :
    R.hostOf S_split (R.relayVertAt S_split hS v p b k) =
      R.eHost (Sum.inr ⟨v, ⟨R.leafOf v p / 2 ^ k.1 - 1, by
        have := div_pow_two_bounds (R.leaf_pos v p) (Nat.lt_succ_iff.mp k.2)
        have := R.leaf_le v p; omega⟩⟩) := by
  dsimp only [hostOf, relayVertAt]; rw [(R.eVert S_split).symm_apply_apply]

/-- Lemma B: Edge adjacency, looplessness, `subW` linear/quadratic bounds, and width sums. -/
private lemma subW_bounds (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split) :
    (∀ e : Fin R.numIntEdges,
      R.adj (R.hostOf S_split (R.ep1 S_split hS e)) (R.hostOf S_split (R.ep2 S_split hS e)) = true) ∧
    (∀ e : Fin R.numIntEdges, R.ep1 S_split hS e ≠ R.ep2 S_split hS e) ∧
    (∀ v i, R.subW v i ≤ R.relWidth v) ∧
    (∀ v, (∑ i : Fin (R.treeSz v), R.subW v i) ≤ R.L_t * R.relWidth v) ∧
    (∀ v, (∑ i : Fin (R.treeSz v), (R.subW v i) ^ 2) ≤ R.L_t * (R.relWidth v) ^ 2) ∧
    ((∑ v : Fin R.H, R.relWidth v) =
      2 * ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), R.width e) ∧
    ((∑ v : Fin R.H, R.keepWidth v) =
      2 * ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true), R.width e) := by
  have hAdjT : ∀ e : R.EdgeT,
      R.adj (R.hostOf S_split (R.ep1T S_split hS e)) (R.hostOf S_split (R.ep2T S_split hS e)) = true := by
    intro e
    rcases e with ⟨e, hk, b⟩ | ⟨e, hnk, b⟩ | ⟨v, p, b, k⟩
    · dsimp only [ep1T, ep2T, adj]
      rw [R.hostOf_orig, R.hostOf_orig, R.origHost_apply, R.origHost_apply,
        R.eHost.symm_apply_apply, R.eHost.symm_apply_apply]
      simp only [adjH, decide_eq_true_eq]; exact ⟨e, hk, Or.inl ⟨rfl, rfl⟩⟩
    · dsimp only [ep1T, ep2T, adj]
      let p1 : R.RP (R.src e) := Sum.inl ⟨e, hnk, rfl⟩
      let p2 : R.RP (R.dst e) := Sum.inr ⟨e, hnk, rfl⟩
      have h1 := R.hostOf_relayAt S_split hS (R.src e) p1 b ⟨0, Nat.succ_pos _⟩
      have h2 := R.hostOf_relayAt S_split hS (R.dst e) p2 b ⟨0, Nat.succ_pos _⟩
      rw [h1, h2, R.eHost.symm_apply_apply, R.eHost.symm_apply_apply]
      simp only [adjH, decide_eq_true_eq]; right
      refine ⟨e, hnk, Or.inl ⟨rfl, rfl, ?_, ?_⟩⟩
      · have := R.leaf_pos (R.src e) p1; dsimp only [p1] at this ⊢; simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
      · have := R.leaf_pos (R.dst e) p2; dsimp only [p2] at this ⊢; simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
    · dsimp only [ep1T, ep2T, adj]
      by_cases hk : k.1 = Nat.log 2 (R.leafOf v p)
      · rw [dif_pos hk, R.hostOf_relayAt, R.hostOf_orig, R.origHost_apply,
          R.eHost.symm_apply_apply, R.eHost.symm_apply_apply]
        simp only [adjH, decide_eq_true_eq]
        refine ⟨trivial, ?_⟩
        rw [hk, div_pow_two_log_eq_one (R.leaf_pos v p)]
      · rw [dif_neg hk, R.hostOf_relayAt, R.hostOf_relayAt,
          R.eHost.symm_apply_apply, R.eHost.symm_apply_apply]
        simp only [adjH, decide_eq_true_eq]; left; refine ⟨trivial, Or.inl ?_⟩
        have hbd1 := div_pow_two_bounds (R.leaf_pos v p) (Nat.lt_succ_iff.mp k.2)
        have hbd2 := div_pow_two_bounds (R.leaf_pos v p) (by have := k.2; omega : k.1 + 1 ≤ Nat.log 2 (R.leafOf v p))
        have hdiv : (R.leafOf v p / 2 ^ k.1) / 2 = R.leafOf v p / 2 ^ (k.1 + 1) := by
          rw [Nat.div_div_eq_div_mul, pow_succ]
        omega
  have hAdj : ∀ e : Fin R.numIntEdges,
      R.adj (R.hostOf S_split (R.ep1 S_split hS e)) (R.hostOf S_split (R.ep2 S_split hS e)) = true :=
    fun e => hAdjT (R.eEdge.symm e)
  have hNoLoop : ∀ e : Fin R.numIntEdges, R.ep1 S_split hS e ≠ R.ep2 S_split hS e := by
    intro e heq
    have ha := hAdj e; rw [heq] at ha
    have hi := R.host_props.2.2.1 (R.hostOf S_split (R.ep2 S_split hS e))
    rw [hi] at ha; cases ha
  have hRP_sum : ∀ v : Fin R.H, (∑ p : R.RP v, R.width (relEdge p)) = R.relWidth v := by
    intro v; dsimp only [RP, RelPort, relWidth]; rw [Fintype.sum_sum_type]; congr 1
    · exact (Finset.sum_subtype (Finset.univ.filter fun e => R.isKeep e = false ∧ R.src e = v)
        (fun _ => by simp) R.width).symm
    · exact (Finset.sum_subtype (Finset.univ.filter fun e => R.isKeep e = false ∧ R.dst e = v)
        (fun _ => by simp) R.width).symm
  have hsubW_le : ∀ v i, R.subW v i ≤ R.relWidth v := by
    intro v i
    let inj : R.WNode v i → Σ p : R.RP v, Fin (R.width (relEdge p)) := fun ⟨⟨p, b, _⟩, _⟩ => ⟨p, b⟩
    have hinj : Function.Injective inj := by
      rintro ⟨⟨p₁, b₁, k₁⟩, h1⟩ ⟨⟨p₂, b₂, k₂⟩, h2⟩ heq
      have hp : p₁ = p₂ := congrArg Sigma.fst heq; subst hp
      have hb : b₁ = b₂ := eq_of_heq (Sigma.ext_iff.mp heq).2; subst hb
      dsimp only at h1 h2
      have hk := div_pow_two_eq_inj (by omega : 1 ≤ R.leafOf v p₁ / 2 ^ k₁.1) (h1.trans h2.symm)
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext hk))))
    calc R.subW v i ≤ Fintype.card (Σ p : R.RP v, Fin (R.width (relEdge p))) :=
          Fintype.card_le_of_injective inj hinj
      _ = ∑ p : R.RP v, R.width (relEdge p) := by rw [Fintype.card_sigma]; simp
      _ = R.relWidth v := hRP_sum v
  have hsubW_sum : ∀ v : Fin R.H, (∑ i : Fin (R.treeSz v), R.subW v i) ≤ R.L_t * R.relWidth v := by
    intro v
    let equivNodes : (Σ i : Fin (R.treeSz v), R.WNode v i) ≃
        (Σ p : R.RP v, Fin (R.width (relEdge p)) × Fin (Nat.log 2 (R.leafOf v p) + 1)) :=
      { toFun := fun ⟨_, ⟨pbk, _⟩⟩ => pbk
        invFun := fun pbk =>
          let cur := R.leafOf v pbk.1 / 2 ^ pbk.2.2.1
          have hbd := div_pow_two_bounds (R.leaf_pos v pbk.1) (Nat.lt_succ_iff.mp pbk.2.2.2)
          have hle := R.leaf_le v pbk.1
          ⟨⟨cur - 1, by omega⟩, ⟨pbk, by dsimp [cur]; omega⟩⟩
        left_inv := fun ⟨i, ⟨pbk, hcur⟩⟩ => by
          have hi : (⟨R.leafOf v pbk.1 / 2 ^ pbk.2.2.1 - 1, by
              have := div_pow_two_bounds (R.leaf_pos v pbk.1) (Nat.lt_succ_iff.mp pbk.2.2.2)
              have := R.leaf_le v pbk.1; omega⟩ : Fin (R.treeSz v)) = i := Fin.ext (by dsimp; omega)
          refine Sigma.ext hi ?_
          have hheq : ∀ (i' : Fin (R.treeSz v)) (hii : i' = i)
              (h1 : R.leafOf v pbk.1 / 2 ^ pbk.2.2.1 = i'.1 + 1),
              HEq (⟨pbk, h1⟩ : R.WNode v i') (⟨pbk, hcur⟩ : R.WNode v i) := by
            intro i' hii h1; subst hii; exact HEq.rfl
          exact hheq _ hi _
        right_inv := fun _ => rfl }
    have hsum_eq : (∑ i : Fin (R.treeSz v), R.subW v i) =
        ∑ p : R.RP v, R.width (relEdge p) * (Nat.log 2 (R.leafOf v p) + 1) := by
      calc (∑ i : Fin (R.treeSz v), R.subW v i)
          = Fintype.card (Σ i : Fin (R.treeSz v), R.WNode v i) := (Fintype.card_sigma).symm
        _ = Fintype.card (Σ p : R.RP v, Fin (R.width (relEdge p)) × Fin (Nat.log 2 (R.leafOf v p) + 1)) :=
            Fintype.card_congr equivNodes
        _ = ∑ p : R.RP v, R.width (relEdge p) * (Nat.log 2 (R.leafOf v p) + 1) := by
            rw [Fintype.card_sigma]; simp
    rw [hsum_eq]
    calc _ ≤ ∑ p : R.RP v, R.width (relEdge p) * R.L_t := Finset.sum_le_sum fun p _ =>
          Nat.mul_le_mul_left _ (log_succ_le_clog (R.leaf_pos v p) (R.leaf_lt_two_D v p))
      _ = (∑ p : R.RP v, R.width (relEdge p)) * R.L_t := (Finset.sum_mul _ _ _).symm
      _ = R.L_t * R.relWidth v := by rw [hRP_sum v, mul_comm]
  have hsubW_sq : ∀ v : Fin R.H, (∑ i : Fin (R.treeSz v), (R.subW v i) ^ 2) ≤ R.L_t * (R.relWidth v) ^ 2 := by
    intro v
    have hlog_lt : ∀ i : Fin (R.treeSz v), Nat.log 2 (i.1 + 1) < R.L_t := by
      intro i
      have hts_pos : 0 < R.treeSz v := lt_of_le_of_lt (Nat.zero_le _) i.2
      have hd_pos : 0 < R.d_rel v := by
        by_contra h0; push Not at h0
        have : R.treeSz v = 0 := by dsimp [treeSz]; rw [if_pos (by omega)]
        omega
      have hlt2 : i.1 + 1 < 2 * R.D_rel := by
        have := R.d_rel_le v; have hi := i.2
        have hts_eq : R.treeSz v = 2 * R.d_rel v - 1 := by dsimp [treeSz]; rw [if_neg (by omega)]
        omega
      have := log_succ_le_clog (by omega : 1 ≤ i.1 + 1) hlt2
      dsimp only [L_t]; omega
    have hpart : (∑ i : Fin (R.treeSz v), (R.subW v i) ^ 2) =
        ∑ ℓ : Fin R.L_t, ∑ i ∈ Finset.univ.filter (fun i : Fin (R.treeSz v) => Nat.log 2 (i.1 + 1) = ℓ.1),
          (R.subW v i) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin (R.treeSz v) => (⟨Nat.log 2 (i.1 + 1), hlog_lt i⟩ : Fin R.L_t))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp [Fin.ext_iff]
    rw [hpart]
    calc _ ≤ ∑ _ℓ : Fin R.L_t, (R.relWidth v) ^ 2 := Finset.sum_le_sum fun ℓ _ => by
          refine (sum_sq_le_sq_sum _ _).trans (Nat.pow_le_pow_left ?_ 2)
          let S_ℓ := Finset.univ.filter (fun i : Fin (R.treeSz v) => Nat.log 2 (i.1 + 1) = ℓ.1)
          let inj : (Σ i : { i : Fin (R.treeSz v) // i ∈ S_ℓ }, R.WNode v i.1) →
              (Σ p : R.RP v, Fin (R.width (relEdge p))) := fun ⟨_, ⟨⟨p, b, _⟩, _⟩⟩ => ⟨p, b⟩
          have hinj : Function.Injective inj := by
            rintro ⟨⟨i₁, hi₁⟩, ⟨⟨p₁, b₁, k₁⟩, h1⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨⟨p₂, b₂, k₂⟩, h2⟩⟩ heq
            have hp : p₁ = p₂ := congrArg Sigma.fst heq; subst hp
            have hb : b₁ = b₂ := eq_of_heq (Sigma.ext_iff.mp heq).2; subst hb
            dsimp only at h1 h2
            simp only [S_ℓ, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
            have hb1 : 2 ^ ℓ.1 ≤ R.leafOf v p₁ / 2 ^ k₁.1 ∧ R.leafOf v p₁ / 2 ^ k₁.1 < 2 ^ (ℓ.1 + 1) := by
              rw [h1, ← hi₁]; exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) _⟩
            have hb2 : 2 ^ ℓ.1 ≤ R.leafOf v p₁ / 2 ^ k₂.1 ∧ R.leafOf v p₁ / 2 ^ k₂.1 < 2 ^ (ℓ.1 + 1) := by
              rw [h2, ← hi₂]; exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) _⟩
            have hk : k₁ = k₂ := Fin.ext (div_pow_two_same_level_inj hb1 hb2)
            subst hk; have hi : i₁ = i₂ := Fin.ext (by omega); subst hi; rfl
          calc (∑ i ∈ S_ℓ, R.subW v i)
              = Fintype.card (Σ i : { i : Fin (R.treeSz v) // i ∈ S_ℓ }, R.WNode v i.1) := by
                rw [Fintype.card_sigma]
                exact Finset.sum_subtype S_ℓ (fun _ => Iff.rfl) (fun i => R.subW v i)
            _ ≤ Fintype.card (Σ p : R.RP v, Fin (R.width (relEdge p))) := Fintype.card_le_of_injective inj hinj
            _ = R.relWidth v := by rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hRP_sum v
      _ = R.L_t * (R.relWidth v) ^ 2 := by simp [Finset.sum_const, smul_eq_mul]
  have hsum_relW : (∑ v : Fin R.H, R.relWidth v) =
      2 * ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), R.width e := by
    dsimp only [relWidth]; rw [Finset.sum_add_distrib, two_mul]; congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := R.src) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ (fun _ _ => rfl); ext e; simp
    · rw [← Finset.sum_fiberwise_of_maps_to (g := R.dst) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ (fun _ _ => rfl); ext e; simp
  have hsum_keepW : (∑ v : Fin R.H, R.keepWidth v) =
      2 * ∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true), R.width e := by
    dsimp only [keepWidth]; rw [Finset.sum_add_distrib, two_mul]; congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := R.src) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ (fun _ _ => rfl); ext e; simp
    · rw [← Finset.sum_fiberwise_of_maps_to (g := R.dst) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr ?_ (fun _ _ => rfl); ext e; simp
  exact ⟨hAdj, hNoLoop, hsubW_le, hsubW_sum, hsubW_sq, hsum_relW, hsum_keepW⟩

/-- Helper: characterizing `relayVertAt = eVert (Sum.inr ⟨v, i, s⟩)`. -/
private lemma relayVertAt_eq (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin S_split} (w : R.WAssigned S_split v i s) :
    R.relayVertAt S_split hS v w.1.1.1 w.1.1.2.1 w.1.1.2.2 = R.eVert S_split (Sum.inr ⟨v, i, s⟩) := by
  dsimp only [relayVertAt, sliceOf]
  have hi_eq : (⟨R.leafOf v w.1.1.1 / 2 ^ w.1.1.2.2.1 - 1, by
      have := div_pow_two_bounds (R.leaf_pos v w.1.1.1) (Nat.lt_succ_iff.mp w.1.1.2.2.2)
      have := R.leaf_le v w.1.1.1; omega⟩ : Fin (R.treeSz v)) = i :=
    Fin.ext (by have := w.1.2; dsimp; omega)
  have hs_eq : ∀ (i' : Fin (R.treeSz v)) (hii : i' = i)
      (hx : R.leafOf v w.1.1.1 / 2 ^ w.1.1.2.2.1 = i'.1 + 1),
      (⟨(R.eW v i' ⟨w.1.1, hx⟩).1 % S_split, Nat.mod_lt _ (by omega)⟩ : Fin S_split) = s := by
    intro i' hii hx; subst hii; exact Fin.ext w.2
  exact congrArg (R.eVert S_split) (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Prod.ext hi_eq (hs_eq _ hi_eq _)))))

private lemma relayVertAt_inj (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    {v₁ : Fin R.H} {p₁ : R.RP v₁} {b₁ : Fin (R.width (relEdge p₁))}
    {k₁ : Fin (Nat.log 2 (R.leafOf v₁ p₁) + 1)}
    {v₂ : Fin R.H} {i₂ : Fin (R.treeSz v₂)} {s₂ : Fin S_split}
    (heq : R.relayVertAt S_split hS v₁ p₁ b₁ k₁ = R.eVert S_split (Sum.inr ⟨v₂, i₂, s₂⟩)) :
    ∃ (hv : v₁ = v₂),
      R.leafOf v₁ p₁ / 2 ^ k₁.1 = i₂.1 + 1 ∧
      ∀ (i' : Fin (R.treeSz v₁)) (hi' : i'.1 = i₂.1)
        (hx : R.leafOf v₁ p₁ / 2 ^ k₁.1 = i'.1 + 1),
        (R.eW v₁ i' ⟨⟨p₁, b₁, k₁⟩, hx⟩).1 % S_split = s₂.1 := by
  dsimp only [relayVertAt, sliceOf] at heq
  have h1 := (R.eVert S_split).injective heq
  injection h1 with hsig
  have hv : v₁ = v₂ := congrArg Sigma.fst hsig
  subst hv
  have hprod := eq_of_heq (Sigma.ext_iff.mp hsig).2
  have hi : (⟨R.leafOf v₁ p₁ / 2 ^ k₁.1 - 1, _⟩ : Fin (R.treeSz v₁)) = i₂ := congrArg Prod.fst hprod
  have hbd := div_pow_two_bounds (R.leaf_pos v₁ p₁) (Nat.lt_succ_iff.mp k₁.2)
  have hle := R.leaf_le v₁ p₁
  let i0 : Fin (R.treeSz v₁) := ⟨R.leafOf v₁ p₁ / 2 ^ k₁.1 - 1, by omega⟩
  have hcur : R.leafOf v₁ p₁ / 2 ^ k₁.1 = i₂.1 + 1 := by
    have := congrArg Fin.val hi; dsimp at this; omega
  have hs := congrArg (fun x => x.2.1) hprod
  dsimp at hs
  refine ⟨rfl, hcur, fun i' hi' hx => ?_⟩
  have hii : i' = i0 := Fin.ext (by dsimp [i0]; omega)
  have hheq : ∀ (j : Fin (R.treeSz v₁)) (hj : j = i0)
      (hx' : R.leafOf v₁ p₁ / 2 ^ k₁.1 = j.1 + 1),
      (R.eW v₁ j ⟨⟨p₁, b₁, k₁⟩, hx'⟩).1 % S_split =
        (R.eW v₁ i0 ⟨⟨p₁, b₁, k₁⟩, by dsimp [i0]; omega⟩).1 % S_split := by
    intro j hj hx'; subst hj; rfl
  rw [hheq i' hii hx]; exact hs

private lemma upEdge_inc (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin S_split} (w : R.WAssigned S_split v i s) :
    R.ep1 S_split hS (R.upEdgeOf w) = R.eVert S_split (Sum.inr ⟨v, i, s⟩) := by
  dsimp only [ep1, upEdgeOf]; rw [R.eEdge.symm_apply_apply]; exact R.relayVertAt_eq S_split hS w

private lemma dnEdge_inc (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    {v : Fin R.H} {i : Fin (R.treeSz v)} {s : Fin S_split} (w : R.WAssigned S_split v i s) :
    R.ep1 S_split hS (R.dnEdgeOf w) = R.eVert S_split (Sum.inr ⟨v, i, s⟩) ∨
    R.ep2 S_split hS (R.dnEdgeOf w) = R.eVert S_split (Sum.inr ⟨v, i, s⟩) := by
  have hEq := R.relayVertAt_eq S_split hS w
  rcases w with ⟨⟨⟨p, b, k⟩, hcur⟩, hs⟩
  dsimp only [dnEdgeOf]
  by_cases hk0 : k.1 = 0
  · rw [dif_pos hk0]
    have hk_eq : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext hk0
    dsimp only at hEq; rw [hk_eq] at hEq
    rcases p with ⟨e, hnk, rfl⟩ | ⟨e, hnk, rfl⟩
    · left; dsimp only [ep1]; rw [R.eEdge.symm_apply_apply]; exact hEq
    · right; dsimp only [ep2]; rw [R.eEdge.symm_apply_apply]; exact hEq
  · rw [dif_neg hk0]; right
    dsimp only [ep2]; rw [R.eEdge.symm_apply_apply]; dsimp only [ep2T]
    have hlt : k.1 - 1 ≠ Nat.log 2 (R.leafOf v p) := by have := k.2; omega
    rw [dif_neg hlt]
    have hkeq : (⟨k.1 - 1 + 1, by have := k.2; omega⟩ : Fin (Nat.log 2 (R.leafOf v p) + 1)) = k :=
      Fin.ext (by dsimp; omega)
    rw [hkeq]; exact hEq

/-- Lemma C1: Incident-edge bijection at each `origVert v`. -/
private noncomputable def origIncEquiv (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split) (v : Fin R.H) :
    { e : Fin R.numIntEdges // R.ep1 S_split hS e = R.origVert S_split v ∨
      R.ep2 S_split hS e = R.origVert S_split v } ≃
      (Σ' (e : Fin R.E) (_ : R.src e = v), Fin (R.width e)) ⊕
      (Σ' (e : Fin R.E) (_ : R.dst e = v), Fin (R.width e)) :=
  let toFT : ∀ (eT : R.EdgeT),
      (R.ep1T S_split hS eT = R.origVert S_split v ∨
       R.ep2T S_split hS eT = R.origVert S_split v) →
      (Σ' (e : Fin R.E) (_ : R.src e = v), Fin (R.width e)) ⊕
      (Σ' (e : Fin R.E) (_ : R.dst e = v), Fin (R.width e))
    | Sum.inl ⟨e, _, b⟩, he =>
        if hs : R.src e = v then Sum.inl ⟨e, hs, b⟩
        else Sum.inr ⟨e, by
          dsimp only [ep1T, ep2T] at he
          rcases he with h1 | h2
          · exact absurd ((R.origVert S_split).injective h1) hs
          · exact (R.origVert S_split).injective h2, b⟩
    | Sum.inr (Sum.inl ⟨_, _, _⟩), he => False.elim (by
        dsimp only [ep1T, ep2T, relayVertAt] at he
        rcases he with h1 | h2
        · rw [origVert_apply] at h1; have := (R.eVert S_split).injective h1; cases this
        · rw [origVert_apply] at h2; have := (R.eVert S_split).injective h2; cases this)
    | Sum.inr (Sum.inr ⟨v', p, b, k⟩), he =>
        have hv' : v' = v := by
          dsimp only [ep1T, ep2T, relayVertAt] at he
          rcases he with h1 | h2
          · rw [origVert_apply] at h1; have := (R.eVert S_split).injective h1; cases this
          · by_cases hk : k.1 = Nat.log 2 (R.leafOf v' p)
            · rw [dif_pos hk] at h2; exact (R.origVert S_split).injective h2
            · rw [dif_neg hk, origVert_apply] at h2; have := (R.eVert S_split).injective h2; cases this
        match p with
        | Sum.inl ⟨e, _, hs⟩ => Sum.inl ⟨e, hs.trans hv', b⟩
        | Sum.inr ⟨e, _, hd⟩ => Sum.inr ⟨e, hd.trans hv', b⟩
  let toF : { e : Fin R.numIntEdges // R.ep1 S_split hS e = R.origVert S_split v ∨
      R.ep2 S_split hS e = R.origVert S_split v } →
      (Σ' (e : Fin R.E) (_ : R.src e = v), Fin (R.width e)) ⊕
      (Σ' (e : Fin R.E) (_ : R.dst e = v), Fin (R.width e)) :=
    fun ⟨eInt, he⟩ => toFT (R.eEdge.symm eInt) he
  let fromF :
      (Σ' (e : Fin R.E) (_ : R.src e = v), Fin (R.width e)) ⊕
      (Σ' (e : Fin R.E) (_ : R.dst e = v), Fin (R.width e)) →
      { e : Fin R.numIntEdges // R.ep1 S_split hS e = R.origVert S_split v ∨
        R.ep2 S_split hS e = R.origVert S_split v }
    | Sum.inl ⟨e, hs, b⟩ =>
        if hk : R.isKeep e = true then
          ⟨R.eEdge (Sum.inl ⟨e, hk, b⟩), Or.inl (by
            dsimp only [ep1]; rw [R.eEdge.symm_apply_apply]; simp [ep1T, hs])⟩
        else
          let p : R.RP v := Sum.inl ⟨e, Bool.eq_false_iff.mpr hk, hs⟩
          ⟨R.eEdge (Sum.inr (Sum.inr ⟨v, p, b, Fin.last (Nat.log 2 (R.leafOf v p))⟩)),
            Or.inr (by
              simp only [ep2, R.eEdge.symm_apply_apply, ep2T, Fin.val_last, ↓reduceDIte])⟩
    | Sum.inr ⟨e, hd, b⟩ =>
        if hk : R.isKeep e = true then
          ⟨R.eEdge (Sum.inl ⟨e, hk, b⟩), Or.inr (by
            dsimp only [ep2]; rw [R.eEdge.symm_apply_apply]; simp [ep2T, hd])⟩
        else
          let p : R.RP v := Sum.inr ⟨e, Bool.eq_false_iff.mpr hk, hd⟩
          ⟨R.eEdge (Sum.inr (Sum.inr ⟨v, p, b, Fin.last (Nat.log 2 (R.leafOf v p))⟩)),
            Or.inr (by
              simp only [ep2, R.eEdge.symm_apply_apply, ep2T, Fin.val_last, ↓reduceDIte])⟩
  have hleftT : ∀ (eT : R.EdgeT)
      (he : R.ep1T S_split hS eT = R.origVert S_split v ∨
            R.ep2T S_split hS eT = R.origVert S_split v),
      (fromF (toFT eT he)).1 = R.eEdge eT := by
    intro eT he
    rcases eT with ⟨e, hk, b⟩ | ⟨e, hnk, b⟩ | ⟨v', p, b, k⟩
    · dsimp only [toFT]
      by_cases hs : R.src e = v
      · rw [dif_pos hs]; dsimp only [fromF]; rw [dif_pos hk]
      · rw [dif_neg hs]; dsimp only [fromF]; rw [dif_pos hk]
    · exfalso; dsimp only [ep1T, ep2T, relayVertAt] at he
      rcases he with h1 | h2
      · rw [origVert_apply] at h1; have := (R.eVert S_split).injective h1; cases this
      · rw [origVert_apply] at h2; have := (R.eVert S_split).injective h2; cases this
    · have hkv : v' = v ∧ k.1 = Nat.log 2 (R.leafOf v' p) := by
        dsimp only [ep1T, ep2T, relayVertAt] at he
        rcases he with h1 | h2
        · rw [origVert_apply] at h1; have := (R.eVert S_split).injective h1; cases this
        · by_cases hk : k.1 = Nat.log 2 (R.leafOf v' p)
          · rw [dif_pos hk] at h2; exact ⟨(R.origVert S_split).injective h2, hk⟩
          · rw [dif_neg hk, origVert_apply] at h2; have := (R.eVert S_split).injective h2; cases this
      rcases hkv with ⟨rfl, hk_last⟩
      have hk_eq : k = Fin.last (Nat.log 2 (R.leafOf v' p)) := Fin.ext hk_last
      subst hk_eq
      rcases p with ⟨e, hnk, hs⟩ | ⟨e, hnk, hd⟩
      · dsimp only [toFT, fromF]; rw [dif_neg (by rw [hnk]; decide)]
      · dsimp only [toFT, fromF]; rw [dif_neg (by rw [hnk]; decide)]
  have htoFT_congr : ∀ {e1 e2 : R.EdgeT} (h : e1 = e2)
      (he1 : R.ep1T S_split hS e1 = R.origVert S_split v ∨
             R.ep2T S_split hS e1 = R.origVert S_split v)
      (he2 : R.ep1T S_split hS e2 = R.origVert S_split v ∨
             R.ep2T S_split hS e2 = R.origVert S_split v),
      toFT e1 he1 = toFT e2 he2 := fun h _ _ => by subst h; rfl
  { toFun := toF
    invFun := fromF
    left_inv := fun ⟨eInt, he⟩ =>
      Subtype.ext ((hleftT (R.eEdge.symm eInt) he).trans (R.eEdge.apply_symm_apply eInt))
    right_inv := fun x => by
      rcases x with ⟨e, hs, b⟩ | ⟨e, hd, b⟩
      · dsimp only [fromF]
        by_cases hk : R.isKeep e = true
        · rw [dif_pos hk]; dsimp only [toF]
          refine (htoFT_congr (R.eEdge.symm_apply_apply _) _ (Or.inl (by simp [ep1T, hs]))).trans ?_
          dsimp only [toFT]; rw [dif_pos hs]
        · rw [dif_neg hk]; dsimp only [toF]
          let p : R.RP v := Sum.inl ⟨e, Bool.eq_false_iff.mpr hk, hs⟩
          refine (htoFT_congr (R.eEdge.symm_apply_apply _) _
            (Or.inr (by simp [ep2T]))).trans rfl
      · dsimp only [fromF]
        by_cases hk : R.isKeep e = true
        · rw [dif_pos hk]; dsimp only [toF]
          refine (htoFT_congr (R.eEdge.symm_apply_apply _) _ (Or.inr (by simp [ep2T, hd]))).trans ?_
          dsimp only [toFT]
          rw [dif_neg (fun hs => R.hKeepSimple e hk (hs.trans hd.symm))]
        · rw [dif_neg hk]; dsimp only [toF]
          let p : R.RP v := Sum.inr ⟨e, Bool.eq_false_iff.mpr hk, hd⟩
          refine (htoFT_congr (R.eEdge.symm_apply_apply _) _
            (Or.inr (by simp [ep2T]))).trans rfl }

private lemma origIncEquiv_symm_inl (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split) (v : Fin R.H)
    (e : Fin R.E) (hs : R.src e = v) (b : Fin (R.width e)) :
    ((R.origIncEquiv S_split hS v).symm (Sum.inl ⟨e, hs, b⟩)).1 =
      if hk : R.isKeep e = true then R.eEdge (Sum.inl ⟨e, hk, b⟩)
      else R.eEdge (Sum.inr (Sum.inr ⟨v, Sum.inl ⟨e, Bool.eq_false_iff.mpr hk, hs⟩, b,
        Fin.last (Nat.log 2 (R.leafOf v (Sum.inl ⟨e, Bool.eq_false_iff.mpr hk, hs⟩)))⟩)) := by
  simp only [origIncEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]; split_ifs <;> rfl

private lemma origIncEquiv_symm_inr (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split) (v : Fin R.H)
    (e : Fin R.E) (hd : R.dst e = v) (b : Fin (R.width e)) :
    ((R.origIncEquiv S_split hS v).symm (Sum.inr ⟨e, hd, b⟩)).1 =
      if hk : R.isKeep e = true then R.eEdge (Sum.inl ⟨e, hk, b⟩)
      else R.eEdge (Sum.inr (Sum.inr ⟨v, Sum.inr ⟨e, Bool.eq_false_iff.mpr hk, hd⟩, b,
        Fin.last (Nat.log 2 (R.leafOf v (Sum.inr ⟨e, Bool.eq_false_iff.mpr hk, hd⟩)))⟩)) := by
  simp only [origIncEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]; split_ifs <;> rfl

private lemma card_origInc (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split) (v : Fin R.H) :
    Fintype.card { e : Fin R.numIntEdges // R.ep1 S_split hS e = R.origVert S_split v ∨
      R.ep2 S_split hS e = R.origVert S_split v } = R.keepWidth v + R.relWidth v := by
  rw [Fintype.card_congr (R.origIncEquiv S_split hS v), Fintype.card_sum]
  have hS_sum : ∀ (f : Fin R.E → Fin R.H),
      Fintype.card (Σ' (e : Fin R.E) (_ : f e = v), Fin (R.width e)) =
        (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true ∧ f e = v), R.width e) +
        (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false ∧ f e = v), R.width e) := by
    intro f
    have h1 : Fintype.card (Σ' (e : Fin R.E) (_ : f e = v), Fin (R.width e)) =
        ∑ e ∈ Finset.univ.filter (fun e => f e = v), R.width e := by
      have heq : (Σ' (e : Fin R.E) (_ : f e = v), Fin (R.width e)) ≃
          (Σ e : { e : Fin R.E // f e = v }, Fin (R.width e.1)) :=
        { toFun := fun ⟨e, h, b⟩ => ⟨⟨e, h⟩, b⟩, invFun := fun ⟨⟨e, h⟩, b⟩ => ⟨e, h, b⟩
          left_inv := fun ⟨_, _, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (Finset.sum_subtype (Finset.univ.filter fun e => f e = v) (fun _ => by simp) R.width).symm
    rw [h1, ← Finset.sum_filter_add_sum_filter_not _ (fun e => R.isKeep e = true)]
    congr 1
    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]; exact and_comm
  rw [hS_sum R.src, hS_sum R.dst]; dsimp only [keepWidth, relWidth]; omega

/-- Lemma C2: Incident-edge cardinality at each relay vertex `(v, i, s)`. -/
private lemma card_relayInc (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    (v : Fin R.H) (i : Fin (R.treeSz v)) (s : Fin S_split) :
    Fintype.card { e : Fin R.numIntEdges //
        R.ep1 S_split hS e = R.eVert S_split (Sum.inr ⟨v, i, s⟩) ∨
        R.ep2 S_split hS e = R.eVert S_split (Sum.inr ⟨v, i, s⟩) } =
      2 * (Finset.univ.filter fun t : Fin (R.subW v i) => t.1 % S_split = s.1).card := by
  let fwd : R.WAssigned S_split v i s ⊕ R.WAssigned S_split v i s →
      { e : Fin R.numIntEdges //
        R.ep1 S_split hS e = R.eVert S_split (Sum.inr ⟨v, i, s⟩) ∨
        R.ep2 S_split hS e = R.eVert S_split (Sum.inr ⟨v, i, s⟩) }
    | Sum.inl w => ⟨R.upEdgeOf w, Or.inl (R.upEdge_inc S_split hS w)⟩
    | Sum.inr w => ⟨R.dnEdgeOf w, R.dnEdge_inc S_split hS w⟩
  have hBij : Function.Bijective fwd := by
    constructor
    · intro a b hab
      have hval : (fwd a).1 = (fwd b).1 := congrArg Subtype.val hab
      rcases a with ⟨⟨⟨p₁, b₁, k₁⟩, h1⟩, hs1⟩ | ⟨⟨⟨p₁, b₁, k₁⟩, h1⟩, hs1⟩ <;>
      rcases b with ⟨⟨⟨p₂, b₂, k₂⟩, h2⟩, hs2⟩ | ⟨⟨⟨p₂, b₂, k₂⟩, h2⟩, hs2⟩
      · dsimp only [fwd, upEdgeOf] at hval
        have h := R.eEdge.injective hval; injection h with h'; injection h' with hsig
        have hp_sig : (⟨p₁, b₁, k₁⟩ : Σ p : R.RP v, Fin (R.width (relEdge p)) × Fin (Nat.log 2 (R.leafOf v p) + 1)) =
            ⟨p₂, b₂, k₂⟩ := eq_of_heq (Sigma.ext_iff.mp hsig).2
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext hp_sig))
      · exfalso; dsimp only [fwd, upEdgeOf, dnEdgeOf] at hval
        by_cases hk0 : k₂.1 = 0
        · rw [dif_pos hk0] at hval; have := R.eEdge.injective hval; cases this
        · rw [dif_neg hk0] at hval
          have h := R.eEdge.injective hval; injection h with h'; injection h' with hsig
          have hp_sig : (⟨p₁, b₁, k₁⟩ : Σ p : R.RP v, Fin (R.width (relEdge p)) × Fin (Nat.log 2 (R.leafOf v p) + 1)) =
              ⟨p₂, b₂, ⟨k₂.1 - 1, by have := k₂.2; omega⟩⟩ := eq_of_heq (Sigma.ext_iff.mp hsig).2
          have hp : p₁ = p₂ := congrArg Sigma.fst hp_sig; subst hp
          have hpair := eq_of_heq (Sigma.ext_iff.mp hp_sig).2
          have hk_val : k₁.1 = k₂.1 - 1 := congrArg (fun x => x.2.1) hpair
          dsimp only at h1 h2 hk_val
          have hki := div_pow_two_eq_inj (by omega : 1 ≤ R.leafOf v p₁ / 2 ^ k₁.1) (h1.trans h2.symm)
          omega
      · exfalso; dsimp only [fwd, upEdgeOf, dnEdgeOf] at hval
        by_cases hk0 : k₁.1 = 0
        · rw [dif_pos hk0] at hval; have := R.eEdge.injective hval; cases this
        · rw [dif_neg hk0] at hval
          have h := R.eEdge.injective hval; injection h with h'; injection h' with hsig
          have hp_sig : (⟨p₁, b₁, ⟨k₁.1 - 1, by have := k₁.2; omega⟩⟩ :
              Σ p : R.RP v, Fin (R.width (relEdge p)) × Fin (Nat.log 2 (R.leafOf v p) + 1)) =
              ⟨p₂, b₂, k₂⟩ := eq_of_heq (Sigma.ext_iff.mp hsig).2
          have hp : p₁ = p₂ := congrArg Sigma.fst hp_sig; subst hp
          have hpair := eq_of_heq (Sigma.ext_iff.mp hp_sig).2
          have hk_val : k₁.1 - 1 = k₂.1 := congrArg (fun x => x.2.1) hpair
          dsimp only at h1 h2 hk_val
          have hki := div_pow_two_eq_inj (by omega : 1 ≤ R.leafOf v p₁ / 2 ^ k₁.1) (h1.trans h2.symm)
          omega
      · dsimp only [fwd, dnEdgeOf] at hval
        by_cases hk1 : k₁.1 = 0 <;> by_cases hk2 : k₂.1 = 0
        · rw [dif_pos hk1, dif_pos hk2] at hval
          have h := R.eEdge.injective hval; injection h with h'; injection h' with hps
          dsimp only at h1 h2
          rw [hk1, pow_zero, Nat.div_one] at h1; rw [hk2, pow_zero, Nat.div_one] at h2
          have hp : p₁ = p₂ := R.leaf_inj v (h1.trans h2.symm); subst hp
          have hb : b₁ = b₂ := by cases hps; rfl
          have hk : k₁ = k₂ := Fin.ext (by omega)
          subst hb; subst hk; rfl
        · rw [dif_pos hk1, dif_neg hk2] at hval; have := R.eEdge.injective hval; cases this
        · rw [dif_neg hk1, dif_pos hk2] at hval; have := R.eEdge.injective hval; cases this
        · rw [dif_neg hk1, dif_neg hk2] at hval
          have h := R.eEdge.injective hval; injection h with h'; injection h' with hsig
          have hp_sig : (⟨p₁, b₁, ⟨k₁.1 - 1, by have := k₁.2; omega⟩⟩ :
              Σ p : R.RP v, Fin (R.width (relEdge p)) × Fin (Nat.log 2 (R.leafOf v p) + 1)) =
              ⟨p₂, b₂, ⟨k₂.1 - 1, by have := k₂.2; omega⟩⟩ := eq_of_heq (Sigma.ext_iff.mp hsig).2
          have hp : p₁ = p₂ := congrArg Sigma.fst hp_sig; subst hp
          have hpair := eq_of_heq (Sigma.ext_iff.mp hp_sig).2
          have hb : b₁ = b₂ := congrArg Prod.fst hpair
          have hk : k₁ = k₂ := Fin.ext (by have := congrArg (fun x => x.2.1) hpair; dsimp at this; omega)
          subst hb; subst hk; rfl
    · rintro ⟨eInt, he⟩
      cases hE : R.eEdge.symm eInt with
      | inl ek =>
        exfalso; dsimp only [ep1, ep2] at he; rw [hE] at he
        dsimp only [ep1T, ep2T] at he; rw [origVert_apply, origVert_apply] at he
        rcases he with h1 | h2
        · have := (R.eVert S_split).injective h1; cases this
        · have := (R.eVert S_split).injective h2; cases this
      | inr er =>
        rcases er with ⟨e, hnk, b⟩ | ⟨v', p, b, k⟩
        · dsimp only [ep1, ep2] at he; rw [hE] at he; dsimp only [ep1T, ep2T] at he
          rcases he with h1 | h2
          · obtain ⟨hv, hcur, hsf⟩ := R.relayVertAt_inj S_split hS h1
            subst hv
            let w : R.WAssigned S_split (R.src e) i s :=
              ⟨⟨⟨Sum.inl ⟨e, hnk, rfl⟩, b, ⟨0, Nat.succ_pos _⟩⟩, hcur⟩, hsf i rfl hcur⟩
            refine ⟨Sum.inr w, Subtype.ext ?_⟩
            dsimp only [fwd, dnEdgeOf, w]; rw [dif_pos rfl]
            exact (congrArg R.eEdge hE.symm).trans (R.eEdge.apply_symm_apply eInt)
          · obtain ⟨hv, hcur, hsf⟩ := R.relayVertAt_inj S_split hS h2
            subst hv
            let w : R.WAssigned S_split (R.dst e) i s :=
              ⟨⟨⟨Sum.inr ⟨e, hnk, rfl⟩, b, ⟨0, Nat.succ_pos _⟩⟩, hcur⟩, hsf i rfl hcur⟩
            refine ⟨Sum.inr w, Subtype.ext ?_⟩
            dsimp only [fwd, dnEdgeOf, w]; rw [dif_pos rfl]
            exact (congrArg R.eEdge hE.symm).trans (R.eEdge.apply_symm_apply eInt)
        · dsimp only [ep1, ep2] at he; rw [hE] at he; dsimp only [ep1T, ep2T] at he
          rcases he with h1 | h2
          · obtain ⟨hv, hcur, hsf⟩ := R.relayVertAt_inj S_split hS h1
            subst hv
            let w : R.WAssigned S_split v' i s := ⟨⟨⟨p, b, k⟩, hcur⟩, hsf i rfl hcur⟩
            refine ⟨Sum.inl w, Subtype.ext ?_⟩
            dsimp only [fwd, upEdgeOf, w]
            exact (congrArg R.eEdge hE.symm).trans (R.eEdge.apply_symm_apply eInt)
          · by_cases hk : k.1 = Nat.log 2 (R.leafOf v' p)
            · rw [dif_pos hk, origVert_apply] at h2; exfalso
              have := (R.eVert S_split).injective h2; cases this
            · rw [dif_neg hk] at h2
              obtain ⟨hv, hcur, hsf⟩ := R.relayVertAt_inj S_split hS h2
              subst hv
              let w : R.WAssigned S_split v' i s :=
                ⟨⟨⟨p, b, ⟨k.1 + 1, by have := k.2; omega⟩⟩, hcur⟩, hsf i rfl hcur⟩
              refine ⟨Sum.inr w, Subtype.ext ?_⟩
              dsimp only [fwd, dnEdgeOf, w]; rw [dif_neg (by omega)]
              exact (congrArg R.eEdge hE.symm).trans (R.eEdge.apply_symm_apply eInt)
  have hc1 : Fintype.card { e : Fin R.numIntEdges //
      R.ep1 S_split hS e = R.eVert S_split (Sum.inr ⟨v, i, s⟩) ∨
      R.ep2 S_split hS e = R.eVert S_split (Sum.inr ⟨v, i, s⟩) } =
      2 * Fintype.card (R.WAssigned S_split v i s) := by
    rw [← Fintype.card_congr (Equiv.ofBijective fwd hBij), Fintype.card_sum, two_mul]
  have hc2 : Fintype.card (R.WAssigned S_split v i s) =
      (Finset.univ.filter fun t : Fin (R.subW v i) => t.1 % S_split = s.1).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨R.eW v i x, hx⟩
        invFun := fun ⟨t, ht⟩ => ⟨(R.eW v i).symm t, by simpa using ht⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext ((R.eW v i).symm_apply_apply x)
        right_inv := fun ⟨t, _⟩ => Subtype.ext ((R.eW v i).apply_symm_apply t) }
  rw [hc1, hc2]

/-- Lemma D: Exact table-preserving evaluation with `{0, 1}` identity `relayTable`. -/
private lemma eval_preserve (K : Type) [Field K] (R : RelayData) (nExt S_split : ℕ)
    (hS : 1 ≤ S_split)
    (extDeg : Fin R.H → ℕ)
    (extWire : ∀ v : Fin R.H, Fin (extDeg v) → Fin nExt)
    (outExtDeg : Fin (R.numVerts S_split) → ℕ)
    (houtExt_orig : ∀ u : Fin R.H, outExtDeg (R.origVert S_split u) = extDeg u)
    (deg : Fin (R.numVerts S_split) → ℕ)
    (wire : ∀ v : Fin (R.numVerts S_split), Fin (deg v) → Fin R.numIntEdges ⊕ Fin nExt)
    (hInt : ∀ e : Fin R.numIntEdges,
      (Finset.univ.filter fun vp : Σ v : Fin (R.numVerts S_split), Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
    (hExt : ∀ b : Fin nExt,
      (Finset.univ.filter fun vp : Σ v : Fin (R.numVerts S_split), Fin (deg v) =>
        wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
    (portEdge : ∀ v : Fin (R.numVerts S_split),
      Fin (deg v) ≃ Fin (outExtDeg v) ⊕
        { e : Fin R.numIntEdges // R.ep1 S_split hS e = v ∨ R.ep2 S_split hS e = v })
    (hwire_ext_orig : ∀ (u : Fin R.H) (p : Fin (extDeg u)),
      wire (R.origVert S_split u)
        ((portEdge (R.origVert S_split u)).symm (Sum.inl (Fin.cast (houtExt_orig u).symm p))) =
      Sum.inr (extWire u p))
    (hwire_int : ∀ v (e : Fin R.numIntEdges) (he : R.ep1 S_split hS e = v ∨ R.ep2 S_split hS e = v),
      wire v ((portEdge v).symm (Sum.inr ⟨e, he⟩)) = Sum.inl e) :
    ∃ (portPerm : ∀ (v : Fin R.H),
        Fin (deg (R.origVert S_split v)) ≃
          Fin (extDeg v) ⊕
          (Σ' (e : Fin R.E) (_ : R.src e = v), Fin (R.width e)) ⊕
          (Σ' (e : Fin R.E) (_ : R.dst e = v), Fin (R.width e)))
      (relayTable : ∀ (v : Fin (R.numVerts S_split)), v ∉ Set.range (R.origVert S_split) →
        (Fin (deg v) → Bool) → K),
      (∀ v hv y, relayTable v hv y = 0 ∨ relayTable v hv y = 1) ∧
      ∀ (table : ∀ v : Fin R.H,
          (Fin (extDeg v) → Bool) →
          ((e : Fin R.E) → R.src e = v → Fin (R.width e) → Bool) →
          ((e : Fin R.E) → R.dst e = v → Fin (R.width e) → Bool) → K),
        let Nout : TensorNet K nExt :=
          { numVerts := R.numVerts S_split
            numIntEdges := R.numIntEdges
            deg := deg
            wire := wire
            int_deg_le_two := hInt
            ext_deg_le_one := hExt
            table := fun v y =>
              if hv : v ∈ Set.range (R.origVert S_split) then
                let v₀ := Classical.choose hv
                have hveq : R.origVert S_split v₀ = v := Classical.choose_spec hv
                let y' : Fin (deg (R.origVert S_split v₀)) → Bool := fun p =>
                  y (Fin.cast (congrArg deg hveq) p)
                table v₀
                  (fun p => y' ((portPerm v₀).symm (Sum.inl p)))
                  (fun e he b => y' ((portPerm v₀).symm (Sum.inr (Sum.inl ⟨e, he, b⟩))))
                  (fun e he b => y' ((portPerm v₀).symm (Sum.inr (Sum.inr ⟨e, he, b⟩))))
              else relayTable v hv y }
        ∀ x : Fin nExt → Bool,
          Nout.eval x =
            ∑ assign : (e : Fin R.E) → Fin (R.width e) → Bool,
              ∏ v : Fin R.H,
                table v (fun p => x (extWire v p))
                  (fun e _ b => assign e b)
                  (fun e _ b => assign e b) := by
  let portPerm (v : Fin R.H) :
      Fin (deg (R.origVert S_split v)) ≃
        Fin (extDeg v) ⊕
        (Σ' (e : Fin R.E) (_ : R.src e = v), Fin (R.width e)) ⊕
        (Σ' (e : Fin R.E) (_ : R.dst e = v), Fin (R.width e)) :=
    (portEdge (R.origVert S_split v)).trans
      (Equiv.sumCongr (finCongr (houtExt_orig v)) (R.origIncEquiv S_split hS v))
  let relayPred (u : Fin R.H) (i : Fin (R.treeSz u)) (s : Fin S_split)
      (y : Fin (deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩))) → Bool) : Prop :=
    ∀ w : R.WAssigned S_split u i s,
      y ((portEdge (R.eVert S_split (Sum.inr ⟨u, i, s⟩))).symm
        (Sum.inr ⟨R.upEdgeOf w, Or.inl (R.upEdge_inc S_split hS w)⟩)) =
      y ((portEdge (R.eVert S_split (Sum.inr ⟨u, i, s⟩))).symm
        (Sum.inr ⟨R.dnEdgeOf w, R.dnEdge_inc S_split hS w⟩))
  let relayTableT : ∀ (t : R.VertT S_split),
      R.eVert S_split t ∉ Set.range (R.origVert S_split) →
      (Fin (deg (R.eVert S_split t)) → Bool) → K
    | Sum.inl u, h, _ => False.elim (h ⟨u, rfl⟩)
    | Sum.inr ⟨u, i, s⟩, _, y => if relayPred u i s y then 1 else 0
  let relayTable : ∀ (v : Fin (R.numVerts S_split)), v ∉ Set.range (R.origVert S_split) →
      (Fin (deg v) → Bool) → K :=
    fun v hv y =>
      relayTableT ((R.eVert S_split).symm v)
        (by simpa only [Equiv.apply_symm_apply] using hv)
        (fun p => y (Fin.cast (congrArg deg ((R.eVert S_split).apply_symm_apply v)) p))
  have hRelay01T : ∀ t ht y, relayTableT t ht y = 0 ∨ relayTableT t ht y = 1 := by
    intro t ht y
    rcases t with u | ⟨u, i, s⟩
    · exact False.elim (ht ⟨u, rfl⟩)
    · dsimp only [relayTableT]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hRelay01 : ∀ v hv y, relayTable v hv y = 0 ∨ relayTable v hv y = 1 :=
    fun v hv y => hRelay01T _ _ _
  refine ⟨portPerm, relayTable, hRelay01, fun table => ?_⟩
  intro Nout x
  let origEdgeOf : R.EdgeT → Σ e : Fin R.E, Fin (R.width e)
    | Sum.inl ⟨e, _, b⟩ => ⟨e, b⟩
    | Sum.inr (Sum.inl ⟨e, _, b⟩) => ⟨e, b⟩
    | Sum.inr (Sum.inr ⟨_, p, b, _⟩) => ⟨relEdge p, b⟩
  let liftAssign (assign : (e : Fin R.E) → Fin (R.width e) → Bool) : Fin R.numIntEdges → Bool :=
    fun eInt => let eb := origEdgeOf (R.eEdge.symm eInt); assign eb.1 eb.2
  have hLiftInj : Function.Injective liftAssign := by
    intro a₁ a₂ h; funext e b
    by_cases hk : R.isKeep e = true
    · have := congrFun h (R.eEdge (Sum.inl ⟨e, hk, b⟩))
      dsimp only [liftAssign] at this; rw [R.eEdge.symm_apply_apply] at this; exact this
    · have := congrFun h (R.eEdge (Sum.inr (Sum.inl ⟨e, Bool.eq_false_iff.mpr hk, b⟩)))
      dsimp only [liftAssign] at this; rw [R.eEdge.symm_apply_apply] at this; exact this
  have hRelayTable_congr : ∀ {t1 t2 : R.VertT S_split} (h : t1 = t2)
      (ht1 : R.eVert S_split t1 ∉ Set.range (R.origVert S_split))
      (ht2 : R.eVert S_split t2 ∉ Set.range (R.origVert S_split))
      (y1 : Fin (deg (R.eVert S_split t1)) → Bool)
      (y2 : Fin (deg (R.eVert S_split t2)) → Bool),
      (∀ p, y1 p = y2 (Fin.cast (congrArg (fun t => deg (R.eVert S_split t)) h) p)) →
      relayTableT t1 ht1 y1 = relayTableT t2 ht2 y2 := by
    intro t1 t2 h ht1 ht2 y1 y2 hy; subst h
    have : y1 = y2 := funext fun p => hy p
    subst this; rfl
  have hRelayEval : ∀ (assignInt : Fin R.numIntEdges → Bool) (u : Fin R.H)
      (i : Fin (R.treeSz u)) (s : Fin S_split),
      Nout.table (R.eVert S_split (Sum.inr ⟨u, i, s⟩))
        (fun p => Sum.elim assignInt x (wire (R.eVert S_split (Sum.inr ⟨u, i, s⟩)) p)) =
      if ∀ w : R.WAssigned S_split u i s, assignInt (R.upEdgeOf w) = assignInt (R.dnEdgeOf w) then 1 else 0 := by
    intro assignInt u i s
    let v := R.eVert S_split (Sum.inr ⟨u, i, s⟩)
    have hnot : v ∉ Set.range (R.origVert S_split) := by
      rintro ⟨u', hu'⟩; rw [origVert_apply] at hu'; have := (R.eVert S_split).injective hu'; cases this
    dsimp only [Nout]; rw [dif_neg hnot]; dsimp only [relayTable]
    rw [hRelayTable_congr ((R.eVert S_split).symm_apply_apply (Sum.inr ⟨u, i, s⟩)) _ hnot _
      (fun p => Sum.elim assignInt x (wire v p)) (fun _ => rfl)]
    dsimp only [relayTableT, relayPred, v]
    congr 1; apply propext; refine forall_congr' fun w => ?_
    rw [hwire_int, hwire_int]; rfl
  have hRelayIff : ∀ assignInt : Fin R.numIntEdges → Bool,
      (∀ (u : Fin R.H) (i : Fin (R.treeSz u)) (s : Fin S_split) (w : R.WAssigned S_split u i s),
        assignInt (R.upEdgeOf w) = assignInt (R.dnEdgeOf w)) ↔
      ∃ assign : (e : Fin R.E) → Fin (R.width e) → Bool, assignInt = liftAssign assign := by
    intro assignInt; constructor
    · intro hall
      let assign : (e : Fin R.E) → Fin (R.width e) → Bool := fun e b =>
        if hk : R.isKeep e = true then assignInt (R.eEdge (Sum.inl ⟨e, hk, b⟩))
        else assignInt (R.eEdge (Sum.inr (Sum.inl ⟨e, Bool.eq_false_iff.mpr hk, b⟩)))
      refine ⟨assign, funext fun eInt => ?_⟩
      have htree : ∀ (u : Fin R.H) (p : R.RP u) (b : Fin (R.width (relEdge p))) (k : ℕ)
          (hk : k < Nat.log 2 (R.leafOf u p) + 1),
          assignInt (R.eEdge (Sum.inr (Sum.inr ⟨u, p, b, ⟨k, hk⟩⟩))) =
            assignInt (R.eEdge (Sum.inr (Sum.inl ⟨relEdge p, relNotKeep p, b⟩))) := by
        intro u p b k; induction k with
        | zero =>
          intro hk
          let cur := R.leafOf u p / 2 ^ 0
          have hbd := div_pow_two_bounds (R.leaf_pos u p) (Nat.zero_le _)
          have hle := R.leaf_le u p
          let i : Fin (R.treeSz u) := ⟨cur - 1, by omega⟩
          let xw : R.WNode u i := ⟨⟨p, b, ⟨0, hk⟩⟩, by dsimp [i, cur]; omega⟩
          let s : Fin S_split := ⟨(R.eW u i xw).1 % S_split, Nat.mod_lt _ (by omega)⟩
          have hw := hall u i s ⟨xw, rfl⟩
          dsimp only [upEdgeOf, dnEdgeOf, xw] at hw; rw [dif_pos rfl] at hw; exact hw
        | succ k ih =>
          intro hk
          let cur := R.leafOf u p / 2 ^ (k + 1)
          have hbd := div_pow_two_bounds (R.leaf_pos u p) (Nat.lt_succ_iff.mp hk)
          have hle := R.leaf_le u p
          let i : Fin (R.treeSz u) := ⟨cur - 1, by omega⟩
          let xw : R.WNode u i := ⟨⟨p, b, ⟨k + 1, hk⟩⟩, by dsimp [i, cur]; omega⟩
          let s : Fin S_split := ⟨(R.eW u i xw).1 % S_split, Nat.mod_lt _ (by omega)⟩
          have hw := hall u i s ⟨xw, rfl⟩
          dsimp only [upEdgeOf, dnEdgeOf, xw] at hw; rw [dif_neg (by omega)] at hw
          exact hw.trans (ih (by omega))
      cases hE : R.eEdge.symm eInt with
      | inl ek =>
        rcases ek with ⟨e, hk, b⟩
        have heq : eInt = R.eEdge (Sum.inl ⟨e, hk, b⟩) := (R.eEdge.apply_symm_apply eInt).symm.trans (congrArg R.eEdge hE)
        dsimp only [liftAssign]; rw [hE]; dsimp only [origEdgeOf, assign]; rw [dif_pos hk, ← heq]
      | inr er =>
        rcases er with ⟨e, hnk, b⟩ | ⟨u, p, b, k⟩
        · have heq : eInt = R.eEdge (Sum.inr (Sum.inl ⟨e, hnk, b⟩)) :=
            (R.eEdge.apply_symm_apply eInt).symm.trans (congrArg R.eEdge hE)
          dsimp only [liftAssign]; rw [hE]; dsimp only [origEdgeOf, assign]
          rw [dif_neg (by rw [hnk]; decide), ← heq]
        · have heq : eInt = R.eEdge (Sum.inr (Sum.inr ⟨u, p, b, k⟩)) :=
            (R.eEdge.apply_symm_apply eInt).symm.trans (congrArg R.eEdge hE)
          dsimp only [liftAssign]; rw [hE]; dsimp only [origEdgeOf, assign]
          rw [dif_neg (by rw [relNotKeep p]; decide), heq]; exact htree u p b k.1 k.2
    · rintro ⟨assign, rfl⟩ u i s w
      dsimp only [liftAssign, upEdgeOf, dnEdgeOf]; rw [R.eEdge.symm_apply_apply]
      by_cases hk0 : w.1.1.2.2.1 = 0
      · rw [dif_pos hk0, R.eEdge.symm_apply_apply]
      · rw [dif_neg hk0, R.eEdge.symm_apply_apply]
  have hOrigEval : ∀ (assign : (e : Fin R.E) → Fin (R.width e) → Bool) (u : Fin R.H),
      Nout.table (R.origVert S_split u)
        (fun p => Sum.elim (liftAssign assign) x (wire (R.origVert S_split u) p)) =
      table u (fun p => x (extWire u p)) (fun e _ b => assign e b) (fun e _ b => assign e b) := by
    intro assign u; dsimp only [Nout]
    have hmem : R.origVert S_split u ∈ Set.range (R.origVert S_split) := ⟨u, rfl⟩
    rw [dif_pos hmem]
    have hsubst : ∀ (u' : Fin R.H) (hu' : R.origVert S_split u' = R.origVert S_split u),
        let y' : Fin (deg (R.origVert S_split u')) → Bool := fun p =>
          Sum.elim (liftAssign assign) x (wire (R.origVert S_split u) (Fin.cast (congrArg deg hu') p))
        table u'
          (fun p => y' ((portPerm u').symm (Sum.inl p)))
          (fun e he b => y' ((portPerm u').symm (Sum.inr (Sum.inl ⟨e, he, b⟩))))
          (fun e he b => y' ((portPerm u').symm (Sum.inr (Sum.inr ⟨e, he, b⟩)))) =
        table u
          (fun p => Sum.elim (liftAssign assign) x (wire (R.origVert S_split u) ((portPerm u).symm (Sum.inl p))))
          (fun e he b => Sum.elim (liftAssign assign) x (wire (R.origVert S_split u) ((portPerm u).symm (Sum.inr (Sum.inl ⟨e, he, b⟩)))))
          (fun e he b => Sum.elim (liftAssign assign) x (wire (R.origVert S_split u) ((portPerm u).symm (Sum.inr (Sum.inr ⟨e, he, b⟩))))) := by
      intro u' hu'; have : u' = u := (R.origVert S_split).injective hu'; subst this; rfl
    rw [hsubst (Classical.choose hmem) (Classical.choose_spec hmem)]
    congr 1
    · funext p
      dsimp only [portPerm]
      rw [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl]
      change Sum.elim (liftAssign assign) x
        (wire (R.origVert S_split u) ((portEdge (R.origVert S_split u)).symm
          (Sum.inl (Fin.cast (houtExt_orig u).symm p)))) = x (extWire u p)
      rw [hwire_ext_orig u p]; rfl
    · funext e he b
      dsimp only [portPerm]
      rw [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr]
      rw [hwire_int (R.origVert S_split u)]
      dsimp only [Sum.elim_inl, liftAssign]
      rw [R.origIncEquiv_symm_inl S_split hS u e he b]
      by_cases hk : R.isKeep e = true
      · rw [dif_pos hk, R.eEdge.symm_apply_apply]
      · rw [dif_neg hk, R.eEdge.symm_apply_apply]; rfl
    · funext e he b
      dsimp only [portPerm]
      rw [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr]
      rw [hwire_int (R.origVert S_split u)]
      dsimp only [Sum.elim_inl, liftAssign]
      rw [R.origIncEquiv_symm_inr S_split hS u e he b]
      by_cases hk : R.isKeep e = true
      · rw [dif_pos hk, R.eEdge.symm_apply_apply]
      · rw [dif_neg hk, R.eEdge.symm_apply_apply]; rfl
  dsimp only [TensorNet.eval]
  have hTerm : ∀ assignInt : Fin R.numIntEdges → Bool,
      (∏ v : Fin (R.numVerts S_split), Nout.table v (fun p => Sum.elim assignInt x (wire v p))) =
      if assignInt ∈ Finset.univ.image liftAssign then
        ∏ u : Fin R.H, Nout.table (R.origVert S_split u)
          (fun p => Sum.elim assignInt x (wire (R.origVert S_split u) p))
      else 0 := by
    intro assignInt
    have hsplit : (∏ v : Fin (R.numVerts S_split), Nout.table v (fun p => Sum.elim assignInt x (wire v p))) =
        (∏ u : Fin R.H, Nout.table (R.origVert S_split u)
          (fun p => Sum.elim assignInt x (wire (R.origVert S_split u) p))) *
        (∏ u : Fin R.H, ∏ i : Fin (R.treeSz u), ∏ s : Fin S_split,
          if ∀ w : R.WAssigned S_split u i s, assignInt (R.upEdgeOf w) = assignInt (R.dnEdgeOf w)
          then (1 : K) else 0) := by
      rw [← Fintype.prod_equiv (R.eVert S_split)
        (fun a => Nout.table (R.eVert S_split a) (fun p => Sum.elim assignInt x (wire (R.eVert S_split a) p)))
        (fun v => Nout.table v (fun p => Sum.elim assignInt x (wire v p))) (fun _ => rfl)]
      rw [Fintype.prod_sum_type, Fintype.prod_sigma]
      congr 1
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => hRelayEval assignInt u i s
    rw [hsplit]
    have hmem_iff : assignInt ∈ Finset.univ.image liftAssign ↔
        ∀ (u : Fin R.H) (i : Fin (R.treeSz u)) (s : Fin S_split) (w : R.WAssigned S_split u i s),
          assignInt (R.upEdgeOf w) = assignInt (R.dnEdgeOf w) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha⟩ => (hRelayIff assignInt).mpr ⟨a, ha.symm⟩,
        fun h => let ⟨a, ha⟩ := (hRelayIff assignInt).mp h; ⟨a, ha.symm⟩⟩
    by_cases hm : assignInt ∈ Finset.univ.image liftAssign
    · rw [if_pos hm]
      have hall := hmem_iff.mp hm
      have h1 : (∏ u : Fin R.H, ∏ i : Fin (R.treeSz u), ∏ s : Fin S_split,
          if ∀ w : R.WAssigned S_split u i s, assignInt (R.upEdgeOf w) = assignInt (R.dnEdgeOf w)
          then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun u _ => Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun s _ =>
          if_pos (hall u i s)
      rw [h1, mul_one]
    · rw [if_neg hm]
      have hnot : ¬ (∀ (u : Fin R.H) (i : Fin (R.treeSz u)) (s : Fin S_split) (w : R.WAssigned S_split u i s),
          assignInt (R.upEdgeOf w) = assignInt (R.dnEdgeOf w)) := fun h => hm (hmem_iff.mpr h)
      push Not at hnot; rcases hnot with ⟨u, i, s, w, hw⟩
      have hz : (∏ u' : Fin R.H, ∏ i' : Fin (R.treeSz u'), ∏ s' : Fin S_split,
          if ∀ w' : R.WAssigned S_split u' i' s', assignInt (R.upEdgeOf w') = assignInt (R.dnEdgeOf w')
          then (1 : K) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u) (Finset.prod_eq_zero (Finset.mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg (fun h => hw (h w)))))
      rw [hz, mul_zero]
  refine (Finset.sum_congr rfl fun assignInt _ => hTerm assignInt).trans ?_
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun a => a ∈ Finset.univ.image liftAssign) =
      Finset.univ.image liftAssign := by ext a; simp
  rw [hfilt, Finset.sum_image (fun a _ b _ h => hLiftInj h)]
  exact Finset.sum_congr rfl fun assign _ => Finset.prod_congr rfl fun u _ => hOrigEval assign u

/-- Helper: split a sum over `Fin (R.numVerts S_split)` into original and relay vertices. -/
private lemma sum_vert_split (R : RelayData) (S_split : ℕ) (f : Fin (R.numVerts S_split) → ℕ) :
    (∑ v : Fin (R.numVerts S_split), f v) =
      (∑ u : Fin R.H, f (R.origVert S_split u)) +
      ∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), ∑ s : Fin S_split,
        f (R.eVert S_split (Sum.inr ⟨u, i, s⟩)) := by
  rw [← Fintype.sum_equiv (R.eVert S_split) (fun a => f (R.eVert S_split a)) f (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  congr 1; exact Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _

/-- Lemma E1: Total degree bound on `RelayData`. -/
private lemma deg_sum_le (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    (extDeg : Fin R.H → ℕ) (deg : Fin (R.numVerts S_split) → ℕ)
    (hdeg_orig : ∀ u : Fin R.H, deg (R.origVert S_split u) = extDeg u + R.keepWidth u + R.relWidth u)
    (hdeg_relay : ∀ (u : Fin R.H) (i : Fin (R.treeSz u)) (s : Fin S_split),
      deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩)) =
        2 * (Finset.univ.filter fun t : Fin (R.subW u i) => t.1 % S_split = s.1).card) :
    (∑ v : Fin (R.numVerts S_split), deg v) ≤
      (∑ v : Fin R.H, extDeg v) +
      2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true), R.width e) +
      (4 * R.L_t + 2) * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), R.width e) := by
  obtain ⟨_, _, _, hsubW_sum, _, hsum_relW, hsum_keepW⟩ := R.subW_bounds S_split hS
  rw [R.sum_vert_split S_split deg]
  have h1 : (∑ u : Fin R.H, deg (R.origVert S_split u)) =
      (∑ u : Fin R.H, extDeg u) +
      2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = true), R.width e) +
      2 * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), R.width e) := by
    simp_rw [hdeg_orig, Finset.sum_add_distrib]; rw [hsum_keepW, hsum_relW]
  have h2 : (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), ∑ s : Fin S_split,
      deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩))) ≤
      4 * R.L_t * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), R.width e) := by
    have hinner : ∀ u : Fin R.H, (∑ i : Fin (R.treeSz u), ∑ s : Fin S_split,
        deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩))) ≤ 2 * R.L_t * R.relWidth u := by
      intro u
      have hi : ∀ i : Fin (R.treeSz u),
          (∑ s : Fin S_split, deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩))) = 2 * R.subW u i := fun i => by
        simp_rw [hdeg_relay u i]; rw [← Finset.mul_sum, (balanced_mod_sq_bound (R.subW u i) S_split hS).1]
      simp_rw [hi]; rw [← Finset.mul_sum]
      calc 2 * (∑ i : Fin (R.treeSz u), R.subW u i) ≤ 2 * (R.L_t * R.relWidth u) :=
            Nat.mul_le_mul_left 2 (hsubW_sum u)
        _ = 2 * R.L_t * R.relWidth u := by ring
    calc _ ≤ ∑ u : Fin R.H, 2 * R.L_t * R.relWidth u := Finset.sum_le_sum fun u _ => hinner u
      _ = 2 * R.L_t * (∑ u : Fin R.H, R.relWidth u) := (Finset.mul_sum _ _ _).symm
      _ = 4 * R.L_t * (∑ e ∈ Finset.univ.filter (fun e => R.isKeep e = false), R.width e) := by
          rw [hsum_relW]; ring
  rw [h1]; nlinarith

/-- Lemma E2: Squared-degree bound on `RelayData`. -/
private lemma deg_sq_sum_le (R : RelayData) (S_split : ℕ) (hS : 1 ≤ S_split)
    (extDeg : Fin R.H → ℕ) (deg : Fin (R.numVerts S_split) → ℕ)
    (hdeg_orig : ∀ u : Fin R.H, deg (R.origVert S_split u) = extDeg u + R.keepWidth u + R.relWidth u)
    (hdeg_relay : ∀ (u : Fin R.H) (i : Fin (R.treeSz u)) (s : Fin S_split),
      deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩)) =
        2 * (Finset.univ.filter fun t : Fin (R.subW u i) => t.1 % S_split = s.1).card) :
    (∑ v : Fin (R.numVerts S_split), (deg v) ^ 2) ≤
      (∑ v : Fin R.H, (extDeg v + R.keepWidth v + R.relWidth v) ^ 2) +
      (4 * R.L_t * (∑ v : Fin R.H, (R.relWidth v) ^ 2)) / S_split +
      16 * R.L_t * (∑ v : Fin R.H, R.relWidth v) +
      8 * S_split * R.numHost := by
  obtain ⟨_, _, _, hsubW_sum, hsubW_sq, _, _⟩ := R.subW_bounds S_split hS
  rw [R.sum_vert_split S_split (fun v => (deg v) ^ 2)]
  have h1 : (∑ u : Fin R.H, (deg (R.origVert S_split u)) ^ 2) =
      ∑ u : Fin R.H, (extDeg u + R.keepWidth u + R.relWidth u) ^ 2 :=
    Finset.sum_congr rfl fun u _ => by rw [hdeg_orig u]
  have hstep1 : (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), ∑ s : Fin S_split,
      (deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩))) ^ 2) ≤
      (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), (4 * (R.subW u i) ^ 2) / S_split) +
      (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), 4 * R.subW u i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [hdeg_relay u i]
    exact (balanced_mod_sq_bound (R.subW u i) S_split hS).2
  have hdiv_part : (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), (4 * (R.subW u i) ^ 2) / S_split) ≤
      (4 * R.L_t * (∑ u : Fin R.H, (R.relWidth u) ^ 2)) / S_split := by
    calc _ ≤ ∑ u : Fin R.H, (∑ i : Fin (R.treeSz u), 4 * (R.subW u i) ^ 2) / S_split :=
          Finset.sum_le_sum fun u _ => sum_div_le_div_sum _ _ S_split hS
      _ ≤ (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), 4 * (R.subW u i) ^ 2) / S_split :=
          sum_div_le_div_sum _ _ S_split hS
      _ ≤ (4 * R.L_t * (∑ u : Fin R.H, (R.relWidth u) ^ 2)) / S_split := by
          refine Nat.div_le_div_right ?_
          calc (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), 4 * (R.subW u i) ^ 2)
              = 4 * ∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), (R.subW u i) ^ 2 := by simp_rw [← Finset.mul_sum]
            _ ≤ 4 * ∑ u : Fin R.H, R.L_t * (R.relWidth u) ^ 2 :=
                Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun u _ => hsubW_sq u)
            _ = 4 * R.L_t * (∑ u : Fin R.H, (R.relWidth u) ^ 2) := by rw [← Finset.mul_sum]; ring
  have hlin_part : (∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), 4 * R.subW u i) ≤
      4 * R.L_t * (∑ u : Fin R.H, R.relWidth u) := by
    calc _ = 4 * ∑ u : Fin R.H, ∑ i : Fin (R.treeSz u), R.subW u i := by simp_rw [← Finset.mul_sum]
      _ ≤ 4 * ∑ u : Fin R.H, R.L_t * R.relWidth u :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun u _ => hsubW_sum u)
      _ = 4 * R.L_t * (∑ u : Fin R.H, R.relWidth u) := by rw [← Finset.mul_sum]; ring
  rw [h1]
  have h416 : 4 * R.L_t * (∑ u : Fin R.H, R.relWidth u) ≤
      16 * R.L_t * (∑ u : Fin R.H, R.relWidth u) := by
    have : 4 ≤ 16 := by omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  omega

end RelayData

/-- Part 2: Binary relay-tree degree-`≤ 4` reduction & canonical bundling. -/
private lemma relay_tree_degree_reduction
    (K : Type) [Field K] (nExt H E D_rel S_split : ℕ)
    (hD_rel : 1 ≤ D_rel) (hS_split : 1 ≤ S_split)
    (isFrozen : Fin H → Bool)
    (extDeg : Fin H → ℕ)
    (extWire : ∀ v : Fin H, Fin (extDeg v) → Fin nExt)
    (hExtInj : ∀ v₁ p₁ v₂ p₂, extWire v₁ p₁ = extWire v₂ p₂ →
      (⟨v₁, p₁⟩ : Σ v, Fin (extDeg v)) = ⟨v₂, p₂⟩)
    (hExtFrz : ∀ v, isFrozen v = false → extDeg v = 0)
    (src dst : Fin E → Fin H)
    (width : Fin E → ℕ)
    (isKeep : Fin E → Bool)
    (hKeepSimple : ∀ e, isKeep e = true → src e ≠ dst e)
    (_hKeepUnique : ∀ e₁ e₂, isKeep e₁ = true → isKeep e₂ = true →
      ((src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨ (src e₁ = dst e₂ ∧ dst e₁ = src e₂)) →
      e₁ = e₂)
    (hKeepDeg : ∀ v : Fin H,
      (Finset.univ.filter fun e => isKeep e = true ∧ (src e = v ∨ dst e = v)).card ≤ 3)
    (hRelDeg : ∀ v : Fin H,
      (Finset.univ.filter fun e => isKeep e = false ∧ src e = v).card +
      (Finset.univ.filter fun e => isKeep e = false ∧ dst e = v).card ≤ D_rel) :
    let relWidth (v : Fin H) : ℕ :=
      (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ src e = v), width e) +
      (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ dst e = v), width e)
    let keepWidth (v : Fin H) : ℕ :=
      (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ src e = v), width e) +
      (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ dst e = v), width e)
    let L_t : ℕ := 1 + Nat.clog 2 D_rel
    ∃ (numHost : ℕ) (adj : Fin numHost → Fin numHost → Bool)
      (origHost : Fin H ↪ Fin numHost)
      (relayRoot : Fin numHost → Fin H),
      numHost ≤ H * (1 + 2 * D_rel) ∧
      (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
      (∀ h₁, adj h₁ h₁ = false) ∧
      (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 4) ∧
      (∀ v : Fin H, relayRoot (origHost v) = v) ∧
      (∀ (numCols : ℕ) (col : Fin numHost → Fin numCols),
        (∀ h₁ h₂, h₁ ≠ h₂ →
          (adj h₁ h₂ = true ∨ ∃ h₀, adj h₁ h₀ = true ∧ adj h₀ h₂ = true) →
          col h₁ ≠ col h₂) →
        ∀ (locCap : ℕ), S_split ≤ locCap →
          ∃ (numVerts numIntEdges : ℕ)
            (deg : Fin numVerts → ℕ)
            (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
            (hInt : ∀ e : Fin numIntEdges,
              (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
            (hIntPos : ∀ e : Fin numIntEdges,
              1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                wire vp.1 vp.2 = Sum.inl e).card)
            (hExt : ∀ b : Fin nExt,
              (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
            (hostOf : Fin numVerts → Fin numHost)
            (locIdx : Fin numVerts → Fin locCap)
            (isAnchor : Fin numVerts → Bool)
            (outExtDeg : Fin numVerts → ℕ)
            (inBundleW : Fin numVerts → Fin numVerts → ℕ)
            (origVert : Fin H ↪ Fin numVerts),
            (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) ∧
            (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) ∧
            (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) ∧
            (∀ v, isAnchor v = false → outExtDeg v = 0) ∧
            (∀ u v, inBundleW u v = inBundleW v u) ∧
            (∀ u, inBundleW u u = 0) ∧
            (∀ u v, 0 < inBundleW u v →
              hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
            (∀ v, deg v = outExtDeg v + ∑ u : Fin numVerts, inBundleW v u) ∧
            (∀ v (p : Fin (deg v)), p.1 < outExtDeg v ↔ ∃ b, wire v p = Sum.inr b) ∧
            (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
              ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                pv.1 = outExtDeg v +
                  (∑ u' ∈ Finset.univ.filter (fun u' =>
                    (col (hostOf u')).1 * locCap + (locIdx u').1 <
                    (col (hostOf u)).1 * locCap + (locIdx u).1),
                    inBundleW v u') + j ∧
                pu.1 = outExtDeg u +
                  (∑ v' ∈ Finset.univ.filter (fun v' =>
                    (col (hostOf v')).1 * locCap + (locIdx v').1 <
                    (col (hostOf v)).1 * locCap + (locIdx v).1),
                    inBundleW u v') + j ∧
                wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) ∧
            (∀ v₁ p₁ v₂ p₂ e,
              wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
              hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
            (∀ v : Fin H, hostOf (origVert v) = origHost v ∧
              isAnchor (origVert v) = isFrozen v ∧
              outExtDeg (origVert v) = extDeg v ∧
              deg (origVert v) = extDeg v + keepWidth v + relWidth v) ∧
            (∀ h : Fin numHost,
              (Finset.univ.filter fun v => hostOf v = h).card ≤ S_split) ∧
            (∀ h : Fin numHost,
              (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤
                if h ∈ Set.range origHost then
                  extDeg (relayRoot h) + keepWidth (relayRoot h) + relWidth (relayRoot h)
                else 2 * relWidth (relayRoot h)) ∧
            (∑ v : Fin numVerts, deg v) ≤
              (∑ v : Fin H, extDeg v) +
              2 * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true), width e) +
              (4 * L_t + 2) * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false), width e) ∧
            (∑ v : Fin numVerts, (deg v) ^ 2) ≤
              (∑ v : Fin H, (extDeg v + keepWidth v + relWidth v) ^ 2) +
              (4 * L_t * (∑ v : Fin H, (relWidth v) ^ 2)) / S_split +
              16 * L_t * (∑ v : Fin H, relWidth v) +
              8 * S_split * numHost ∧
            ∃ (portPerm : ∀ (v : Fin H),
                Fin (deg (origVert v)) ≃
                  Fin (extDeg v) ⊕
                  (Σ' (e : Fin E) (_ : src e = v), Fin (width e)) ⊕
                  (Σ' (e : Fin E) (_ : dst e = v), Fin (width e)))
              (relayTable : ∀ (v : Fin numVerts), v ∉ Set.range origVert →
                (Fin (deg v) → Bool) → K),
              (∀ v hv y, relayTable v hv y = 0 ∨ relayTable v hv y = 1) ∧
              ∀ (table : ∀ v : Fin H,
                  (Fin (extDeg v) → Bool) →
                  ((e : Fin E) → src e = v → Fin (width e) → Bool) →
                  ((e : Fin E) → dst e = v → Fin (width e) → Bool) → K),
                let Nout : TensorNet K nExt :=
                  { numVerts := numVerts
                    numIntEdges := numIntEdges
                    deg := deg
                    wire := wire
                    int_deg_le_two := hInt
                    ext_deg_le_one := hExt
                    table := fun v y =>
                      if hv : v ∈ Set.range origVert then
                        let v₀ := Classical.choose hv
                        have hveq : origVert v₀ = v := Classical.choose_spec hv
                        let y' : Fin (deg (origVert v₀)) → Bool := fun p =>
                          y (Fin.cast (congrArg deg hveq) p)
                        table v₀
                          (fun p => y' ((portPerm v₀).symm (Sum.inl p)))
                          (fun e he b => y' ((portPerm v₀).symm (Sum.inr (Sum.inl ⟨e, he, b⟩))))
                          (fun e he b => y' ((portPerm v₀).symm (Sum.inr (Sum.inr ⟨e, he, b⟩))))
                      else relayTable v hv y }
                ∀ x : Fin nExt → Bool,
                  Nout.eval x =
                    ∑ assign : (e : Fin E) → Fin (width e) → Bool,
                      ∏ v : Fin H,
                        table v (fun p => x (extWire v p))
                          (fun e _ b => assign e b)
                          (fun e _ b => assign e b)) := by
  intro relWidth keepWidth L_t
  let R : RelayData :=
    { H := H, E := E, D_rel := D_rel, hD_rel := hD_rel
      src := src, dst := dst, width := width, isKeep := isKeep
      hKeepSimple := hKeepSimple, hKeepDeg := hKeepDeg, hRelDeg := hRelDeg }
  obtain ⟨hnum, hSym, hIrr, hDeg4, hRoot⟩ := R.host_props
  obtain ⟨hAdj, hNoLoop, hsubW_le, hsubW_sum, hsubW_sq, hsum_relW, hsum_keepW⟩ :=
    R.subW_bounds S_split hS_split
  refine ⟨R.numHost, R.adj, R.origHost, R.relayRoot, hnum, hSym, hIrr, hDeg4, hRoot, ?_⟩
  intro numCols col hDist2 locCap hLocCap
  let isAnchor (v : Fin (R.numVerts S_split)) : Bool :=
    match (R.eVert S_split).symm v with
    | Sum.inl u => isFrozen u
    | Sum.inr _ => false
  let extDegT : R.VertT S_split → ℕ
    | Sum.inl u => extDeg u
    | Sum.inr _ => 0
  let extWireT : ∀ t : R.VertT S_split, Fin (extDegT t) → Fin nExt
    | Sum.inl u, q => extWire u q
    | Sum.inr _, q => Fin.elim0 q
  let outExtDeg (v : Fin (R.numVerts S_split)) : ℕ := extDegT ((R.eVert S_split).symm v)
  let outExtWire (v : Fin (R.numVerts S_split)) : Fin (outExtDeg v) → Fin nExt :=
    extWireT ((R.eVert S_split).symm v)
  have houtExt_orig : ∀ u : Fin H, outExtDeg (R.origVert S_split u) = extDeg u := fun u => by
    dsimp only [outExtDeg]; rw [R.origVert_apply, (R.eVert S_split).symm_apply_apply]
  have houtExtWire_orig : ∀ (u : Fin H) (p : Fin (extDeg u)),
      outExtWire (R.origVert S_split u) (Fin.cast (houtExt_orig u).symm p) = extWire u p := by
    intro u p; dsimp only [outExtWire]
    have hsym : (R.eVert S_split).symm (R.origVert S_split u) = Sum.inl u := by
      rw [R.origVert_apply, (R.eVert S_split).symm_apply_apply]
    have hgen : ∀ (t : R.VertT S_split) (ht : t = Sum.inl u) (h1 : extDeg u = extDegT t),
        extWireT t (Fin.cast h1 p) = extWire u p := by
      intro t ht h1; subst ht; rfl
    exact hgen _ hsym (houtExt_orig u).symm
  have hInjLoc : ∀ v w, R.hostOf S_split v = R.hostOf S_split w →
      R.locIdx S_split locCap hS_split hLocCap v = R.locIdx S_split locCap hS_split hLocCap w → v = w := by
    intro v w hh hl
    apply (R.eVert S_split).symm.injective
    dsimp only [RelayData.hostOf, RelayData.locIdx] at hh hl
    cases hv : (R.eVert S_split).symm v with
    | inl u₁ =>
      cases hw : (R.eVert S_split).symm w with
      | inl u₂ => rw [hv, hw] at hh; dsimp only at hh; rw [R.origHost.injective hh]
      | inr r₂ => rw [hv, hw] at hh; dsimp only at hh; rw [R.origHost_apply] at hh; have := R.eHost.injective hh; cases this
    | inr r₁ =>
      cases hw : (R.eVert S_split).symm w with
      | inl u₂ => rw [hv, hw] at hh; dsimp only at hh; rw [R.origHost_apply] at hh; have := R.eHost.injective hh; cases this
      | inr r₂ =>
        rw [hv, hw] at hh hl; dsimp only at hh hl
        have h1 := R.eHost.injective hh; injection h1 with hsig
        rcases r₁ with ⟨u₁, i₁, s₁⟩; rcases r₂ with ⟨u₂, i₂, s₂⟩
        have hu : u₁ = u₂ := congrArg Sigma.fst hsig; subst hu
        have hi : i₁ = i₂ := eq_of_heq (Sigma.ext_iff.mp hsig).2; subst hi
        have hs : s₁ = s₂ := Fin.ext (by simpa using congrArg Fin.val hl); rw [hs]
  have hExtInjV : ∀ v₁ p₁ v₂ p₂, outExtWire v₁ p₁ = outExtWire v₂ p₂ →
      (⟨v₁, p₁⟩ : Σ v, Fin (outExtDeg v)) = ⟨v₂, p₂⟩ := by
    intro v₁ p₁ v₂ p₂ heq
    cases hv1 : (R.eVert S_split).symm v₁ with
    | inr _ =>
      have : outExtDeg v₁ = 0 := by dsimp only [outExtDeg]; rw [hv1]
      have := p₁.2; omega
    | inl u₁ =>
      cases hv2 : (R.eVert S_split).symm v₂ with
      | inr _ =>
        have : outExtDeg v₂ = 0 := by dsimp only [outExtDeg]; rw [hv2]
        have := p₂.2; omega
      | inl u₂ =>
        have hv1_eq : v₁ = R.origVert S_split u₁ :=
          (R.eVert S_split).symm.injective (hv1.trans (by rw [R.origVert_apply, (R.eVert S_split).symm_apply_apply]))
        have hv2_eq : v₂ = R.origVert S_split u₂ :=
          (R.eVert S_split).symm.injective (hv2.trans (by rw [R.origVert_apply, (R.eVert S_split).symm_apply_apply]))
        subst hv1_eq; subst hv2_eq
        let q₁ : Fin (extDeg u₁) := Fin.cast (houtExt_orig u₁) p₁
        let q₂ : Fin (extDeg u₂) := Fin.cast (houtExt_orig u₂) p₂
        have hp1 : p₁ = Fin.cast (houtExt_orig u₁).symm q₁ := by ext; rfl
        have hp2 : p₂ = Fin.cast (houtExt_orig u₂).symm q₂ := by ext; rfl
        rw [hp1, hp2, houtExtWire_orig u₁ q₁, houtExtWire_orig u₂ q₂] at heq
        have hpair := hExtInj u₁ q₁ u₂ q₂ heq
        have hu : u₁ = u₂ := congrArg Sigma.fst hpair; subst hu
        have hq : q₁ = q₂ := eq_of_heq (Sigma.ext_iff.mp hpair).2
        exact Sigma.ext rfl (heq_of_eq (by rw [hp1, hp2, hq]))
  obtain ⟨deg, wire, inBundleW, portEdge, hInt, hIntPos, hExt, hinSym, hinDiag, hinAdj,
    hdeg_eq, hExtPort, hCanon, hAdjWire, hwire_ext, hwire_int⟩ :=
    canonicalBundle_of_edgeGraph R.numHost numCols locCap nExt (R.numVerts S_split) R.numIntEdges
      R.adj hSym col hDist2 (R.hostOf S_split) (R.locIdx S_split locCap hS_split hLocCap) hInjLoc
      outExtDeg outExtWire hExtInjV (R.ep1 S_split hS_split) (R.ep2 S_split hS_split)
      hNoLoop (fun e => Or.inr (hAdj e))
  have hdeg_inc : ∀ v : Fin (R.numVerts S_split),
      deg v = outExtDeg v + Fintype.card { e : Fin R.numIntEdges //
        R.ep1 S_split hS_split e = v ∨ R.ep2 S_split hS_split e = v } := fun v => by
    have hc := Fintype.card_congr (portEdge v)
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_fin] at hc; exact hc
  have hdeg_orig : ∀ u : Fin H, deg (R.origVert S_split u) = extDeg u + R.keepWidth u + R.relWidth u := fun u => by
    rw [hdeg_inc, houtExt_orig, R.card_origInc S_split hS_split u]; omega
  have hdeg_relay : ∀ (u : Fin H) (i : Fin (R.treeSz u)) (s : Fin S_split),
      deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩)) =
        2 * (Finset.univ.filter fun t : Fin (R.subW u i) => t.1 % S_split = s.1).card := fun u i s => by
    rw [hdeg_inc]
    have hout : outExtDeg (R.eVert S_split (Sum.inr ⟨u, i, s⟩)) = 0 := by
      dsimp only [outExtDeg]; rw [(R.eVert S_split).symm_apply_apply]
    rw [hout, zero_add, R.card_relayInc S_split hS_split u i s]
  have hfib_orig : ∀ u : Fin H,
      (Finset.univ.filter fun v : Fin (R.numVerts S_split) => R.hostOf S_split v = R.origHost u) =
        {R.origVert S_split u} := by
    intro u; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hh; dsimp only [RelayData.hostOf] at hh
      cases hv : (R.eVert S_split).symm v with
      | inl u' =>
        rw [hv] at hh; dsimp only at hh; have := R.origHost.injective hh; subst this
        exact (R.eVert S_split).symm.injective (hv.trans (by rw [R.origVert_apply, (R.eVert S_split).symm_apply_apply]))
      | inr _ => rw [hv] at hh; dsimp only at hh; rw [R.origHost_apply] at hh; have := R.eHost.injective hh; cases this
    · rintro rfl; exact R.hostOf_orig S_split u
  have hfib_relay : ∀ (u : Fin H) (i : Fin (R.treeSz u)),
      (Finset.univ.filter fun v : Fin (R.numVerts S_split) =>
        R.hostOf S_split v = R.eHost (Sum.inr ⟨u, i⟩)) =
      Finset.univ.map ⟨fun s : Fin S_split => R.eVert S_split (Sum.inr ⟨u, i, s⟩),
        fun a b h => by
          have h1 := (R.eVert S_split).injective h; injection h1 with hsig
          exact congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp hsig).2)⟩ := by
    intro u i; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hh; dsimp only [RelayData.hostOf] at hh
      cases hv : (R.eVert S_split).symm v with
      | inl u' => rw [hv] at hh; dsimp only at hh; rw [R.origHost_apply] at hh; have := R.eHost.injective hh; cases this
      | inr r =>
        rw [hv] at hh; dsimp only at hh; have h1 := R.eHost.injective hh; injection h1 with hsig
        rcases r with ⟨u', i', s'⟩
        have hu : u' = u := congrArg Sigma.fst hsig; subst hu
        have hi : i' = i := eq_of_heq (Sigma.ext_iff.mp hsig).2; subst hi
        exact ⟨s', (R.eVert S_split).symm.injective (((R.eVert S_split).symm_apply_apply _).trans hv.symm)⟩
    · rintro ⟨s, rfl⟩
      change R.hostOf S_split (R.eVert S_split (Sum.inr ⟨u, i, s⟩)) = R.eHost (Sum.inr ⟨u, i⟩)
      dsimp only [RelayData.hostOf]; rw [(R.eVert S_split).symm_apply_apply]
  have hdeg_tot := R.deg_sum_le S_split hS_split extDeg deg hdeg_orig hdeg_relay
  have hdeg_sq := R.deg_sq_sum_le S_split hS_split extDeg deg hdeg_orig hdeg_relay
  refine ⟨R.numVerts S_split, R.numIntEdges, deg, wire, hInt, hIntPos, hExt, R.hostOf S_split,
    R.locIdx S_split locCap hS_split hLocCap, isAnchor, outExtDeg, inBundleW, R.origVert S_split,
    hInjLoc, ?_, ?_, ?_, hinSym, hinDiag, hinAdj, hdeg_eq, hExtPort, hCanon, hAdjWire,
    ?_, ?_, ?_, hdeg_tot, hdeg_sq, ?_⟩
  · intro v p b hwb
    have hlt : p.1 < outExtDeg v := (hExtPort v p).mpr ⟨b, hwb⟩
    dsimp only [outExtDeg, isAnchor] at hlt ⊢
    generalize (R.eVert S_split).symm v = t at hlt ⊢
    rcases t with u | r
    · dsimp only [extDegT] at hlt
      by_cases hf : isFrozen u = true
      · exact hf
      · have := hExtFrz u (Bool.eq_false_iff.mpr hf); omega
    · dsimp only [extDegT] at hlt; omega
  · intro v w hanc hh
    dsimp only [isAnchor] at hanc
    cases hv : (R.eVert S_split).symm v with
    | inr _ => rw [hv] at hanc; cases hanc
    | inl u =>
      have hv_eq : v = R.origVert S_split u :=
        (R.eVert S_split).symm.injective (hv.trans (by rw [R.origVert_apply, (R.eVert S_split).symm_apply_apply]))
      have hhw : R.hostOf S_split w = R.origHost u := by rw [← hh, hv_eq, R.hostOf_orig]
      have hmem : w ∈ Finset.univ.filter fun v' => R.hostOf S_split v' = R.origHost u :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhw⟩
      rw [hfib_orig u, Finset.mem_singleton] at hmem; exact hv_eq.trans hmem.symm
  · intro v hanc
    dsimp only [isAnchor, outExtDeg] at hanc ⊢
    cases hv : (R.eVert S_split).symm v with
    | inr _ => rfl
    | inl u => rw [hv] at hanc; exact hExtFrz u hanc
  · intro u
    refine ⟨R.hostOf_orig S_split u, ?_, houtExt_orig u, hdeg_orig u⟩
    dsimp only [isAnchor]; rw [R.origVert_apply, (R.eVert S_split).symm_apply_apply]
  · intro h
    cases hh : R.eHost.symm h with
    | inl u =>
      have heq : h = R.origHost u := R.eHost.symm.injective (hh.trans (by rw [R.origHost_apply, R.eHost.symm_apply_apply]))
      rw [heq, hfib_orig u, Finset.card_singleton]; exact hS_split
    | inr ui =>
      rcases ui with ⟨u, i⟩
      have heq : h = R.eHost (Sum.inr ⟨u, i⟩) := R.eHost.symm.injective (hh.trans (R.eHost.symm_apply_apply _).symm)
      rw [heq, hfib_relay u i, Finset.card_map, Finset.card_fin]
  · intro h
    cases hh : R.eHost.symm h with
    | inl u =>
      have heq : h = R.origHost u := R.eHost.symm.injective (hh.trans (by rw [R.origHost_apply, R.eHost.symm_apply_apply]))
      rw [if_pos ⟨u, heq.symm⟩, heq, hfib_orig u, Finset.sum_singleton, hdeg_orig u, hRoot u]; exact le_rfl
    | inr ui =>
      rcases ui with ⟨u, i⟩
      have heq : h = R.eHost (Sum.inr ⟨u, i⟩) := R.eHost.symm.injective (hh.trans (R.eHost.symm_apply_apply _).symm)
      have hnot : h ∉ Set.range R.origHost := by
        rintro ⟨u', hu'⟩; rw [heq, R.origHost_apply] at hu'; have := R.eHost.injective hu'; cases this
      rw [if_neg hnot, heq, hfib_relay u i, Finset.sum_map]
      have hrr : R.relayRoot (R.eHost (Sum.inr ⟨u, i⟩)) = u := by
        dsimp only [RelayData.relayRoot]; rw [R.eHost.symm_apply_apply]
      rw [hrr]
      have hsum_eq : (∑ s : Fin S_split, deg (R.eVert S_split (Sum.inr ⟨u, i, s⟩))) =
          2 * R.subW u i := by
        simp_rw [hdeg_relay u i]
        rw [← Finset.mul_sum, (balanced_mod_sq_bound (R.subW u i) S_split hS_split).1]
      exact hsum_eq.le.trans (Nat.mul_le_mul_left 2 (hsubW_le u i))
  · exact R.eval_preserve K nExt S_split hS_split extDeg extWire outExtDeg houtExt_orig
      deg wire hInt hExt portEdge
      (fun u p => (hwire_ext (R.origVert S_split u) _).trans (congrArg Sum.inr (houtExtWire_orig u p)))
      hwire_int

end SimpleOmega94.CompressionPrep

/-! ## Top-Level Theorem Matching `SimpleOmega94.compression_prep` -/

open SimpleOmega94

theorem solution :
    -- =========================================================================
    -- PART 1: Greedy proper coloring of `Γ^R` in `(g + 1)^R` colors
    -- =========================================================================
    (∀ (numHost g R numCols : ℕ), (g + 1) ^ R ≤ numCols →
      ∀ (adj : Fin numHost → Fin numHost → Bool),
        (∀ u v, adj u v = adj v u) →
        (∀ u, adj u u = false) →
        (∀ u, (Finset.univ.filter fun v => adj u v = true).card ≤ g) →
        let walkReach : ℕ → Fin numHost → Fin numHost → Prop :=
          Nat.rec (fun u v => u = v)
            (fun _ prev u v => prev u v ∨ ∃ w, prev u w ∧ adj w v = true)
        ∃ col : Fin numHost → Fin numCols,
          ∀ u v, u ≠ v → walkReach R u v → col u ≠ col v) ∧
    -- =========================================================================
    -- PART 2: Binary relay-tree degree-≤ 4 reduction & canonical bundling
    -- =========================================================================
    (∀ (K : Type) [Field K] (nExt H E D_rel S_split : ℕ),
      1 ≤ D_rel → 1 ≤ S_split →
      ∀ (isFrozen : Fin H → Bool)
        (extDeg : Fin H → ℕ)
        (extWire : ∀ v : Fin H, Fin (extDeg v) → Fin nExt)
        (_hExtInj : ∀ v₁ p₁ v₂ p₂, extWire v₁ p₁ = extWire v₂ p₂ →
          (⟨v₁, p₁⟩ : Σ v, Fin (extDeg v)) = ⟨v₂, p₂⟩)
        (_hExtFrz : ∀ v, isFrozen v = false → extDeg v = 0)
        (src dst : Fin E → Fin H)
        (width : Fin E → ℕ)
        (isKeep : Fin E → Bool)
        (_hKeepSimple : ∀ e, isKeep e = true → src e ≠ dst e)
        (_hKeepUnique : ∀ e₁ e₂, isKeep e₁ = true → isKeep e₂ = true →
          ((src e₁ = src e₂ ∧ dst e₁ = dst e₂) ∨ (src e₁ = dst e₂ ∧ dst e₁ = src e₂)) →
          e₁ = e₂)
        (_hKeepDeg : ∀ v : Fin H,
          (Finset.univ.filter fun e => isKeep e = true ∧ (src e = v ∨ dst e = v)).card ≤ 3)
        (_hRelDeg : ∀ v : Fin H,
          (Finset.univ.filter fun e => isKeep e = false ∧ src e = v).card +
          (Finset.univ.filter fun e => isKeep e = false ∧ dst e = v).card ≤ D_rel),
        let relWidth (v : Fin H) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ src e = v), width e) +
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false ∧ dst e = v), width e)
        let keepWidth (v : Fin H) : ℕ :=
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ src e = v), width e) +
          (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true ∧ dst e = v), width e)
        let L_t : ℕ := 1 + Nat.clog 2 D_rel
        ∃ (numHost : ℕ) (adj : Fin numHost → Fin numHost → Bool)
          (origHost : Fin H ↪ Fin numHost)
          (relayRoot : Fin numHost → Fin H),
          numHost ≤ H * (1 + 2 * D_rel) ∧
          (∀ h₁ h₂, adj h₁ h₂ = adj h₂ h₁) ∧
          (∀ h₁, adj h₁ h₁ = false) ∧
          (∀ h₁, (Finset.univ.filter fun h₂ => adj h₁ h₂ = true).card ≤ 4) ∧
          (∀ v : Fin H, relayRoot (origHost v) = v) ∧
          (∀ (numCols : ℕ) (col : Fin numHost → Fin numCols),
            (∀ h₁ h₂, h₁ ≠ h₂ →
              (adj h₁ h₂ = true ∨ ∃ h₀, adj h₁ h₀ = true ∧ adj h₀ h₂ = true) →
              col h₁ ≠ col h₂) →
            ∀ (locCap : ℕ), S_split ≤ locCap →
              ∃ (numVerts numIntEdges : ℕ)
                (deg : Fin numVerts → ℕ)
                (wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt)
                (hInt : ∀ e : Fin numIntEdges,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card ≤ 2)
                (hIntPos : ∀ e : Fin numIntEdges,
                  1 ≤ (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inl e).card)
                (hExt : ∀ b : Fin nExt,
                  (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
                    wire vp.1 vp.2 = Sum.inr b).card ≤ 1)
                (hostOf : Fin numVerts → Fin numHost)
                (locIdx : Fin numVerts → Fin locCap)
                (isAnchor : Fin numVerts → Bool)
                (outExtDeg : Fin numVerts → ℕ)
                (inBundleW : Fin numVerts → Fin numVerts → ℕ)
                (origVert : Fin H ↪ Fin numVerts),
                -- Canonical host & bundling invariants matching `local_arity_concentration`
                (∀ v w, hostOf v = hostOf w → locIdx v = locIdx w → v = w) ∧
                (∀ v p b, wire v p = Sum.inr b → isAnchor v = true) ∧
                (∀ v w, isAnchor v = true → hostOf v = hostOf w → v = w) ∧
                (∀ v, isAnchor v = false → outExtDeg v = 0) ∧
                (∀ u v, inBundleW u v = inBundleW v u) ∧
                (∀ u, inBundleW u u = 0) ∧
                (∀ u v, 0 < inBundleW u v →
                  hostOf u = hostOf v ∨ adj (hostOf u) (hostOf v) = true) ∧
                (∀ v, deg v = outExtDeg v + ∑ u : Fin numVerts, inBundleW v u) ∧
                (∀ v (p : Fin (deg v)), p.1 < outExtDeg v ↔ ∃ b, wire v p = Sum.inr b) ∧
                (∀ (v u : Fin numVerts) (j : ℕ), j < inBundleW v u →
                  ∃ (e : Fin numIntEdges) (pv : Fin (deg v)) (pu : Fin (deg u)),
                    pv.1 = outExtDeg v +
                      (∑ u' ∈ Finset.univ.filter (fun u' =>
                        (col (hostOf u')).1 * locCap + (locIdx u').1 <
                        (col (hostOf u)).1 * locCap + (locIdx u).1),
                        inBundleW v u') + j ∧
                    pu.1 = outExtDeg u +
                      (∑ v' ∈ Finset.univ.filter (fun v' =>
                        (col (hostOf v')).1 * locCap + (locIdx v').1 <
                        (col (hostOf v)).1 * locCap + (locIdx v).1),
                        inBundleW u v') + j ∧
                    wire v pv = Sum.inl e ∧ wire u pu = Sum.inl e) ∧
                (∀ v₁ p₁ v₂ p₂ e,
                  wire v₁ p₁ = Sum.inl e → wire v₂ p₂ = Sum.inl e →
                  hostOf v₁ = hostOf v₂ ∨ adj (hostOf v₁) (hostOf v₂) = true) ∧
                -- Structural size, degree, and squared-degree bounds
                (∀ v : Fin H, hostOf (origVert v) = origHost v ∧
                  isAnchor (origVert v) = isFrozen v ∧
                  outExtDeg (origVert v) = extDeg v ∧
                  deg (origVert v) = extDeg v + keepWidth v + relWidth v) ∧
                (∀ h : Fin numHost,
                  (Finset.univ.filter fun v => hostOf v = h).card ≤ S_split) ∧
                (∀ h : Fin numHost,
                  (∑ v ∈ Finset.univ.filter fun v => hostOf v = h, deg v) ≤
                    if h ∈ Set.range origHost then
                      extDeg (relayRoot h) + keepWidth (relayRoot h) + relWidth (relayRoot h)
                    else 2 * relWidth (relayRoot h)) ∧
                (∑ v : Fin numVerts, deg v) ≤
                  (∑ v : Fin H, extDeg v) +
                  2 * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = true), width e) +
                  (4 * L_t + 2) * (∑ e ∈ Finset.univ.filter (fun e => isKeep e = false), width e) ∧
                (∑ v : Fin numVerts, (deg v) ^ 2) ≤
                  (∑ v : Fin H, (extDeg v + keepWidth v + relWidth v) ^ 2) +
                  (4 * L_t * (∑ v : Fin H, (relWidth v) ^ 2)) / S_split +
                  16 * L_t * (∑ v : Fin H, relWidth v) +
                  8 * S_split * numHost ∧
                -- Exact table-preserving evaluation (relay vertices are pure `{0, 1}` identity tables)
                ∃ (portPerm : ∀ (v : Fin H),
                    Fin (deg (origVert v)) ≃
                      Fin (extDeg v) ⊕
                      (Σ' (e : Fin E) (_ : src e = v), Fin (width e)) ⊕
                      (Σ' (e : Fin E) (_ : dst e = v), Fin (width e)))
                  (relayTable : ∀ (v : Fin numVerts), v ∉ Set.range origVert →
                    (Fin (deg v) → Bool) → K),
                  (∀ v hv y, relayTable v hv y = 0 ∨ relayTable v hv y = 1) ∧
                  ∀ (table : ∀ v : Fin H,
                      (Fin (extDeg v) → Bool) →
                      ((e : Fin E) → src e = v → Fin (width e) → Bool) →
                      ((e : Fin E) → dst e = v → Fin (width e) → Bool) → K),
                    let Nout : TensorNet K nExt :=
                      { numVerts := numVerts
                        numIntEdges := numIntEdges
                        deg := deg
                        wire := wire
                        int_deg_le_two := hInt
                        ext_deg_le_one := hExt
                        table := fun v y =>
                          if hv : v ∈ Set.range origVert then
                            let v₀ := Classical.choose hv
                            have hveq : origVert v₀ = v := Classical.choose_spec hv
                            let y' : Fin (deg (origVert v₀)) → Bool := fun p =>
                              y (Fin.cast (congrArg deg hveq) p)
                            table v₀
                              (fun p => y' ((portPerm v₀).symm (Sum.inl p)))
                              (fun e he b => y' ((portPerm v₀).symm (Sum.inr (Sum.inl ⟨e, he, b⟩))))
                              (fun e he b => y' ((portPerm v₀).symm (Sum.inr (Sum.inr ⟨e, he, b⟩))))
                          else relayTable v hv y }
                    ∀ x : Fin nExt → Bool,
                      Nout.eval x =
                        ∑ assign : (e : Fin E) → Fin (width e) → Bool,
                          ∏ v : Fin H,
                            table v (fun p => x (extWire v p))
                              (fun e _ b => assign e b)
                              (fun e _ b => assign e b))) ∧
    -- =========================================================================
    -- PART 3: Seat-table modular network compiler (`AbstractSeatModNet`)
    -- =========================================================================
    (∀ (K : Type) [Field K] (nExt K_seat : ℕ)
      (u_seat : Fin K_seat → ℕ)
      (W_seat : ∀ r : Fin K_seat, (Fin (u_seat r) → Bool) → K)
      (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
      (modKind : Mod → Option (Fin K_seat))
      (trivArity : Mod → ℕ)
      (trivNet : ∀ m : Mod, TensorNet K (trivArity m))
      (_hTriv : ∀ m : Mod, (trivNet m).isTrivalent),
      let arity (m : Mod) : ℕ :=
        match modKind m with
        | none => trivArity m
        | some r => u_seat r
      let modEval (m : Mod) : (Fin (arity m) → Bool) → K :=
        match h : modKind m with
        | none => fun y => (trivNet m).eval (fun p => y (Fin.cast (by simp [arity, h]) p))
        | some r => fun y => W_seat r (fun p => y (Fin.cast (by simp [arity, h]) p))
      let modBaseSize (m : Mod) : ℕ :=
        match modKind m with
        | none => (trivNet m).numVerts + (trivNet m).numIntEdges
        | some _ => 1
      ∀ (wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin nExt),
        ∃ N : TensorNet K nExt,
          (∀ v : Fin N.numVerts,
            N.deg v ≤ 3 ∨
            ∃ (r : Fin K_seat) (hdeg : N.deg v = u_seat r),
              ∀ y : Fin (N.deg v) → Bool,
                N.table v y = W_seat r (fun q => y (Fin.cast hdeg.symm q))) ∧
          (∀ x : Fin nExt → Bool,
            N.eval x =
              ∑ assign : IntVar → Bool,
                ∏ m : Mod, modEval m (fun p => Sum.elim assign x (wire m p))) ∧
          N.size ≤ (∑ m : Mod, (modBaseSize m + 3 * arity m)) + Fintype.card IntVar + nExt) ∧
    -- =========================================================================
    -- PART 4: Trivalent arithmetic, sum-tree, and first-good-candidate selector
    -- =========================================================================
    (∃ C_arith : ℕ, 1 ≤ C_arith ∧
      ∀ (K : Type) [Field K],
        -- (4a) `B`-bit addition indicator: `a + b = c`
        (∀ B : ℕ,
          let addFun : (Fin (3 * B) → Bool) → K := fun x =>
            let a : Fin B → Bool := fun i => x ⟨i.1, by omega⟩
            let b : Fin B → Bool := fun i => x ⟨B + i.1, by omega⟩
            let c : Fin B → Bool := fun i => x ⟨2 * B + i.1, by omega⟩
            if bitsToNat a + bitsToNat b = bitsToNat c then 1 else 0
          netVol K addFun ≤ C_arith * (B + 1)) ∧
        -- (4b) `B`-bit `≤` comparison indicator: `out = decide (a ≤ b)`
        (∀ B : ℕ,
          let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
            let a : Fin B → Bool := fun i => x ⟨i.1, by omega⟩
            let b : Fin B → Bool := fun i => x ⟨B + i.1, by omega⟩
            let out : Bool := x ⟨2 * B, by omega⟩
            if out = decide (bitsToNat a ≤ bitsToNat b) then 1 else 0
          netVol K leFun ≤ C_arith * (B + 1)) ∧
        -- (4c) `P`-input `B`-bit binary-tree sum indicator: `∑ i, a i = tot`
        (∀ P B : ℕ,
          let sumTreeFun : (Fin ((P + 1) * B) → Bool) → K := fun x =>
            let a (i : Fin P) : Fin B → Bool :=
              fun b => x ⟨i.1 * B + b.1, by
                have h1 : (i.1 + 1) * B ≤ (P + 1) * B :=
                  Nat.mul_le_mul_right B (by omega)
                rw [Nat.add_mul, one_mul] at h1
                omega⟩
            let tot : Fin B → Bool := fun b => x ⟨P * B + b.1, by
              rw [Nat.add_mul, one_mul]; omega⟩
            if (∑ i : Fin P, bitsToNat (a i)) = bitsToNat tot then 1 else 0
          netVol K sumTreeFun ≤ C_arith * (P + 1) * (B + 1)) ∧
        -- (4d) `C_cand`-candidate `L_c`-bit lexicographically-first-good selector
        (∀ C_cand L_c : ℕ,
          let firstGoodFun : (Fin (C_cand + L_c) → Bool) → K := fun x =>
            let good (j : Fin C_cand) : Bool := x ⟨j.1, by omega⟩
            let idx : ℕ := bitsToNat (fun b : Fin L_c => x ⟨C_cand + b.1, by omega⟩)
            if hlt : idx < C_cand then
              if good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false then 1
              else 0
            else 0
          netVol K firstGoodFun ≤ C_arith * (C_cand + 1) * (L_c + 1))) ∧
    -- =========================================================================
    -- PART 5: Wide active-chunk bijection router (arbitrary `N_src, N_dst`)
    -- =========================================================================
    (∀ (K : Type) [Field K] (a : ℕ) (C ζ : ℝ), 2 ≤ a → 0 < C → 0 < ζ →
      (∀ (h w : ℕ), 1 ≤ h → h ^ a ≤ w →
        let bijFun : (Fin (2 ^ h * (2 * w)) → Bool) → K := fun input =>
          let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
          let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
          @ite K (∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i))
            (Classical.propDecidable _) 1 0
        (netVol K bijFun : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
      ∃ C_rt : ℝ, 0 < C_rt ∧
        ∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            @ite K
              (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1)
              (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) := by
  refine ⟨SimpleOmega94.CompressionPrep.greedy_power_coloring,
    SimpleOmega94.CompressionPrep.relay_tree_degree_reduction,
    SimpleOmega94.CompressionPrep.seat_mod_net_compile,
    ⟨4100, by omega, fun K _ => ⟨?_, ?_, ?_, ?_⟩⟩,
    ?_⟩
  · intro B
    exact (SimpleOmega94.CompressionPrep.addFun_vol_le K B).trans (by omega)
  · intro B
    exact (SimpleOmega94.CompressionPrep.leFun_vol_le K B).trans (by omega)
  · intro P B
    exact SimpleOmega94.CompressionPrep.sumTreeFun_vol_le K P B
  · intro C_cand L_c
    exact (SimpleOmega94.CompressionPrep.firstGoodFun_vol_le K C_cand L_c).trans (by nlinarith)
  · intro K _ a C ζ ha hC hζ hBij
    have hBij' : ∀ (h w : ℕ), 1 ≤ h → h ^ a ≤ w →
        let bijFun : (Fin (2 ^ h * (2 * w)) → Bool) → K := fun input =>
          let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
          let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
          if ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i) then 1 else 0
        (netVol K bijFun : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ := by
      intro h w hh hw
      have h0 := hBij h w hh hw
      have hfun : (fun input : Fin (2 ^ h * (2 * w)) → Bool =>
          let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
          let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
          @ite K (∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i))
            (Classical.propDecidable _) 1 0) =
          (fun input : Fin (2 ^ h * (2 * w)) → Bool =>
          let src (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
          let dst (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
            input (finProdFinEquiv (i, ⟨w + b.1, by omega⟩))
          if ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h), ∀ i, dst i = src (π i) then 1 else 0) := by
        funext input; dsimp only; split_ifs <;> rfl
      rwa [← hfun]
    obtain ⟨C_rt, hCrt, hRes⟩ := SimpleOmega94.CompressionPrep.wide_chunk_router K a C ζ ha hC hζ hBij'
    refine ⟨C_rt, hCrt, fun N_src N_dst w hw => ?_⟩
    have h1 := hRes N_src N_dst w hw
    have hfun2 : (fun input : Fin ((N_src + N_dst) * (w + 1)) → Bool =>
        let act_out (i : Fin N_src) : Bool :=
          input ⟨i.1 * (w + 1), by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
          input ⟨i.1 * (w + 1) + 1 + b.1, by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let act_in (j : Fin N_dst) : Bool :=
          input ⟨(N_src + j.1) * (w + 1), by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
          input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        @ite K
          (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
            ∀ i, pay_in (e i).1 = pay_out i.1)
          (Classical.propDecidable _) 1 0) =
        (fun input : Fin ((N_src + N_dst) * (w + 1)) → Bool =>
        let act_out (i : Fin N_src) : Bool :=
          input ⟨i.1 * (w + 1), by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
          input ⟨i.1 * (w + 1) + 1 + b.1, by
            have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
            have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let act_in (j : Fin N_dst) : Bool :=
          input ⟨(N_src + j.1) * (w + 1), by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
          input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
            have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at this; omega⟩
        if ∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
            ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0) := by
      funext input; dsimp only; split_ifs <;> rfl
    rwa [hfun2]

