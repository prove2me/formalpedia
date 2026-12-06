-- Prove2me | solution 1 for CombOpt.MinCostFlow.feasible_flow_iff_cut_condition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:12:11.651148+00:00
-- url     : https://prove2.me/submissions/e6c16bb5-8310-4432-8462-019bda9fad9e

import Mathlib
import Definitions.hex_2f.hex_f3.Def_CombOpt_MinCostFlow_Digraph_netInflow
import Definitions.hex_ef.hex_a1.Def_CombOpt_MinCostFlow_Digraph_delta
import Definitions.hex_c6.hex_41.Def_CombOpt_MinCostFlow_IsIntegralExt
import Theorems.hex_61.hex_c2.Thm_CombOpt_Circulation_theorem_3_17
open CombOpt.MinCostFlow
namespace DemandFlow
open CombOpt.Circulation

private def network {V E : Type*} (G : Digraph V E) : MultiDigraph (Option V) (E ⊕ V) where
  tail := Sum.elim (fun e => some (G.tail e)) some
  head := Sum.elim (fun e => some (G.head e)) (fun _ => none)

private lemma vertex {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Digraph V E) (f : E → ℝ) (b : V → ℝ) (v : V) :
    excess (network G) (Sum.elim f b) (some v) = G.netInflow f v - b v := by
  classical
  simp only [excess,Digraph.netInflow,Finset.sum_filter,Fintype.sum_sum_type]; simp [network]; ring

private lemma hub {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Digraph V E) (f : E → ℝ) (b : V → ℝ) :
    excess (network G) (Sum.elim f b) none = ∑ v, b v := by
  classical
  simp only [excess,Finset.sum_filter,Fintype.sum_sum_type]; simp [network]

private def side {V : Type*} [Fintype V] [DecidableEq V] (Q : Finset (Option V)) : Finset V := Finset.univ.filter fun v => some v ∈ Q

private lemma cast_sum {V : Type*} (A : Finset V) (b : V → ℝ) : (∑ v ∈ A, (b v : EReal)) = ((∑ v ∈ A, b v : ℝ) : EReal) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert v A h ih => simp [h,ih,EReal.coe_add]

private lemma cut {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : Digraph V E) (Q : Finset (Option V)) (w : E → EReal) (b : V → ℝ) :
    ∑ e ∈ delta (network G) Q, Sum.elim w (fun v => (b v : EReal)) e =
      (∑ e ∈ G.delta (side Q), w e) + (if none ∈ Q then 0 else ((∑ v ∈ side Q, b v : ℝ) : EReal)) := by
  classical
  by_cases h : none ∈ Q
  · simp only [delta,Digraph.delta,Finset.sum_filter,Fintype.sum_sum_type]; simp [network,side,h]
    apply Finset.sum_congr rfl; intro e _; by_cases c : some (G.tail e) ∈ Q ∧ some (G.head e) ∉ Q <;> simp [c]
  · rw [if_neg h,← cast_sum]; simp only [delta,Digraph.delta,side,Finset.sum_filter,Fintype.sum_sum_type]; simp [network,h]
    apply congrArg (· + _); rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro e _
    by_cases c : some (G.tail e) ∈ Q ∧ some (G.head e) ∉ Q <;> simp [c]

end DemandFlow

open CombOpt.Circulation DemandFlow

theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Digraph V E) (b : V → ℝ) (hb : ∑ v, b v = 0) (l u : E → EReal)
    (hl : ∀ e, l e ≠ ⊤) (hu : ∀ e, u e ≠ ⊥) (hlu : ∀ e, l e ≤ u e) :
    ((∃ x : E → ℝ, (∀ v, G.netInflow x v = b v) ∧ ∀ e, l e ≤ (x e : EReal) ∧ (x e : EReal) ≤ u e) ↔
        ∀ A : Finset V, ((∑ v ∈ A, b v : ℝ) : EReal) + ∑ e ∈ G.delta A, l e ≤ ∑ e ∈ G.delta Aᶜ, u e) ∧
      ((∀ v, ∃ k : ℤ, b v = k) → (∀ e, IsIntegralExt (l e)) → (∀ e, IsIntegralExt (u e)) →
        ((∃ x : E → ℝ, (∀ e, ∃ k : ℤ, x e = k) ∧ (∀ v, G.netInflow x v = b v) ∧ ∀ e, l e ≤ (x e : EReal) ∧ (x e : EReal) ≤ u e) ↔
          ∀ A : Finset V, ((∑ v ∈ A, b v : ℝ) : EReal) + ∑ e ∈ G.delta A, l e ≤ ∑ e ∈ G.delta Aᶜ, u e)) := by
  classical
  let L := Sum.elim l (fun v => (b v : EReal)); let U := Sum.elim u (fun v => (b v : EReal))
  let N := network G
  have low (i) : L i ≠ ⊤ := by cases i with | inl e => exact hl e | inr v => exact EReal.coe_ne_top _
  have high (i) : U i ≠ ⊥ := by cases i with | inl e => exact hu e | inr v => exact EReal.coe_ne_bot _
  have order (i) : L i ≤ U i := by cases i with | inl e => exact hlu e | inr v => exact le_rfl
  obtain ⟨realLP,intLP⟩ := CombOpt.Circulation.theorem_3_17 N L U low high order
  have compl (Q : Finset (Option V)) : side Qᶜ = (side Q)ᶜ := by ext v; simp [side]
  have cuts : (∀ Q, ∑ e ∈ delta N Q, L e ≤ ∑ e ∈ delta N Qᶜ, U e) ↔
      ∀ A : Finset V, ((∑ v ∈ A, b v : ℝ) : EReal) + ∑ e ∈ G.delta A, l e ≤ ∑ e ∈ G.delta Aᶜ, u e := by
    constructor
    · intro h A; let Q := A.image some
      have eq : side Q = A := by ext v; simp [Q,side]
      have hq : none ∉ Q := by simp [Q]
      have hc := h Q
      change ∑ e ∈ delta (network G) Q, Sum.elim l (fun v => (b v : EReal)) e ≤ ∑ e ∈ delta (network G) Qᶜ, Sum.elim u (fun v => (b v : EReal)) e at hc
      rw [cut,cut,compl,eq] at hc; simpa [hq,add_comm] using hc
    · intro h Q; change ∑ e ∈ delta (network G) Q, Sum.elim l (fun v => (b v : EReal)) e ≤ ∑ e ∈ delta (network G) Qᶜ, Sum.elim u (fun v => (b v : EReal)) e
      rw [cut,cut,compl]; by_cases hq : none ∈ Q
      · simp only [hq,Finset.mem_compl,not_true_eq_false,ite_false,ite_true,add_zero]
        have balance := (side Q).sum_add_sum_compl b
        rw [hb] at balance
        have c : ∑ v ∈ (side Q)ᶜ, b v = -(∑ v ∈ side Q, b v) := by linarith
        rw [c,EReal.coe_neg,← sub_eq_add_neg]; apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mpr
        simpa [add_comm] using h (side Q)
      · simpa [hq,add_comm] using h (side Q)
  have lift (x : E → ℝ) (bal : ∀ v, G.netInflow x v = b v) (bd : ∀ e, l e ≤ (x e : EReal) ∧ (x e : EReal) ≤ u e) :
      IsCirculation N (Sum.elim x b) ∧ ∀ i, L i ≤ ((Sum.elim x b i : ℝ) : EReal) ∧ ((Sum.elim x b i : ℝ) : EReal) ≤ U i := by
    refine ⟨fun v => ?_,fun i => ?_⟩
    · cases v with | none => exact (hub G x b).trans hb | some v => simp [N,vertex,bal]
    · cases i with | inl e => exact bd e | inr v => exact ⟨le_rfl,le_rfl⟩
  have project (y : E ⊕ V → ℝ) (bal : IsCirculation N y) (bd : ∀ i, L i ≤ (y i : EReal) ∧ (y i : EReal) ≤ U i) :
      ∀ v, G.netInflow (fun e => y (.inl e)) v = b v := by
    have eq : y = Sum.elim (fun e => y (.inl e)) b := by
      funext i; cases i with
      | inl e => rfl
      | inr v => exact EReal.coe_eq_coe_iff.mp ((bd (.inr v)).2.antisymm (bd (.inr v)).1)
    intro v; have z := bal (some v); rw [eq] at z; exact sub_eq_zero.mp ((vertex G _ _ v).symm.trans z)
  constructor
  · constructor
    · rintro ⟨x,bal,bd⟩; exact cuts.mp (realLP.mp ⟨_,lift x bal bd⟩)
    · intro h; obtain ⟨y,bal,bd⟩ := realLP.mpr (cuts.mpr h); exact ⟨_,project y bal bd,fun e => bd (.inl e)⟩
  · intro ib il iu
    have il' : IsIntegralBound L := by intro i; cases i with | inl e => exact il e | inr v => exact fun _ _ => (ib v).imp fun k hk => congrArg Real.toEReal hk
    have iu' : IsIntegralBound U := by intro i; cases i with | inl e => exact iu e | inr v => exact fun _ _ => (ib v).imp fun k hk => congrArg Real.toEReal hk
    constructor
    · rintro ⟨x,ix,bal,bd⟩; apply cuts.mp; apply (intLP il' iu').mp
      exact ⟨_,fun i => by cases i with | inl e => exact ix e | inr v => exact ib v,lift x bal bd⟩
    · intro h; obtain ⟨y,iy,bal,bd⟩ := (intLP il' iu').mpr (cuts.mpr h); exact ⟨_,fun e => iy (.inl e),project y bal bd,fun e => bd (.inl e)⟩
