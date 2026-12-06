-- Prove2me | solution 1 for CombOpt.MinCostFlow.optimal_iff_no_negative_incrementing_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:27:21.959554+00:00
-- url     : https://prove2.me/submissions/6566b811-def2-4f7e-a7f1-5342164158d6

import Mathlib
import Definitions.hex_58.hex_cf.Def_CombOpt_MinCostFlow_Digraph_IsOptimalFlow
import Definitions.hex_23.hex_b8.Def_CombOpt_MinCostFlow_Digraph_Circuit_cost
import Definitions.hex_bd.hex_8a.Def_CombOpt_MinCostFlow_Digraph_Circuit_IsIncrementing
import Theorems.hex_3b.hex_4e.Thm_CombOpt_ShortestPath_theorem_2_12
import Theorems.hex_14.hex_e3.Thm_CombOpt_MinCostFlow_optimal_iff_reduced_cost_conditions
open CombOpt
private lemma path_nodes {V D : Type*} (H : ShortestPath.Digraph V D) {a b} {p : List D} (walk : H.IsDipath a p b) : a :: p.map H.head = p.map H.tail ++ [b] := by
  induction walk with
  | nil => rfl
  | cons e p he _ ih => simpa [he] using congrArg (List.cons (H.tail e)) ih

private lemma indexed_walk {V D : Type*} (H : ShortestPath.Digraph V D) {a} {p : List D} (walk : H.IsDicircuit a p) :
    ∃ v : Fin (p.length+1) → V, v 0 = v (Fin.last _) ∧ Function.Injective (fun i : Fin p.length => v i.castSucc) ∧
    ∀ i : Fin p.length, H.tail (p.get i) = v i.castSucc ∧ H.head (p.get i) = v i.succ := by
  have eq := path_nodes H walk.1
  let v (i : Fin (p.length+1)) := (p.map H.tail ++ [a])[i.val]'(by simp; omega)
  have first (i : Fin p.length) : v i.castSucc = H.tail (p.get i) := by simp [v,List.getElem_append_left,i.isLt,List.get_eq_getElem]
  have alt (i : Fin (p.length+1)) : v i = (a::p.map H.head)[i.val]'(by simp; omega) := by simp only [v,eq]
  refine ⟨v,?_,?_,fun i => ⟨(first i).symm,?_⟩⟩
  · rw [alt]; simp [v,List.getElem_append_right]
  · intro i j he; change v i.castSucc = v j.castSucc at he; rw [first,first] at he; apply Fin.ext; let u : Fin (p.map H.tail).length := ⟨i.val,by simpa using i.isLt⟩; let w : Fin (p.map H.tail).length := ⟨j.val,by simpa using j.isLt⟩; have eq : u = w := (List.nodup_iff_injective_getElem.mp walk.2.2.2) (by simpa [u,w,List.get_eq_getElem] using he); exact congrArg (fun t : Fin (p.map H.tail).length => t.val) eq
  · rw [alt]; simp [List.get_eq_getElem]

private def cyclicNext {n : ℕ} (i : Fin n) : Fin n := if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩
private lemma next_node {V : Type*} {n : ℕ} (v : Fin (n+1) → V) (cl : v 0 = v (Fin.last n)) (i : Fin n) : v (cyclicNext i).castSucc = v i.succ := by
  unfold cyclicNext; split_ifs with h
  · rfl
  · change v 0 = v i.succ; rw [cl]; congr 1; apply Fin.ext; simp; omega

private lemma flip_indices {n : ℕ} {i j : Fin n} (hij : cyclicNext i = j) (hji : cyclicNext j = i) : n ≤ 2 := by
  have h1 := congrArg Fin.val hij; have h2 := congrArg Fin.val hji; unfold cyclicNext at h1 h2; split_ifs at * <;> simp only at * <;> omega

private abbrev ArcSet {E : Type*} (allowed : E → Bool → Prop) := {q : E × Bool // allowed q.1 q.2}
private def oriented {V E : Type*} (G : MinCostFlow.Digraph V E) (allowed : E → Bool → Prop) : ShortestPath.Digraph V (ArcSet allowed) :=
  ⟨fun e => if e.val.2 then G.tail e.val.1 else G.head e.val.1,fun e => if e.val.2 then G.head e.val.1 else G.tail e.val.1⟩
private def signedCost {E : Type*} {allowed : E → Bool → Prop} (c : E → ℝ) (e : ArcSet allowed) := if e.val.2 then c e.val.1 else -c e.val.1

private lemma lift_negative {V E : Type*} (G : MinCostFlow.Digraph V E) (allowed : E → Bool → Prop) (c : E → ℝ)
    (neg : (oriented G allowed).HasNegativeDicircuit (signedCost c)) : ∃ C : G.Circuit, (∀ i, allowed (C.arc i) (C.forward i)) ∧ C.cost c < 0 := by
  classical
  obtain ⟨a,p,hp,neg⟩ := neg
  obtain ⟨v,cl,inj,inc⟩ := indexed_walk _ hp
  let arc (i : Fin p.length) := (p.get i).val.1
  let flag (i : Fin p.length) := (p.get i).val.2
  let val (i : Fin p.length) := signedCost c (p.get i)
  have total : ∑ i, val i < 0 := by
    convert neg using 1; change (∑ i, signedCost c (p.get i)) = (p.map (signedCost c)).sum
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp [List.get_eq_getElem]
  have arcs : Function.Injective arc := by
    intro i j eq; by_contra ne
    have opp : flag i ≠ flag j := by
      intro ff; apply ne; apply Fin.ext; have eq' : p.get i = p.get j := Subtype.ext (Prod.ext eq ff)
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp.2.2.1) (by simpa [List.get_eq_getElem] using eq'))
    have swapped {s t : Fin p.length} (e : arc s = arc t) (f : flag s ≠ flag t) : cyclicNext s = t := by
      apply inj; change v (cyclicNext s).castSucc = v t.castSucc; rw [next_node v cl,← (inc s).2,← (inc t).1]
      change (if flag s then G.head (arc s) else G.tail (arc s)) = (if flag t then G.tail (arc t) else G.head (arc t)); rw [e]; cases hs : flag s <;> cases ht : flag t <;> simp_all
    have bound := flip_indices (swapped eq opp) (swapped eq.symm (Ne.symm opp))
    have eqv : val i + val j = 0 := by change (if flag i then c (arc i) else -c (arc i)) + (if flag j then c (arc j) else -c (arc j)) = 0; rw [eq]; cases hi : flag i <;> cases hj : flag j <;> simp_all
    have cover : ({i,j} : Finset (Fin p.length)) = Finset.univ := by apply Finset.eq_univ_of_card; have different : i.val ≠ j.val := fun he => ne (Fin.ext he); simpa [ne] using (show 2 = p.length by omega)
    rw [← cover,Finset.sum_pair ne,eqv] at total; exact (lt_irrefl _ total)
  let C : G.Circuit := {length := p.length, one_le_length := List.length_pos_iff.mpr hp.2.1, node := v, arc := arc,forward := flag,closed := cl,arc_injective := arcs,
                         node_injective := by intro i j hi hj hh; exact congrArg Fin.castSucc (inj (a₁ := ⟨i.val,hi⟩) (a₂ := ⟨j.val,hj⟩) hh),
                         incident := by intro i; have h := inc i; change ((if flag i then G.tail (arc i) else G.head (arc i)) = _ ∧ (if flag i then G.head (arc i) else G.tail (arc i)) = _) at h; cases hf : flag i <;> simp_all}
  exact ⟨C,fun i => (p.get i).property,total⟩

namespace CycleOptimization
private def residual {E : Type*} (u : E → EReal) (x : E → ℝ) (e : E) (f : Bool) : Prop := if f then (x e : EReal) < u e else 0 < x e

private lemma residual_opt {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : MinCostFlow.Digraph V E) (b : V → ℝ) (u : E → EReal) (c x : E → ℝ) (hx : G.IsFeasibleFlow b u x)
    (op : G.IsOptimalFlow b u c x ↔ ∃ y : V → ℝ, G.SatisfiesOptimalityConditions u c x y)
    (short : ¬ (oriented G (residual u x)).HasNegativeDicircuit (signedCost c) → ∃ y, (oriented G (residual u x)).SatisfiesPotentialIneq (signedCost c) y) :
    G.IsOptimalFlow b u c x ↔ ¬∃ C : G.Circuit, C.IsIncrementing u x ∧ C.cost c < 0 := by
  constructor
  · intro o; obtain ⟨y,hy⟩ := op.mp o; rintro ⟨C,hi,neg⟩
    have arc (i) : y (C.node i.succ) - y (C.node i.castSucc) ≤ (if C.forward i then c (C.arc i) else -c (C.arc i)) := by
      cases h : C.forward i
      · obtain ⟨hh,ht⟩ := (C.incident i).2 h; rw [← ht,← hh]; simp only [Bool.false_eq_true,if_false]; have hrev : G.reducedCost c y (C.arc i) ≤ 0 := le_of_not_gt fun hgt => ((hi i).2 h).ne' ((hy _).2 hgt); unfold MinCostFlow.Digraph.reducedCost at hrev; linarith
      · obtain ⟨ht,hh⟩ := (C.incident i).1 h; rw [← hh,← ht]; simp only [if_true]; have hf : 0 ≤ G.reducedCost c y (C.arc i) := le_of_not_gt fun hlt => ((hi i).1 h).ne (((hy _).1 hlt).2); unfold MinCostFlow.Digraph.reducedCost at hf; linarith
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => arc i)
    have zero : ∑ i : Fin C.length, (y (C.node i.succ)-y (C.node i.castSucc)) = 0 := by
      rw [Finset.sum_sub_distrib]; have he := (Fin.sum_univ_succ (fun i => y (C.node i))).symm.trans (Fin.sum_univ_castSucc (fun i => y (C.node i))); rw [C.closed] at he; linarith
    rw [zero] at hh; exact neg.not_ge hh
  · intro nonneg; apply op.mpr
    obtain ⟨y,hy⟩ := short (by intro ng; obtain ⟨C,ok,neg⟩ := lift_negative G (residual u x) c ng; apply nonneg; refine ⟨C,fun i => ⟨?_,?_⟩,neg⟩ <;> intro h <;> simpa [residual,h] using ok i)
    refine ⟨y,fun e => ⟨?_,?_⟩⟩
    · intro neg; have he : (x e : EReal) = u e := le_antisymm (hx.2 e).2 (le_of_not_gt fun slack => by
        have hh := hy (⟨(e,true),slack⟩ : ArcSet (residual u x)); change y (G.head e) ≤ y (G.tail e) + c e at hh; unfold MinCostFlow.Digraph.reducedCost at neg; linarith)
      exact ⟨he ▸ EReal.coe_ne_top _,he⟩
    · intro pos; apply le_antisymm _ (hx.2 e).1; apply le_of_not_gt; intro hp
      have hh := hy (⟨(e,false),hp⟩ : ArcSet (residual u x)); change y (G.tail e) ≤ y (G.head e) + -c e at hh; unfold MinCostFlow.Digraph.reducedCost at pos; linarith
end CycleOptimization
theorem solution {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : CombOpt.MinCostFlow.Digraph V E) (b : V → ℝ) (u : E → EReal) (c : E → ℝ)
    (hb : ∑ v, b v = 0) (hu : ∀ e, 0 ≤ u e)
    (x : E → ℝ) (hx : G.IsFeasibleFlow b u x) :
    G.IsOptimalFlow b u c x ↔ ¬∃ C : G.Circuit, C.IsIncrementing u x ∧ C.cost c < 0 := by
  classical
  exact CycleOptimization.residual_opt G b u c x hx ((CombOpt.MinCostFlow.optimal_iff_reduced_cost_conditions G b u c hb hu).1 x hx) (CombOpt.ShortestPath.theorem_2_12 (oriented G (CycleOptimization.residual u x)) (signedCost c)).mpr
