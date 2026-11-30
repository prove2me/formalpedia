-- Prove2me | solution 1 for MetricTSPSublinear.alg91f_xp_num
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:03:19.263622+00:00
-- url     : https://prove2.me/submissions/76508706-0b5b-4987-958f-41f287f039e4

import Mathlib
import Definitions.hex_16.hex_d6.Def_CombOpt_SpanningTree_Graph
import Definitions.hex_c7.hex_61.Def_CombOpt_SpanningTree_Graph_IsCircuit
import Definitions.hex_a7.hex_49.Def_CombOpt_SpanningTree_Graph_IsForest
import Definitions.hex_98.hex_d3.Def_CombOpt_SpanningTree_Graph_IsSpanningTree
import Definitions.hex_fa.hex_6c.Def_CombOpt_SpanningTree_Graph_SpanConnected
import Definitions.hex_e9.hex_c5.Def_CombOpt_SpanningTree_Graph_Walk
import Definitions.hex_f3.hex_67.Def_CombOpt_SpanningTree_Graph_Walk_edges
import Definitions.hex_c2.hex_cd.Def_CombOpt_SpanningTree_Graph_Walk_support
import Definitions.hex_d9.hex_01.Def_DoublingMST_IsMSTOf
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_04.hex_18.Def_DoublingMST_completeGraph
import Definitions.hex_43.hex_fc.Def_DoublingMST_edgeCost
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_82.hex_40.Def_DoublingMST_treeWeight
import Definitions.hex_de.hex_56.Def_GraphMatching_basic
import Definitions.hex_21.hex_40.Def_KServer_tree_metric
import Definitions.hex_64.hex_e0.Def_MetricTSPSublinear_IsDominatedShortening
import Definitions.hex_9b.hex_8a.Def_MetricTSPSublinear_IsDualFeasible
import Definitions.hex_01.hex_59.Def_MetricTSPSublinear_IsRootedMSF
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_f3.hex_27.Def_MetricTSPSublinear_hull
import Definitions.hex_96.hex_4c.Def_MetricTSPSublinear_rootedKruskalE
import Definitions.hex_44.hex_ba.Def_MetricTSPSublinear_runWithEstimate
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist
import Definitions.hex_12.hex_c5.Def_MetricTSP_graph_cost
import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_46.hex_d3.Def_RandomGreedyMIS_basic
import Definitions.hex_d2.hex_15.Def_RandomGreedyMIS_matching
import Definitions.hex_7e.hex_47.Def_SublinearSteiner_Machine
import Definitions.hex_1f.hex_4d.Def_TreeCoverLB_WeightedTree
import Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
import Theorems.hex_fe.hex_62.Thm_MetricTSPSublinear_corollary_5_4
import Theorems.hex_31.hex_0f.Thm_MetricTSPSublinear_cutLP_weak_duality
import Theorems.hex_51.hex_4a.Thm_MetricTSPSublinear_lemma_4_3
import Theorems.hex_cd.hex_1f.Thm_MetricTSPSublinear_lemma_5_2
import Theorems.hex_92.hex_3b.Thm_MetricTSPSublinear_lemma_5_5
import Theorems.hex_a1.hex_36.Thm_MetricTSPSublinear_net_size_bound
import Theorems.hex_ee.hex_dc.Thm_MetricTSP_tour_of_connected
import Definitions.hex_dd.hex_20.Def_MetricTSPSublinear_alg91be
import Definitions.hex_8c.hex_4e.Def_MetricTSPSublinear_alg91f

section ASM0
-- from Solutions.C813.Tree

open scoped Classical

namespace MTSP813
open SimpleGraph MetricTSPSublinear

variable {n : ℕ}

abbrev graphOf (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))












end MTSP813

end ASM0


section ASM1
-- from Solutions.C813.Correct

open scoped Classical

namespace MTSP813



end MTSP813

end ASM1


section ASM2
-- from Solutions.C813.Main

open scoped Classical

namespace MTSP813
open MetricTSPSublinear

variable {n : ℕ}

def insideEdges (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  E.filter (fun e => ∀ z ∈ e, z ∈ F)

def crossPairs (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => s(p.1, p.2) ∈ E ∧ p.1 ∈ F ∧ p.2 ∉ F)

def Admissible (d : Fin n → Fin n → ℝ) (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) (o : Fin n)
    (lam r : ℝ) (t : Sym2 (Fin n) → ℝ) : Prop :=
  (∀ e, e ∉ insideEdges E F → t e = 0) ∧
  (∀ e ∈ E, 0 ≤ t e ∧ t e ≤ DoublingMST.edgeCost d e) ∧
  (∀ u ∈ F, ∀ v ∈ F, treeDist E t u v ≤ d u v) ∧
  (∀ v ∈ F, ∀ x ∉ F, treeDist E t v o ≤ d v x) ∧
  (∀ v ∈ F, treeDist E t v o ≤ lam * r)





end MTSP813

end ASM2


section ASM3
-- from Solutions.C814.Tree

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

variable {V : Type*} [Fintype V]

namespace RTree

variable (T : RTree V)

noncomputable def dist (m : V → ℕ) (u v : V) : ℕ := ∑ x ∈ symmDiff (T.anc u) (T.anc v), m x

variable {T}
























noncomputable def att (T : RTree V) (H : Finset V) (u : V) : V :=
  T.par^[Nat.find (show ∃ k, T.par^[k] u ∈ H ∨ T.par^[k] u = T.root from
    ⟨_, Or.inr (T.reach u).choose_spec⟩)] u





end RTree

end MTSP814E

end ASM3


section ASM4
-- from Solutions.C814.Union

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

variable {V : Type*} [Fintype V]




namespace RTree

variable (T : RTree V)

variable {T}





end RTree

end MTSP814E

end ASM4


section ASM5
-- from Solutions.C814.Correct

open scoped Classical

namespace MTSP814E



end MTSP814E

end ASM5


section ASM6
-- from Solutions.C814.Main

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E
open RTree

variable {V ι : Type*} [Fintype V] [Fintype ι]




def InD1 (T : RTree V) (F : ι → Finset V) (o : ι → V) (N c : ι → V → ℕ) (s : ι × V × ℕ) : Prop :=
  ∃ u ∈ F s.1, s.2.1 ∈ T.up (o s.1) u ∧
    ∑ y ∈ T.up (o s.1) u, c s.1 y < T.segIdx (N s.1) u s.2.1 s.2.2

def InD2 (T : RTree V) (H : Finset V) (F : ι → Finset V) (N : ι → V → ℕ) (m : V → ℕ)
    (s : ι × V × ℕ) : Prop :=
  ∃ u ∈ F s.1, s.2.1 ∈ T.up (T.att H u) u ∧
    ∑ y ∈ T.up (T.att H u) u, min (N s.1 y) (m y) < T.segIdx (N s.1) u s.2.1 s.2.2




section Frag

variable {T : RTree V} {F : ι → Finset V} {o : ι → V} {H : Finset V}


end Frag

end MTSP814E

end ASM6


section ASM7
-- from Solutions.L811.Bridge

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree SimpleGraph

variable {n : ℕ}

def edgeOf (T : RTree (Fin n)) (x : Fin n) : Sym2 (Fin n) := s(x, T.par x)

noncomputable def edges (T : RTree (Fin n)) : Finset (Sym2 (Fin n)) :=
  (Finset.univ.erase T.root).image (edgeOf T)

noncomputable def liftE (T : RTree (Fin n)) (f : Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x ≠ T.root ∧ edgeOf T x = e), f x

variable {T : RTree (Fin n)}






















end MTSP811E

end ASM7


section ASM8
-- from Solutions.L811.Main

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {ι : Type*} [Fintype ι]





end MTSP811E

end ASM8


section ASM9
-- from Solutions.GL.Tree

open scoped Classical

namespace MTSPGLE
open SimpleGraph

section TreeLem
variable {V : Type*} {G : SimpleGraph V}







end TreeLem

namespace WT
open TreeCoverLB

variable {X : Type*} (T : WeightedTree X)









end WT

end MTSPGLE

end ASM9


section ASM10
-- from Solutions.CC.CellTree

open scoped Classical

namespace MTSPCC
open SimpleGraph TreeCoverLB


section PTree
variable {N : ℕ} (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)

def graph : SimpleGraph (Fin (N + 1)) := SimpleGraph.fromRel (fun a b => a ≠ 0 ∧ par a = b)

noncomputable def wt (c : Fin (N + 1) → ℝ) (e : Sym2 (Fin (N + 1))) : ℝ :=
  ∑ x, if x ≠ 0 ∧ s(x, par x) = e then c x else 0

def anc (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (x : Fin (N + 1)) :
    List (Fin (N + 1)) :=
  if h : x = 0 then [] else x :: anc par hpar (par x)
termination_by x.val
decreasing_by exact hpar x h

include hpar




lemma adj_iff (a b : Fin (N + 1)) :
    (graph par).Adj a b ↔ (a ≠ 0 ∧ par a = b) ∨ (b ≠ 0 ∧ par b = a) := by
  simp only [graph, fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact (lt_irrefl a) (by have := hpar a h1; rwa [h2] at this)

lemma adj_par {x : Fin (N + 1)} (hx : x ≠ 0) : (graph par).Adj x (par x) :=
  (adj_iff par hpar _ _).mpr (Or.inl ⟨hx, rfl⟩)

lemma reach_zero (x : Fin (N + 1)) : (graph par).Reachable x 0 := by
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  by_cases hx : x = 0
  · rw [hx]
  · exact (adj_par par hpar hx).reachable.trans (ih _ (hpar x hx))

lemma s_ne {x z : Fin (N + 1)} (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) :
    s(x, par x) ≠ s(z, par z) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hxz h1
  · have a := hpar x hx
    have b := hpar z hz
    rw [h2] at a
    rw [← h1] at b
    exact lt_asymm a b

lemma edgeFinset_eq : (graph par).edgeFinset =
    (Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0)).image (fun x => s(x, par x)) := by
  ext e
  induction e with
  | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, adj_iff par hpar, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
      · exact ⟨a, h1, rfl⟩
      · exact ⟨b, h1, Sym2.eq_swap⟩
    · rintro ⟨x, hx, h⟩
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr ⟨hx, rfl⟩

lemma card_edgeSet : Nat.card (graph par).edgeSet = N := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, edgeFinset_eq par hpar, Finset.card_image_of_injOn]
  · rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  · intro x hx z hz h
    by_contra hxz
    exact s_ne par hpar (by simpa using hx) (by simpa using hz) hxz h

lemma isTree : (graph par).IsTree :=
  isTree_iff_connected_and_card.mpr
    ⟨⟨fun a b => (reach_zero par hpar a).trans (reach_zero par hpar b).symm⟩, by
      rw [card_edgeSet par hpar]; simp⟩

noncomputable def ptree (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x) : WeightedTree (Fin (N + 1)) where
  G := graph par
  isTree := isTree par hpar
  w := wt par c
  w_nonneg := fun e _ => Finset.sum_nonneg (fun x _ => by
    split_ifs
    · exact hc x
    · exact le_refl 0)





variable (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x)





end PTree

end MTSPCC

end ASM10


section ASM11
-- from Solutions.GL.Core

open scoped Classical

namespace MTSPGLE
open SimpleGraph TreeCoverLB

variable {m : ℕ} (K : WeightedTree (Fin m)) {ι : Type*} (cellNodes : ι → Finset (Fin m))

def IsProj (P : ι) (x p : Fin m) : Prop :=
  p ∈ cellNodes P ∧ ∃ W : K.G.Walk x p, ∀ e ∈ W.edges, ¬ Inside cellNodes P e

noncomputable def proj (P : ι) (x : Fin m) : Fin m :=
  if h : ∃ p, IsProj K cellNodes P x p then h.choose else x

section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
variable (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)













end Hyp

end MTSPGLE

end ASM11


section ASM12
-- from Solutions.GL.Glue

open scoped Classical

namespace MTSPGLE
open SimpleGraph TreeCoverLB MetricTSPSublinear

variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι) {mm : ι → ℕ}
  (t : ∀ P, WeightedTree (Fin (mm P))) (ev : ∀ P, Fin n → Fin (mm P)) (ep : ∀ P, Fin m → Fin (mm P))

noncomputable def anchor (P : ι) (v : Fin n) : Fin (mm P) :=
  if cell v = P then ev P v else ep P (proj K cellNodes P (q v))

noncomputable def sideCut (v₀ : Fin n) (P : ι) (f : Sym2 (Fin (mm P))) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ¬ ((t P).G.deleteEdges {f}).Reachable
    (anchor K q cellNodes cell ev ep P v₀) (anchor K q cellNodes cell ev ep P v))

noncomputable def dualY [Fintype ι] (v₀ : Fin n) (A : Finset (Fin n)) : ℝ :=
  ∑ P, ∑ f ∈ (t P).G.edgeFinset, if sideCut K q cellNodes cell t ev ep v₀ P f = A then (t P).w f else 0



section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
  (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcellEdge : ∀ P, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcell : ∀ v, q v ∈ cellNodes (cell v))
  (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
  (hleafT : ∀ P c, (∀ y₁ y₂, (t P).G.Adj c y₁ → (t P).G.Adj c y₂ → y₁ = y₂) →
      (∃ v, cell v = P ∧ ev P v = c) ∨ (∃ p, IsPort cellNodes P p ∧ ep P p = c))
  (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)
  (h9a : ∀ P u v, cell u = P → cell v = P → (t P).dist (ev P u) (ev P v) ≤ d u v)
  (h9b : ∀ P v p, cell v = P → IsPort cellNodes P p → (t P).dist (ev P v) (ep P p) ≤ K.dist (q v) p)
  (h9c : ∀ P p p', IsPort cellNodes P p → IsPort cellNodes P p' →
      (t P).dist (ep P p) (ep P p') ≤ K.dist p p')





end Hyp


end MTSPGLE

end ASM12


section ASM13
-- from Solutions.RC.CoreCell

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSPGLE

section Pull
variable {X Y : Type*} (K : WeightedTree X) (f : Y ↪ X)
  (hc : (K.G.comap f).Connected)

noncomputable def pullTree : WeightedTree Y where
  G := K.G.comap f
  isTree := ⟨hc, IsAcyclic.of_comap f K.isTree.isAcyclic⟩
  w := fun e => K.w (Sym2.map f e)
  w_nonneg := fun e he => by
    induction e with
    | _ a b => exact K.w_nonneg _ (by simpa using he)



end Pull

section Cell
variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)


def IsInterval (P : ι) (p₁ p₂ : Fin m) : Prop :=
  cellNodes P = (K.path p₁ p₂).support.toFinset



end Cell

end MTSPRCE

end ASM13


section ASM14
-- from Solutions.RC.Undamaged

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MTSPCC MTSPGLE

section Prefix
variable {N : ℕ}

def sp (N i : ℕ) : Finset (Fin (N + 1)) := Finset.univ.filter (fun z => z ≠ 0 ∧ z.val ≤ i)

noncomputable def ps (g : Fin (N + 1) → ℝ) (i : ℕ) : ℝ := ∑ z ∈ sp N i, g z













end Prefix

section Spine
variable {N : ℕ} (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (L : ℕ)

def foot (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x) (L : ℕ)
    (x : Fin (N + 1)) : Fin (N + 1) :=
  if h : x.val ≤ L then x else foot par hpar L (par x)
termination_by x.val
decreasing_by exact hpar x (fun h0 => h (by rw [h0]; exact Nat.zero_le _))

noncomputable def hang (x : Fin (N + 1)) : Finset (Fin (N + 1)) :=
  (anc par hpar x).toFinset.filter (fun z => L < z.val)

noncomputable def depth (hw : Fin (N + 1) → ℝ) (x : Fin (N + 1)) : ℝ :=
  ∑ z ∈ hang par hpar L x, hw z





variable (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)


variable (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x)



end Spine

section Regular
variable {N : ℕ} (L : ℕ) (b hw : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ)

noncomputable def regW (z : Fin (N + 1)) : ℝ :=
  if z.val ≤ L then (if z.val ≤ g₁ ∨ g₂ < z.val then 0 else b z) else hw z

variable {L b hw g₁ g₂}

lemma regW_nonneg (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z) (z : Fin (N + 1)) :
    0 ≤ regW L b hw g₁ g₂ z := by
  unfold regW; split_ifs <;> first | exact le_refl 0 | exact hb0 z | exact hw0 z








variable (L b hw g₁ g₂) (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)
  (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z)

noncomputable def regTree : WeightedTree (Fin (N + 1)) :=
  ptree par hpar (regW L b hw g₁ g₂) (regW_nonneg hb0 hw0)

variable (hL : L ≤ N) (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)

def lnode {l k : ℕ} (h : l ≤ k) : Fin (k + 1) := ⟨l, Nat.lt_succ_of_le h⟩









end Regular

end MTSPRCE

end ASM14


section ASM15
-- from Solutions.RC.IntervalPos

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MTSPGLE

variable {m : ℕ} (K : WeightedTree (Fin m)) (p₁ p₂ : Fin m)

noncomputable def pathW : List ℝ :=
  (K.path p₁ p₂).darts.map (fun d => K.w s(d.toProd.1, d.toProd.2))




noncomputable def pathA (N : ℕ) (z : Fin (N + 1)) : ℝ :=
  if h : 0 < z.val ∧ z.val ≤ (pathW K p₁ p₂).length then (pathW K p₁ p₂)[z.val - 1] else 0






end MTSPRCE

end ASM15


section ASM16
-- from Solutions.AL.Tree

open scoped Classical

namespace MTSPAL
open SimpleGraph
section TreeLem
variable {V : Type*} {G : SimpleGraph V}


end TreeLem

namespace WT
open TreeCoverLB

variable {X : Type*} (T : WeightedTree X)





end WT

end MTSPAL

end ASM16


section ASM17
-- from Solutions.AL.Paths

open scoped Classical

namespace MTSPAL
open SimpleGraph TreeCoverLB MetricTSPSublinear

section KSide
variable {m : ℕ}

noncomputable def Pk (K : WeightedTree (Fin m)) (x y : Fin m) : Finset (Sym2 (Fin m)) :=
  K.G.edgeFinset.filter (fun f => ¬ (K.G.deleteEdges {f}).Reachable x y)

variable (K : WeightedTree (Fin m))




end KSide

end MTSPAL

end ASM17


section ASM20
-- from Solutions.AL.CoreAlignment

open scoped Classical

namespace MTSPAL
open SimpleGraph TreeCoverLB MetricTSPSublinear

def reweight {X : Type*} (K : WeightedTree X) (w' : Sym2 X → ℝ) (h : ∀ e ∈ K.G.edgeSet, 0 ≤ w' e) :
    WeightedTree X :=
  { G := K.G, isTree := K.isTree, w := w', w_nonneg := h }

end MTSPAL

end ASM20


section ASM21
-- from Solutions.PM.PortForest

open scoped Classical

namespace MTSPPME
open SimpleGraph TreeCoverLB MTSPGLE

variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)



section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
  (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcell : ∀ v, q v ∈ cellNodes (cell v))
  (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)








end Hyp

end MTSPPME

end ASM21


section ASM23
-- from Solutions.FR.Fragments

namespace MTSPFRE

open Finset

noncomputable section
open Classical

variable {n : ℕ}

def sub (par : Fin n → Fin n) (v : Fin n) : Finset (Fin n) := univ.filter (fun u => Anc par u v)

def top (par : Fin n → Fin n) (F : Finset (Fin n)) (u : Fin n) : Fin n :=
  if h : ∃ j, par (par^[j] u) ∈ F then par^[Nat.find h] u else u



section Forest

variable (par : Fin n → Fin n) (rank : Fin n → ℕ) (R : Finset (Fin n))
  (hR : ∀ r ∈ R, par r = r) (hrank : ∀ v, v ∉ R → rank (par v) < rank v)
include hR











end Forest

end

end MTSPFRE

end ASM23


section ASM24
-- from Solutions.S8.Model

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear







structure Inst (n : ℕ) where
  d : Fin n → Fin n → ℝ
  hd : DoublingMST.IsMetric d
  hn : 2 ≤ n
  E : Finset (Sym2 (Fin n))
  hE : DoublingMST.IsMSTOf d Finset.univ E
  T : MTSP814E.RTree (Fin n)
  hTE : MTSP811E.edges T = E

namespace Inst
variable {n : ℕ} (I : Inst n)

noncomputable def M : ℝ := DoublingMST.mstWeight I.d

noncomputable def Kv : ℝ := cutLP I.d Finset.univ

noncomputable def D : ℝ := I.M - I.Kv

noncomputable def nr : Finset (Fin n) := Finset.univ.erase I.T.root

noncomputable def vw (w : Sym2 (Fin n) → ℝ) (x : Fin n) : ℝ := w (MTSP811E.edgeOf I.T x)

lemma symm (u v : Fin n) : I.d u v = I.d v u := I.hd.2.1 u v


end Inst

structure Core {n : ℕ} (I : Inst n) where
  S : Finset (Fin n)
  N : Finset (Fin n)

  hroot : I.T.root ∈ S
  r : ℝ
  hr : 0 < r

  hnet : ∀ v, ∃ u ∈ S ∪ N, I.d v u ≤ r
  θ : ℝ

  hstop : cutLP I.d (S ∪ N) - cutLP I.d S ≤ θ
  m : ℕ
  C : WeightedTree (Fin m)
  q : Fin n → Fin m
  hq : ∀ u v, C.dist (q u) (q v) ≤ I.d u v
  hleaf : ∀ c, (∀ y₁ y₂, C.G.Adj c y₁ → C.G.Adj c y₂ → y₁ = y₂) → ∃ s ∈ S, q s = c

  hCw : ∑ f ∈ C.G.edgeFinset, C.w f = cutLP I.d S

  μ : ℝ
  hmesh : ∀ f ∈ C.G.edgeSet, C.w f ≤ μ

namespace Core
variable {n : ℕ} {I : Inst n} (Co : Core I)

noncomputable def hullV : Finset (Fin n) :=
  I.nr.filter (fun x => MTSP811E.edgeOf I.T x ∈ hull I.E (Co.S ∪ Co.N))

noncomputable def att (v : Fin n) : Fin n := I.T.att Co.hullV v

def Hanging (x : Fin n) : Prop := x ≠ I.T.root ∧ x ∉ Co.hullV

def CoreVertex (u : Fin n) : Prop := u ∈ Co.S ∨ ∃ e ∈ hull I.E Co.S, u ∈ e

end Core

structure Cmp {n : ℕ} (I : Inst n) (Co : Core I) where
  w0 : Sym2 (Fin n) → ℝ
  h0 : IsDominatedShortening I.d I.E w0
  h0w : I.Kv - I.D ≤ ∑ e ∈ I.E, w0 e
  w1 : Sym2 (Fin n) → ℝ
  h1def : w1 = fun e => if e ∈ hull I.E (Co.S ∪ Co.N) \ hull I.E Co.S then 0 else w0 e
  h1 : IsDominatedShortening I.d I.E w1
  h1w : I.Kv - 3 * I.D - Co.θ ≤ ∑ e ∈ I.E, w1 e
  Cs : WeightedTree (Fin Co.m)
  wS : Sym2 (Fin n) → ℝ
  hCsG : Cs.G = Co.C.G
  hCsle : ∀ f ∈ Co.C.G.edgeSet, Cs.w f ≤ Co.C.w f
  hS1 : ∀ e ∈ I.E, 0 ≤ wS e ∧ wS e ≤ w1 e
  hS3 : ∀ e ∈ I.E, e ∉ hull I.E Co.S → wS e = w1 e
  hShull : ∀ u v, s(u, v) ∈ hull I.E Co.S → wS s(u, v) = Cs.dist (Co.q u) (Co.q v)
  hSw : ∑ e ∈ hull I.E Co.S, wS e = ∑ f ∈ Co.C.G.edgeFinset, Cs.w f
  hdomC : ∀ u v, Cs.dist (Co.q u) (Co.q v) ≤ treeDist I.E wS u v
  heqC : ∀ u v, Co.CoreVertex u → Co.CoreVertex v → Cs.dist (Co.q u) (Co.q v) = treeDist I.E wS u v
  hB : ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f - ∑ f ∈ Co.C.G.edgeFinset, Cs.w f ≤ 6 * I.D + Co.θ
  hT1S : ∑ e ∈ I.E, (w1 e - wS e) ≤ 8 * I.D + Co.θ
  hS : IsDominatedShortening I.d I.E wS

namespace Cmp
variable {n : ℕ} {I : Inst n} {Co : Core I} (Cm : Cmp I Co)

noncomputable def wTot : ℝ := ∑ e ∈ I.E, Cm.wS e

noncomputable def wB : ℝ := ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f - ∑ f ∈ Co.C.G.edgeFinset, Cm.Cs.w f

noncomputable def ws (x : Fin n) : ℝ := I.vw Cm.wS x

noncomputable def Udisc (σ : ℝ) (x : Fin n) : ℕ := ⌊Cm.ws x / σ⌋₊

end Cmp


structure CellDec {n : ℕ} {I : Inst n} (Co : Core I) where
  cells : Finset (Finset (Fin Co.m))
  buffer : Finset (Finset (Fin Co.m))
  hbuf : buffer ⊆ cells
  hconn : ∀ P ∈ cells, (Co.C.G.induce (P : Set (Fin Co.m))).Preconnected
  hedge : ∀ a b, Co.C.G.Adj a b → ∃! P, P ∈ cells ∧ a ∈ P ∧ b ∈ P
  hcellEdge : ∀ P ∈ cells, ∃ a b, Co.C.G.Adj a b ∧ a ∈ P ∧ b ∈ P

  cellOf : Fin n → Finset (Fin Co.m)
  hcellOf : ∀ v, cellOf v ∈ cells ∧ Co.q v ∈ cellOf v

  hint : ∀ P ∈ cells, P ∉ buffer → ∃ p₁ p₂, p₁ ≠ p₂ ∧ P = (Co.C.path p₁ p₂).support.toFinset ∧
    ∀ p, (p ∈ P ∧ ∃ R ∈ cells, R ≠ P ∧ p ∈ R) ↔ (p = p₁ ∨ p = p₂)

namespace CellDec
variable {n : ℕ} {I : Inst n} {Co : Core I} (Δ : CellDec Co)

abbrev Idx : Type := {P : Finset (Fin Co.m) // P ∈ Δ.cells}

def nodes : Δ.Idx → Finset (Fin Co.m) := Subtype.val

def cell (v : Fin n) : Δ.Idx := ⟨Δ.cellOf v, (Δ.hcellOf v).1⟩

noncomputable def ports : Finset (Fin Co.m) :=
  Finset.univ.filter (fun p => ∃ P ∈ Δ.cells, ∃ R ∈ Δ.cells, P ≠ R ∧ p ∈ P ∧ p ∈ R)

def Port (P : Δ.Idx) (p : Fin Co.m) : Prop := MTSPGLE.IsPort Δ.nodes P p

noncomputable def wP (P : Δ.Idx) : ℝ := MTSPRCE.cellWeight Co.C Δ.nodes P

noncomputable def VP (P : Δ.Idx) : Finset (Fin n) := Finset.univ.filter (fun v => Δ.cell v = P)







end CellDec

structure PortDensity {n : ℕ} {I : Inst n} (Co : Core I) {Ω : Type*} [Fintype Ω] (dec : Ω → CellDec Co)
    (ℓ δ βbuf κ : ℝ) : Prop where

  pd_path : ∀ x y : Fin Co.m,
    avg (fun ω => (((dec ω).ports.filter (fun p => p ∈ (Co.C.path x y).support)).card : ℝ)) ≤
      3 * Co.C.dist x y / ℓ + δ

  pd_ball : ∀ (x : Fin Co.m) (ρ : ℝ), 0 ≤ ρ → 2 * ρ < ℓ →
    avg (fun ω => (((dec ω).ports.filter (fun p => Co.C.dist x p ≤ ρ)).card : ℝ)) ≤ 6 * ρ / ℓ + δ

  int_len : ∀ ω (P : (dec ω).Idx), P.1 ∉ (dec ω).buffer → (dec ω).wP P ≤ ℓ

  buf_len : ∀ ω, ∑ P ∈ Finset.univ.filter (fun P : (dec ω).Idx => P.1 ∈ (dec ω).buffer), (dec ω).wP P ≤ βbuf

  int_count : ∀ ω, ((Finset.univ.filter (fun P : (dec ω).Idx => P.1 ∉ (dec ω).buffer)).card : ℝ) ≤
    cutLP I.d Co.S / ℓ + κ

structure Par where
  ℓ : ℝ
  Q : ℝ
  lam : ℝ
  na : ℝ
  σ : ℝ

structure ParOK {n : ℕ} {I : Inst n} (Co : Core I) (pr : Par) (δ : ℝ) : Prop where
  hℓ : 0 < pr.ℓ
  hQ : 0 < pr.Q
  hlam : 1 ≤ pr.lam
  hna : 0 < pr.na
  hnan : pr.na ≤ n
  hσ : 0 < pr.σ
  hδ : 0 ≤ δ
  h12 : 12 * Co.r < pr.ℓ
  h2lam : 2 * pr.lam * Co.r < pr.ℓ
  hμ : Co.μ < 3 * Co.r

namespace CellDec
variable {n : ℕ} {I : Inst n} {Co : Core I} (Δ : CellDec Co) (pr : Par)

noncomputable def pop (P : Δ.Idx) : ℕ := (Δ.VP P).card

noncomputable def mPc (P : Δ.Idx) : ℝ := MTSPPME.mP I.d Co.C Co.q Δ.nodes Δ.cell P

def Contracted (P : Δ.Idx) : Prop :=
  P.1 ∈ Δ.buffer ∨ pr.na ≤ (Δ.pop P : ℝ) ∨ pr.Q * pr.ℓ < Δ.mPc P

def GuardedReg (v : Fin n) : Prop :=
  ¬ Δ.Contracted pr (Δ.cell v) ∧ ∃ p, Δ.Port (Δ.cell v) p ∧ Co.C.dist (Co.q v) p ≤ 6 * Co.r

def GuardedCon (v : Fin n) : Prop :=
  Δ.Contracted pr (Δ.cell v) ∧ ∃ p, Δ.Port (Δ.cell v) p ∧ Co.C.dist (Co.q v) p ≤ pr.lam * Co.r

def Crossing (x : Fin n) : Prop := Co.Hanging x ∧ Δ.cellOf x ≠ Δ.cellOf (I.T.par x)

noncomputable def Zc : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ x, Δ.Crossing x ∧ y ∈ I.T.up (Co.att x) x)

noncomputable def Zg : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, Δ.GuardedReg pr v ∧ y ∈ I.T.up (Co.att v) v)

noncomputable def Zg' : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, Δ.GuardedCon pr v ∧
    (y ∈ I.T.up (Co.att v) v ∨ (Co.Hanging y ∧ (y = v ∨ I.T.par y = v))))

noncomputable def Zreg : Finset (Fin n) :=
  I.nr.filter (fun y => ∃ v, ¬ Δ.Contracted pr (Δ.cell v) ∧ y ∈ I.T.up (Co.att v) v)

noncomputable def H : Finset (Fin n) := Co.hullV ∪ Δ.Zc ∪ Δ.Zg' pr ∪ Δ.Zreg pr

variable {Δ} (Cm : Cmp I Co)

noncomputable def RP (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ Δ.cell x = P), Cm.ws x

noncomputable def GPreg (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg pr ∧ Δ.cell x = P), Cm.ws x

noncomputable def GPcon (P : Δ.Idx) : ℝ :=
  ∑ x ∈ I.nr.filter (fun x => Co.Hanging x ∧ x ∉ Δ.Zc ∧ x ∈ Δ.Zg' pr ∧ Δ.cell x = P), Cm.ws x

noncomputable def wBP (P : Δ.Idx) : ℝ :=
  ∑ g ∈ Co.C.G.edgeFinset.filter (MTSPGLE.Inside Δ.nodes P), (Co.C.w g - Cm.Cs.w g)

noncomputable def guardSeg (P : Δ.Idx) (p : Fin Co.m) : Finset (Sym2 (Fin Co.m)) :=
  Co.C.G.edgeFinset.filter (fun f => MTSPGLE.Inside Δ.nodes P f ∧ ∀ z ∈ f, Co.C.dist z p ≤ 6 * Co.r)

def Damaged (P : Δ.Idx) : Prop :=
  ¬ Δ.Contracted pr P ∧ ∃ p, Δ.Port P p ∧ ∑ f ∈ Δ.guardSeg P p, Cm.Cs.w f < 3 * Co.r

def Feasible (P : Δ.Idx) {k : ℕ} (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin Co.m → Fin k) :
    Prop :=
  MTSPRCE.Feasible I.d Co.C Co.q Δ.nodes Δ.cell P t ev ep

def IsKPBound (P : Δ.Idx) (KP : ℝ) : Prop :=
  ∀ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin Co.m → Fin k),
    Δ.Feasible P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP

end CellDec


structure Frags {n : ℕ} (I : Inst n) (Co : Core I) where
  Sroot : Finset (Fin n)
  Ssplit : Finset (Fin n)
  parR : Fin n → Fin n
  rank : Fin n → ℕ
  hR : ∀ r ∈ Sroot, parR r = r
  hrank : ∀ v, v ∉ Sroot → rank (parR v) < rank v

  hsubT : ∀ v, v ∉ Sroot → s(v, parR v) ∈ I.E

  hbase : Sroot ∪ Ssplit ⊆ Co.S

  hcompat : ∀ v, v ∉ MTSPFRE.Fsplit parR Sroot Ssplit → parR v = I.T.par v

noncomputable def cDam (r ℓ δ μ : ℝ) : ℝ := (36 * r / ℓ + δ) * ℓ / (3 * r - μ)

noncomputable def errBudget (n : ℕ) (M KS r ℓ lam na δ βbuf κ : ℝ) : ℝ :=
  r * (3 * M / ℓ + n * δ) + n * r * (36 * r / ℓ + δ) + 3 * n * r * (6 * lam * r / ℓ + δ) +
    12 * r * (KS / ℓ + κ) + βbuf + n * ℓ / na

end MTSPS8E

end ASM24


section ASM25
-- from Solutions.Sol_GM_maximal_matching_half

namespace MTSPKV

open Finset GraphMatching

section Matching

variable {W : Type*}


variable [Fintype W] {H : SimpleGraph W}








end Matching

section Konig

variable {V : Type*} [Fintype V]



end Konig

section FracVC

variable {V : Type*} [Fintype V]


end FracVC

end MTSPKV

end ASM25


section ASM26
-- from Solutions.PL.Peel

namespace MTSPPL

open Finset GraphMatching

variable {W : Type*} [Fintype W] [DecidableEq W]

def delVerts (H : SimpleGraph W) (R : Finset W) : SimpleGraph W where
  Adj x y := H.Adj x y ∧ x ∉ R ∧ y ∉ R
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩




end MTSPPL

end ASM26


section ASM27
-- from Solutions.PEEL.Peeling

namespace MTSPPEELE

open Finset GraphMatching MTSPPL

variable {W : Type*} [Fintype W] [DecidableEq W]

variable (G : SimpleGraph W) [DecidableRel G.Adj]

def Inv (s : PState W) : Prop :=
  s.X = s.I ∪ s.NI ∧ ∀ i ∈ s.I, ∀ v, G.Adj i v → v ∈ s.NI








def sgn (C : Finset W) (v : W) : ℤ := if v ∈ C then 1 else -1

def phi (C : Finset W) (s : PState W) : ℤ := ∑ v ∈ s.NI, sgn C v










end MTSPPEELE

end ASM27


section ASM30
-- from Solutions.PK.Base

namespace MTSPPK
open Finset CombOpt.SpanningTree MetricTSPSublinear

variable {n : ℕ}

abbrev gr (F : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))

noncomputable def ofWalk {G : SimpleGraph (Fin n)} :
    {u v : Fin n} → G.Walk u v → (DoublingMST.completeGraph n).Walk u v
  | _, _, SimpleGraph.Walk.nil => Graph.Walk.nil _
  | u, _, SimpleGraph.Walk.cons (v := w) _ p => Graph.Walk.cons s(u, w) rfl (ofWalk p)



noncomputable def toWalk (G : SimpleGraph (Fin n)) :
    {u v : Fin n} → (p : (DoublingMST.completeGraph n).Walk u v) →
      (∀ e ∈ p.edges, e ∈ G.edgeSet) → G.Walk u v
  | _, _, Graph.Walk.nil _, _ => SimpleGraph.Walk.nil
  | _, _, Graph.Walk.cons e h p, hp =>
      SimpleGraph.Walk.cons
        (by
          have he : e ∈ G.edgeSet := hp e (by simp [Graph.Walk.edges])
          have h' : e = _ := h
          rw [h'] at he
          exact (SimpleGraph.mem_edgeSet G).mp he)
        (toWalk G p (fun e' he' => hp e' (by simp [Graph.Walk.edges, he'])))













section Roots
variable {R : Finset (Fin n)} {F : Finset (Sym2 (Fin n))}







end Roots





end MTSPPK

end ASM30


section ASM31
-- from Solutions.PW.Gen

namespace MTSPPW
open Finset CombOpt.SpanningTree MetricTSPSublinear MTSPPK

variable {n : ℕ}

noncomputable def key (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : ℝ ×ₗ ℕ :=
  toLex (DoublingMST.edgeCost d e, c e)

section
variable {c : Sym2 (Fin n) → ℕ}



end

noncomputable def below (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  by classical exact univ.filter fun f => key c d f < key c d e


def conn (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x y : Fin n) : Prop :=
  (gr (S ∪ R.sym2)).Reachable x y

def rooted (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x : Fin n) : Prop :=
  ∃ r ∈ R, (gr S).Reachable x r









noncomputable def kruskalRooted (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  by classical exact
    univ.filter fun e => ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ conn R (below c d e) a b

section Kruskal
variable {c : Sym2 (Fin n) → ℕ} {d : Fin n → Fin n → ℝ} {R : Finset (Fin n)}











end Kruskal

section Published
variable (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (v : Fin n)




end Published

end MTSPPW

end ASM31


section ASM34
-- from Solutions.S9v2.I_Forest

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section IForest
variable {n : ℕ} {d : Fin n → Fin n → ℝ}






















end IForest

end MTSPS9E

end ASM34


section ASM35
-- from Solutions.SMP.Cheb

set_option linter.unusedSimpArgs false

open scoped Classical

namespace MTSPSMP
open Finset

noncomputable def tmean {K : ℕ} (X : Fin K → ℝ) : ℝ := (∑ x, X x) / K

noncomputable def tvar {K : ℕ} (X : Fin K → ℝ) : ℝ := (∑ x, (X x - tmean X) ^ 2) / K








end MTSPSMP

end ASM35


section ASM36
-- from Solutions.S9v2.I_Ahat

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

section IAhat
variable {n : ℕ} {d : Fin n → Fin n → ℝ}


section Frag
variable {Co : ACore n} (Δ : ACells Co) (St : Stage n)








noncomputable def I_W (j : Δ.FIdx d St) : ℝ := ∑ u ∈ j.1, d u (St.parR u)




variable {Ω' : Type*}



end Frag

section IS
variable (m : ℕ) (b f : Fin n → ℝ)

noncomputable def I_prefLt (v : Fin n) : ℝ := ∑ u ∈ univ.filter (fun u : Fin n => u < v), b u












end IS


lemma I_npow_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ npow n x := by
  unfold npow
  exact one_le_zpow₀ (by norm_num) (Int.ceil_nonneg (mul_nonneg hx (Nat.cast_nonneg _)))

lemma I_npow_pos (x : ℝ) : 0 < npow n x := by
  unfold npow; exact zpow_pos (by norm_num) _





lemma I_amax_le (ε : ℝ) : amax ε ≤ 1 / 10 ^ 6 := by
  unfold amax
  apply one_div_le_one_div_of_le (by positivity)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma I_n_big {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : 2 ^ 20 ≤ n := by
  have ha6 : a ≤ 1 / 10 ^ 6 := ha'.trans (I_amax_le ε)
  have hεa : ε * a ≤ 1 / 10 ^ 13 := by
    calc ε * a ≤ 1 / 10 ^ 7 * (1 / 10 ^ 6) := mul_le_mul hε7 ha6 ha.le (by positivity)
      _ = 1 / 10 ^ 13 := by norm_num
  have hinv : (10 : ℝ) ^ 13 ≤ 1 / (ε * a) := by
    rw [le_div_iff₀ (by positivity)]
    calc (10 : ℝ) ^ 13 * (ε * a) ≤ 10 ^ 13 * (1 / 10 ^ 13) :=
          mul_le_mul_of_nonneg_left hεa (by positivity)
      _ = 1 := by norm_num
  have hexp : (1 : ℝ) ≤ 1000 / a := by
    rw [le_div_iff₀ ha]; linarith
  have hbase : (1 : ℝ) ≤ 1 / (ε * a) := le_trans (by norm_num) hinv
  have hpow : (2 : ℝ) ^ 20 ≤ (1 / (ε * a)) ^ (1000 / a) := by
    calc (2 : ℝ) ^ 20 ≤ 10 ^ 13 := by norm_num
      _ ≤ 1 / (ε * a) := hinv
      _ = (1 / (ε * a)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase hexp
  have h1 : ((2 ^ 20 : ℕ) : ℝ) ≤ ((Par.std ε a).n0 : ℝ) := by
    have : (2 : ℝ) ^ 20 ≤ ((Par.std ε a).n0 : ℝ) := hpow.trans (Nat.le_ceil _)
    exact_mod_cast this
  have h2 : (2 ^ 20 : ℕ) ≤ (Par.std ε a).n0 := by exact_mod_cast h1
  exact h2.trans hn





end IAhat

end MTSPS9E

end ASM36


section ASM89
-- from Solutions.S9v2.L_TauProb

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset

section LProb
variable {α : Type*} [Fintype α] [DecidableEq α]





noncomputable def L_cnt {s : ℕ} (u : Fin s → α) (S : Finset α) : ℕ :=
  (univ.filter (fun i => u i ∈ S)).card






end LProb

section LCheb
variable {β : Type*} [Fintype β]

noncomputable def L_mean (Y : β → ℝ) : ℝ := (∑ x, Y x) / Fintype.card β

noncomputable def L_var (Y : β → ℝ) : ℝ := (∑ x, (Y x - L_mean Y) ^ 2) / Fintype.card β




end LCheb

end MTSPS9E

end ASM89


section ASM90
-- from Solutions.S9v2.L_TauGraph

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset GraphMatching

section LGraph


variable {N : ℕ}



noncomputable def L_nonIso (G : SimpleGraph (Fin N)) : Finset (Fin N) :=
  univ.filter (fun u => ∃ v, G.Adj u v)

noncomputable def L_matched (M : Finset (Sym2 (Fin N))) : Finset (Fin N) :=
  univ.filter (fun x => ∃ e ∈ M, x ∈ e)











end LGraph

end MTSPS9E

end ASM90


section ASM91
-- from Solutions.S9v2.L_TauZ

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset GraphMatching

section LZ



variable {N : ℕ}



noncomputable def L_mu {s : ℕ} (U : ℝ) (u : Fin s → Fin N) (S : Finset (Fin N)) : ℝ :=
  min (U / 2) ((N : ℝ) / (2 * s) * (L_cnt u S : ℝ))







variable {T mR sV sN : ℕ}

abbrev L_Ω (N T mR sV sN : ℕ) : Type :=
  (Fin T → Fin N) × (Sym2 (Fin N) → Fin (2 ^ mR)) × (Fin sV → Fin N) × (Fin sN → Fin N)

variable (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) (U : ℝ)

noncomputable def L_S (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) : Finset (Fin N) :=
  L_matched (rgmm (peelH G pot thr f) ρ)

noncomputable def L_NI (f : Fin T → Fin N) : Finset (Fin N) := (MTSPPEELE.run G T f).NI





variable {G} {U}


section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize






end Main

end LZ

end MTSPS9E

end ASM91


section ASM92
-- from Solutions.S9v2.L_TauEst

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset GraphMatching

section LEst
variable {N T mR sV sN : ℕ} {G : SimpleGraph (Fin N)} (pot : Fin N → Finset (Fin N)) (thr : ℕ) {U : ℝ}


section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize





end Main

end LEst

end MTSPS9E

end ASM92


section ASM93
-- from Solutions.S9v2.L_TauHat

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset GraphMatching

structure TauLaw (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ) (im : Impl P d) (St : Stage n)
    (ωc : ΩC P n) : Prop where

  bip : ∃ side : Fin (2 ^ P.mU n) → Bool, ∀ u v, (im.cg St ωc).Adj u v → side u ≠ side v

  size : ((L_nonIso (im.cg St ωc)).card : ℝ) ≤ 2 * Mhat / St.σ

  xp : ∑ f : Tup (P.mU n) (P.Tp n), ((peelXp (im.cg St ωc) (im.pot St ωc) (P.thr n) f).card : ℝ) ≤
    ((2 ^ P.mU n : ℕ) : ℝ) ^ (P.Tp n) * (P.ε * (2 * Mhat / St.σ))

section Numerics
variable {n : ℕ}

lemma L_pow_clog_le (X : ℕ) (hX : 1 ≤ X) : 2 ^ (Nat.clog 2 X + 1) ≤ 4 * X := by
  rcases Nat.eq_or_lt_of_le hX with h | h
  · subst h; simp
  · have h1 := Nat.pow_pred_clog_lt_self one_lt_two h
    have h2 : 0 < Nat.clog 2 X := Nat.clog_pos one_lt_two h
    have : 2 ^ Nat.clog 2 X = 2 * 2 ^ (Nat.clog 2 X).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    have h3 : 2 ^ (Nat.clog 2 X + 1) = 4 * 2 ^ (Nat.clog 2 X).pred := by rw [pow_succ, this]; ring
    rw [h3]; omega

lemma L_clog_big {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : 1000 / a ≤ (Nat.clog 2 n : ℝ) := by
  have ha6 : a ≤ 1 / 10 ^ 6 := ha'.trans (I_amax_le ε)
  have hεa : ε * a ≤ 1 / 2 := by
    calc ε * a ≤ 1 / 10 ^ 7 * (1 / 10 ^ 6) := mul_le_mul hε7 ha6 ha.le (by positivity)
      _ ≤ 1 / 2 := by norm_num
  have hinv : (2 : ℝ) ≤ 1 / (ε * a) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hexp : (0 : ℝ) ≤ 1000 / a := by positivity
  have h1 : (2 : ℝ) ^ (1000 / a) ≤ (n : ℝ) := by
    calc (2 : ℝ) ^ (1000 / a) ≤ (1 / (ε * a)) ^ (1000 / a) :=
          Real.rpow_le_rpow (by norm_num) hinv hexp
      _ ≤ ((Par.std ε a).n0 : ℝ) := Nat.le_ceil _
      _ ≤ n := by exact_mod_cast hn
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.le_pow_clog one_lt_two n
  exact (Real.rpow_le_rpow_left_iff one_lt_two).mp (h1.trans h2)



end Numerics

section Main
variable {n : ℕ} {d : Fin n → Fin n → ℝ}


end Main

end MTSPS9E

end ASM93


section ASM95
-- from Solutions.S9.R_PeelDeg

namespace MTSPPEELE

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]



def Heavy (Δ : ℕ) (v : W) (s : PState W) : Prop := v ∉ s.X ∧ Δ < (nbr G v \ s.X).card






end MTSPPEELE

end ASM95


section ASM96
-- from Solutions.S9v2.R_Xp

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open Finset

section Graph
variable {N : ℕ} (G : SimpleGraph (Fin N))



end Graph

theorem R_tail {N T thr : ℕ} {ε Lg : ℝ} (hN : 0 < N) (hLg : (N : ℝ) * Lg ≤ thr * T)
    (hε : Real.exp (-Lg) ≤ ε) :
    (((N - (thr + 1) : ℕ) : ℝ)) ^ T ≤ (N : ℝ) ^ T * ε := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : (((N - (thr + 1) : ℕ) : ℝ)) ≤ N * Real.exp (-((thr : ℝ) / N)) := by
    rcases le_or_gt (thr + 1) N with h | h
    · rw [Nat.cast_sub h]
      have h1 := Real.one_sub_le_exp_neg ((thr : ℝ) / N)
      have h2 : (N : ℝ) * (1 - (thr : ℝ) / N) = N - thr := by field_simp
      push_cast
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h.le]; simp only [Nat.cast_zero]; positivity
  calc (((N - (thr + 1) : ℕ) : ℝ)) ^ T ≤ (N * Real.exp (-((thr : ℝ) / N))) ^ T :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hb T
    _ = (N : ℝ) ^ T * Real.exp (T * (-((thr : ℝ) / N))) := by rw [mul_pow, Real.exp_nat_mul]
    _ ≤ (N : ℝ) ^ T * ε := by
        refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) hε) (by positivity)
        have : Lg ≤ (thr : ℝ) * T / N := by rw [le_div_iff₀ hNr]; linarith
        have e : (T : ℝ) * (-((thr : ℝ) / N)) = -((thr : ℝ) * T / N) := by ring
        rw [e]; linarith

section Numerics
variable {n : ℕ}




end Numerics

section Main
variable {P : Par} {n : ℕ} {d : Fin n → Fin n → ℝ}

def Impl.PotReal (im : Impl P d) (Mhat : ℝ) : Prop :=
  ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc u,
    im.pot St ωc u ⊆ univ.filter ((im.cg St ωc).Adj u)



end Main

end MTSPS9E

end ASM96

section TAUD0
-- from Solutions.TAUD.Hit













open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9F
open MTSPS9E Finset



section Generic
variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Invariant of the peeling: `X = I ∪ N(I)` and `NI = X \ I`. -/
def Inv (s : MTSPPEELE.PState W) : Prop :=
  s.X = s.I ∪ s.I.biUnion (MTSPPEELE.nbr G) ∧ s.NI = s.X \ s.I









end Generic



section Rep
variable {N : ℕ} (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ)
  (own : Fin N → Fin N)
  (R1 : ∀ u v, G.Adj u v → ∃ r ∈ pot u, own r = v)
  (R2 : ∀ u r w, r ∈ pot u → G.Adj (own r) w → G.Adj u (own r))




end Rep




section Hit
variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
  (pot : W → Finset W)

/-- Unremoved codes having `r` as a potential conflict. -/
noncomputable def cnt (s : MTSPPEELE.PState W) (r : W) : Finset W :=
  univ.filter (fun e => e ∉ s.X ∧ r ∈ pot e)

/-- `r` is heavy: not yet in `X̃` and a potential conflict of more than `Δ` unremoved codes. -/
def RHeavy (Δ : ℕ) (r : W) (s : MTSPPEELE.PState W) : Prop :=
  r ∉ s.I.biUnion pot ∧ Δ < (cnt pot s r).card










end Hit



section XpBound
variable {N : ℕ} (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ)



end XpBound


end MTSPS9F

end TAUD0

section TAUD1
-- from Solutions.TAUD.TauAcc










open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MTSPS9F
open MTSPS9E Finset GraphMatching

section LGraphT
variable {N : ℕ}




end LGraphT

section LZ
variable {N : ℕ} {T mR sV sN : ℕ}

variable (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) (U : ℝ)

noncomputable def TL_S (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) : Finset (Fin N) :=
  L_matched (MTSPS9F.rgmm (MTSPS9F.peelH G pot thr f) ρ)

noncomputable def TL_NI (f : Fin T → Fin N) : Finset (Fin N) := (MTSPPEELE.run G T f).NI





variable {G} {U}


section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize






end Main

end LZ

section LEst
variable {N T mR sV sN : ℕ} {G : SimpleGraph (Fin N)} (pot : Fin N → Finset (Fin N)) (thr : ℕ) {U : ℝ}


section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize





end Main

end LEst

structure TauLawT (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ) (im : Impl P d) (St : Stage n)
    (ωc : ΩC P n) : Prop where

  bip : ∃ side : Fin (2 ^ P.mU n) → Bool, ∀ u v, (im.cg St ωc).Adj u v → side u ≠ side v

  size : ((L_nonIso (im.cg St ωc)).card : ℝ) ≤ 2 * Mhat / St.σ

  xp : 0 < Mhat → ∑ f : Tup (P.mU n) (TpE P n), ((MTSPS9F.peelXp (im.cg St ωc) (im.pot St ωc) (P.thr n) f).card : ℝ) ≤
    ((2 ^ P.mU n : ℕ) : ℝ) ^ (TpE P n) * (P.ε * (2 * Mhat / St.σ))


section Main
variable {n : ℕ} {d : Fin n → Fin n → ℝ}


end Main

end MTSPS9F

end TAUD1

section TAUD2
-- from Solutions.TAUD.Num









open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace MTSPS9F
open MTSPS9E Finset GraphMatching

section Numerics
variable {n : ℕ}

set_option maxHeartbeats 2000000 in
/-- The numeric heart: some `Δ` makes the hitting bound `≤ (thr+1)·N^T·200n`. -/
theorem xp_num {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : ∃ Δ : ℕ,
    ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ (TpE (Par.std ε a) n) * ((2 ^ (Par.std ε a).mU n : ℕ) * Δ) +
      ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) * ((2 ^ (Par.std ε a).mU n : ℕ) *
        (((2 ^ (Par.std ε a).mU n - (Δ + 1) : ℕ) : ℝ)) ^ (TpE (Par.std ε a) n)) ≤
      (((Par.std ε a).thr n : ℝ) + 1) * (((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ (TpE (Par.std ε a) n) * (200 * n)) := by
  have hε1 : ε ≤ 1 := hε7.trans (by norm_num)
  have hn20 : 2 ^ 20 ≤ n := I_n_big hε hε7 ha ha' hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn20r : (2 : ℝ) ^ 20 ≤ n := by exact_mod_cast hn20
  set m : ℕ := ⌈1 / ε⌉₊ with hmdef
  set a0 : ℝ := a * 10 ^ (m + 2) with ha0def
  set c : ℕ := Nat.clog 2 n with hcdef
  have hL := L_clog_big hε hε7 ha ha' hn
  have hac : 1000 ≤ a * (c : ℝ) := by
    have := mul_le_mul_of_nonneg_left hL ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have h10m : (0 : ℝ) < 10 ^ (m + 2) := by positivity
  have ha0pos : 0 < a0 := by positivity
  -- a0 ≤ 10⁻⁶
  have ha0le : a0 ≤ 1 := by
    have h1 : a ≤ 1 / (10 ^ 6 * 10 ^ (m + 2)) := ha'
    have : a0 ≤ 1 / 10 ^ 6 := by
      simp only [ha0def]
      rw [le_div_iff₀ (by positivity)] at h1
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [show (1 : ℝ) / 10 ^ 6 ≤ 1 by norm_num]
  -- 1/ε ≤ m, m < 2^m, m < 10^m
  have hm : 1 / ε ≤ (m : ℝ) := Nat.le_ceil _
  have h2m : (m : ℝ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have h10m' : (m : ℝ) + 1 ≤ 10 ^ m := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 10) : m < 10 ^ m)
  -- a0/10 · c ≥ m + 30
  have hbig : (m : ℝ) + 30 ≤ a0 / 10 * c := by
    have e : a0 / 10 * c = a * c * 10 ^ m * 10 := by simp only [ha0def]; rw [pow_add]; ring
    rw [e]
    have h0 : (0 : ℝ) ≤ 10 ^ m := by positivity
    linarith [mul_nonneg (sub_nonneg.2 hac) h0, h10m']
  set k : ℤ := ⌈a0 / 10 * (c : ℝ)⌉ with hkdef
  set p1 := npow n (a0 / 10) with hp1def
  set q1 := npow n (1 / 4 + a0 / 10) with hq1def
  set q3 := npow n (3 / 4 + a0 / 5) with hq3def
  have hp1e : p1 = (2 : ℝ) ^ k := rfl
  have hp1 : 1 ≤ p1 := I_npow_ge_one (by positivity)
  have hk_lo : (m : ℤ) + 30 ≤ k := by
    have : ((m : ℤ) + 30 : ℝ) ≤ k := by push_cast; exact hbig.trans (Int.le_ceil _)
    exact_mod_cast this
  have hk_hi : (k : ℝ) < a0 / 10 * c + 1 := Int.ceil_lt_add_one _
  -- ε p1 ≥ 2^30
  have hεp : (2 : ℝ) ^ 30 ≤ ε * p1 := by
    have h1 : (2 : ℝ) ^ (30 + m : ℕ) ≤ p1 := by
      rw [hp1e, ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; linarith)
    rw [pow_add] at h1
    have h2 : 1 ≤ ε * (m + 1) := by
      rw [div_le_iff₀ hε] at hm; linarith
    have h3 : (2 : ℝ) ^ 30 ≤ ε * ((2 : ℝ) ^ 30 * 2 ^ m) := by linarith [mul_le_mul_of_nonneg_left h2m hε.le]
    linarith [mul_le_mul_of_nonneg_left h1 hε.le]
  -- p1 ≤ 2n
  have hp1n : p1 ≤ 2 * n := by
    have hkc : k ≤ (c : ℤ) := by
      apply Int.ceil_le.mpr; push_cast
      linarith [mul_le_mul_of_nonneg_right ha0le hc0]
    have h1 : p1 ≤ (2 : ℝ) ^ c := by
      rw [hp1e, ← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) hkc
    have hn1 : 1 < n := by omega
    have h2 := Nat.pow_pred_clog_lt_self one_lt_two hn1
    have hcpos : 0 < c := Nat.clog_pos one_lt_two hn1
    have h3 : 2 ^ c ≤ 2 * n := by
      have : 2 ^ c = 2 * 2 ^ c.pred := by
        rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hcpos).symm
      rw [this]; rw [← hcdef] at h2; omega
    have : ((2 ^ c : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast h3
    push_cast at this; linarith
  -- 1/ε ≤ n
  have hεn : 1 ≤ ε * n := by
    have hb : 1 / ε ≤ 2 ^ (30 : ℕ) * (1 / ε) := le_mul_of_one_le_left (by positivity) (by norm_num)
    have : 1 / ε ≤ p1 := by
      rw [div_le_iff₀ hε]; linarith
    rw [div_le_iff₀ hε] at this; linarith [mul_le_mul_of_nonneg_left hp1n hε.le]
  -- n p1³ ≤ 4 q1 q3
  have hq : (n : ℝ) * (p1 * p1 * p1) ≤ 4 * (q1 * q3) := by
    simp only [hp1def, hq1def, hq3def, npow]
    rw [← hkdef]
    set i1 := ⌈(1 / 4 + a0 / 10) * (c : ℝ)⌉
    set i3 := ⌈(3 / 4 + a0 / 5) * (c : ℝ)⌉
    have hi1 : (1 / 4 + a0 / 10) * (c : ℝ) ≤ i1 := Int.le_ceil _
    have hi3 : (3 / 4 + a0 / 5) * (c : ℝ) ≤ i3 := Int.le_ceil _
    have e1 : (1 / 4 + a0 / 10) * (c : ℝ) = c / 4 + a0 / 10 * c := by ring
    have e3 : (3 / 4 + a0 / 5) * (c : ℝ) = 3 * c / 4 + 2 * (a0 / 10 * c) := by ring
    have hlt : ((c : ℤ) + (k + k + k) : ℝ) < ((3 + (i1 + i3) : ℤ) : ℝ) := by
      push_cast; rw [e1] at hi1; rw [e3] at hi3; linarith
    have hlt' : (c : ℤ) + (k + k + k) < 3 + (i1 + i3) := by exact_mod_cast hlt
    have hle : (c : ℤ) + (k + k + k) ≤ 2 + (i1 + i3) := by omega
    have h2 : (2 : ℝ) ^ ((c : ℤ) + (k + k + k)) ≤ (2 : ℝ) ^ (2 + (i1 + i3)) :=
      zpow_le_zpow_right₀ (by norm_num) hle
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero,
      zpow_add₀ two_ne_zero, zpow_natCast] at h2
    have hnc : (n : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast Nat.le_pow_clog one_lt_two n
    have hpk : (0 : ℝ) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k * (2 : ℝ) ^ k := by positivity
    calc (n : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k * (2 : ℝ) ^ k)
        ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ k * (2 : ℝ) ^ k * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hnc hpk
      _ ≤ (2 : ℝ) ^ (2 : ℤ) * ((2 : ℝ) ^ i1 * (2 : ℝ) ^ i3) := h2
      _ = 4 * ((2 : ℝ) ^ i1 * (2 : ℝ) ^ i3) := by norm_num
  -- 401 p1 ≤ q1
  have hpq : 401 * p1 ≤ q1 := by
    simp only [hp1def, hq1def, npow]
    rw [← hkdef]
    set i1 := ⌈(1 / 4 + a0 / 10) * (c : ℝ)⌉
    have hi1 : (1 / 4 + a0 / 10) * (c : ℝ) ≤ i1 := Int.le_ceil _
    have hc40 : (40 : ℝ) ≤ c := by
      have ha6 : a ≤ 1 / 10 ^ 6 := ha'.trans (I_amax_le ε)
      have : (1000 : ℝ) ≤ 1000 / a := by
        rw [le_div_iff₀ ha]; linarith
      linarith
    have e1 : (1 / 4 + a0 / 10) * (c : ℝ) = c / 4 + a0 / 10 * c := by ring
    have hle : k + 9 ≤ i1 := by
      have : ((k + 9 : ℤ) : ℝ) < ((i1 + 1 : ℤ) : ℝ) := by
        push_cast; rw [e1] at hi1; linarith
      have : k + 9 < i1 + 1 := by exact_mod_cast this
      omega
    calc (401 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (9 : ℤ) * (2 : ℝ) ^ k := by
          gcongr; norm_num
      _ = (2 : ℝ) ^ (k + 9) := by rw [zpow_add₀ two_ne_zero]; ring
      _ ≤ (2 : ℝ) ^ i1 := zpow_le_zpow_right₀ (by norm_num) hle
  -- N ≤ 320016 n p1 / ε
  set Nn : ℕ := 2 ^ (Par.std ε a).mU n with hNndef
  have hN : (Nn : ℝ) ≤ 320016 * n * p1 / ε := by
    set X := 2 * n * (⌈40000 * p1 / ε⌉₊ + 1)
    have hX1 : 1 ≤ X := by
      have : 1 ≤ n := by omega
      simp only [X]; exact Nat.mul_pos (Nat.mul_pos two_pos this) (Nat.succ_pos _)
    have hmU : (Par.std ε a).mU n = Nat.clog 2 X + 1 := rfl
    have h4 : (Nn : ℝ) ≤ 4 * X := by
      simp only [hNndef]; rw [hmU]; exact_mod_cast L_pow_clog_le X hX1
    have hceil : ((⌈40000 * p1 / ε⌉₊ : ℕ) : ℝ) ≤ 40000 * p1 / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hXr : (X : ℝ) ≤ 2 * n * (40000 * p1 / ε + 2) := by
      simp only [X]; push_cast; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 : ℝ) ≤ 2 * p1 / ε := by
      rw [le_div_iff₀ hε]; linarith
    calc (Nn : ℝ) ≤ 4 * X := h4
      _ ≤ 4 * (2 * n * (40000 * p1 / ε + 2)) := by linarith
      _ ≤ 4 * (2 * n * (40000 * p1 / ε + 2 * p1 / ε)) := by gcongr
      _ = 320016 * n * p1 / ε := by ring
  have hNpos : 0 < Nn := by positivity
  have hNr : (0 : ℝ) < Nn := by exact_mod_cast hNpos
  set th : ℕ := (Par.std ε a).thr n with hthdef
  set Tt : ℕ := TpE (Par.std ε a) n with hTtdef
  have hthr : 16 * q1 / ε ≤ (th : ℝ) := by
    have hc' : q1 / ε ≤ ((⌈q1 / ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have e : (th : ℝ) = ((⌈q1 / ε⌉₊ : ℕ) : ℝ) * 16 := by
      show ((⌈q1 / ε⌉₊ * 16 : ℕ) : ℝ) = _; push_cast; ring
    rw [e]; have : 16 * q1 / ε = q1 / ε * 16 := by ring
    rw [this]; linarith
  have hTp : 16 * (lg n : ℝ) * q3 ≤ (Tt : ℝ) := by
    set q3o := npow n (3 / 4 + a0 / 10) with hq3odef
    have hlg : (0 : ℝ) ≤ lg n := Nat.cast_nonneg _
    have hTpo : 16 * (lg n : ℝ) * q3o ≤ ((Par.std ε a).Tp n : ℝ) := by
      have hc' : q3o ≤ ((⌈q3o⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have e : ((Par.std ε a).Tp n : ℝ) = ((⌈q3o⌉₊ : ℕ) : ℝ) * 16 * (lg n : ℝ) := by
        show ((⌈q3o⌉₊ * 16 * lg n : ℕ) : ℝ) = _; push_cast; ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_right hc' (show (0 : ℝ) ≤ 16 * (lg n : ℝ) by positivity)]
    have e : (Tt : ℝ) = ((Par.std ε a).Tp n : ℝ) * ((⌈p1⌉₊ : ℕ) : ℝ) := by
      rw [hTtdef]; unfold TpE; push_cast; rfl
    have hq3q : q3 ≤ q3o * p1 := by
      simp only [hq3def, hq3odef, hp1def, npow]
      rw [← hkdef, ← zpow_add₀ two_ne_zero]
      apply zpow_le_zpow_right₀ (by norm_num)
      apply Int.ceil_le.mpr
      push_cast
      have h1 : (3 / 4 + a0 / 10) * (c : ℝ) ≤ ⌈(3 / 4 + a0 / 10) * (c : ℝ)⌉ := Int.le_ceil _
      have h2 : a0 / 10 * (c : ℝ) ≤ k := Int.le_ceil _
      have e3 : (3 / 4 + a0 / 5) * (c : ℝ) = (3 / 4 + a0 / 10) * c + a0 / 10 * c := by ring
      rw [e3]; linarith
    have hp1c : p1 ≤ ((⌈p1⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hq3o0 : 0 ≤ q3o := (I_npow_pos _).le
    rw [e]
    calc 16 * (lg n : ℝ) * q3 ≤ 16 * lg n * (q3o * p1) := by gcongr
      _ = (16 * lg n * q3o) * p1 := by ring
      _ ≤ ((Par.std ε a).Tp n : ℝ) * ((⌈p1⌉₊ : ℕ) : ℝ) := mul_le_mul hTpo hp1c (by linarith) (by positivity)
  have hq1 : 0 ≤ q1 := (I_npow_pos _).le
  have hq3 : 0 ≤ q3 := (I_npow_pos _).le
  have hlg0 : (0 : ℝ) ≤ lg n := Nat.cast_nonneg _
  -- N ≤ 50 n th
  have hN50 : (Nn : ℝ) ≤ 50 * n * th := by
    have : 320016 * n * p1 / ε ≤ 50 * n * (16 * q1 / ε) := by
      rw [div_le_iff₀ hε]
      have e : 50 * (n : ℝ) * (16 * q1 / ε) * ε = 800 * n * q1 := by field_simp <;> ring
      rw [e]; linarith [mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg n : (0 : ℝ) ≤ n), mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (show (0 : ℝ) ≤ p1 by linarith)]
    have h2 : 50 * (n : ℝ) * (16 * q1 / ε) ≤ 50 * n * th := by gcongr
    linarith
  -- Δ
  set Δ : ℕ := 100 * n * (th + 1) / Nn with hΔdef
  have hΔN : Nn * Δ ≤ 100 * n * (th + 1) := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have hΔlo : (100 * n * (th + 1) : ℝ) < Nn * (Δ + 1) := by
    have h := Nat.lt_div_mul_add (a := 100 * n * (th + 1)) hNpos
    have : (100 * n * (th + 1) : ℕ) < Nn * (Δ + 1) := by
      simp only [hΔdef]; exact h.trans_eq (by ring)
    exact_mod_cast this
  have hΔ50 : 50 * (n : ℝ) * th ≤ Nn * Δ := by
    have hth0 : (0 : ℝ) ≤ th := Nat.cast_nonneg _
    linarith [hnpos.le]
  -- R_tail with Lg = 8 lg n
  have hexp : (n : ℝ) ≤ Real.exp (lg n : ℝ) := by
    have h5 : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ lg n := by
      unfold lg; exact_mod_cast Nat.le_pow_clog one_lt_two (n + 2)
    have h6 : (2 : ℝ) ^ lg n ≤ Real.exp (lg n : ℝ) := by
      have := Real.add_one_le_exp 1
      rw [show (lg n : ℝ) = (lg n : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    push_cast at h5; linarith
  have hLg : (Nn : ℝ) * (8 * lg n) ≤ Δ * Tt := by
    have hp0 : (0 : ℝ) ≤ p1 := by linarith
    -- Nn * (Nn * 8 lg n) ≤ Nn * Δ * Tt
    have key : (Nn : ℝ) * ((Nn : ℝ) * (8 * lg n)) ≤ (Nn : ℝ) * (Δ * Tt) := by
      have hNsq : (Nn : ℝ) * Nn ≤ (320016 * n * p1 / ε) * (320016 * n * p1 / ε) :=
        mul_le_mul hN hN hNr.le (by positivity)
      have hA : (Nn : ℝ) * ((Nn : ℝ) * (8 * lg n)) ≤ (320016 * n * p1 / ε) * (320016 * n * p1 / ε) * (8 * lg n) := by
        rw [show (Nn : ℝ) * ((Nn : ℝ) * (8 * lg n)) = ((Nn : ℝ) * Nn) * (8 * lg n) by ring]
        exact mul_le_mul_of_nonneg_right hNsq (by positivity)
      have hB : 50 * (n : ℝ) * th * Tt ≤ Nn * Δ * Tt := by
        have : (0 : ℝ) ≤ Tt := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right hΔ50 this
      have hC : 50 * (n : ℝ) * (16 * q1 / ε) * (16 * lg n * q3) ≤ 50 * n * th * Tt := by
        have : (0 : ℝ) ≤ 16 * q1 / ε := by positivity
        have : (0 : ℝ) ≤ 16 * (lg n : ℝ) * q3 := by positivity
        have h50 : (0 : ℝ) ≤ 50 * n := by positivity
        calc 50 * (n : ℝ) * (16 * q1 / ε) * (16 * lg n * q3)
            = 50 * n * ((16 * q1 / ε) * (16 * lg n * q3)) := by ring
          _ ≤ 50 * n * (th * Tt) := by gcongr
          _ = 50 * n * th * Tt := by ring
      have hD : (320016 * n * p1 / ε) * (320016 * n * p1 / ε) * (8 * lg n) ≤
          50 * (n : ℝ) * (16 * q1 / ε) * (16 * lg n * q3) := by
        have e1 : (320016 * n * p1 / ε) * (320016 * n * p1 / ε) * (8 * lg n) =
            (8 * 320016 * 320016) * ((n : ℝ) * n * (p1 * p1) * lg n) / (ε * ε) := by
          field_simp <;> ring
        have e2 : 50 * (n : ℝ) * (16 * q1 / ε) * (16 * lg n * q3) = 12800 * (n * (q1 * q3) * lg n) / ε := by
          field_simp <;> ring
        rw [e1, e2, div_le_div_iff₀ (by positivity) hε]
        -- 8·320016²·n²p1² lg n·ε ≤ 12800 n q1 q3 lg n ε²  ⇐  n p1³ ≤ 4 q1 q3 and 2^30 ≤ ε p1
        have h4 : (n : ℝ) * (p1 * p1 * p1) * (lg n) ≤ 4 * (q1 * q3) * lg n :=
          mul_le_mul_of_nonneg_right hq hlg0
        have hnp : (0 : ℝ) ≤ (n : ℝ) * (p1 * p1) * lg n := by positivity
        have h5 : (2 : ℝ) ^ 30 * ((n : ℝ) * (p1 * p1) * lg n) ≤ ε * p1 * ((n : ℝ) * (p1 * p1) * lg n) :=
          mul_le_mul_of_nonneg_right hεp hnp
        set X : ℝ := (n : ℝ) * (p1 * p1) * lg n with hXdef
        have hnε : (0 : ℝ) ≤ 3200 * n * ε := by positivity
        have hnε2 : (0 : ℝ) ≤ 3200 * ε ^ 2 * n := by positivity
        have hnXε : (0 : ℝ) ≤ (n * X) * ε := by positivity
        calc (8 * 320016 * 320016) * ((n : ℝ) * n * (p1 * p1) * lg n) * ε
            = (8 * 320016 * 320016) * ((n * X) * ε) := by simp only [hXdef]; ring
          _ ≤ (3200 * 2 ^ 30) * ((n * X) * ε) := mul_le_mul_of_nonneg_right (by norm_num) hnXε
          _ = 3200 * n * ε * (2 ^ 30 * X) := by ring
          _ ≤ 3200 * n * ε * (ε * p1 * X) := mul_le_mul_of_nonneg_left h5 hnε
          _ = 3200 * ε ^ 2 * n * ((n : ℝ) * (p1 * p1 * p1) * lg n) := by simp only [hXdef]; ring
          _ ≤ 3200 * ε ^ 2 * n * (4 * (q1 * q3) * lg n) := mul_le_mul_of_nonneg_left h4 hnε2
          _ = 12800 * (n * (q1 * q3) * lg n) * (ε * ε) := by ring
      have hA' : (Nn : ℝ) * ((Nn : ℝ) * (8 * lg n)) = ((Nn : ℝ) * Nn) * (8 * lg n) := by ring
      have hE : (Nn : ℝ) * (Δ * Tt) = Nn * Δ * Tt := by ring
      rw [hE]
      linarith
    exact le_of_mul_le_mul_left key hNr
  have hn8 : Real.exp (-(8 * (lg n : ℝ))) ≤ 1 / (n : ℝ) ^ 8 := by
    rw [Real.exp_neg, show 8 * (lg n : ℝ) = (8 : ℕ) * (lg n : ℝ) by norm_num, Real.exp_nat_mul,
      inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hnpos.le hexp 8)
  have htail := R_tail (N := Nn) (T := Tt) (thr := Δ) hNpos hLg hn8
  -- Nn² ≤ n^8
  have hN3 : (Nn : ℝ) ≤ 640032 * (n : ℝ) ^ 3 := by
    have hp2 : p1 ≤ 2 * n * (ε * n) := by linarith [mul_le_mul_of_nonneg_left hεn (by positivity : (0 : ℝ) ≤ 2 * n)]
    have : 320016 * n * p1 / ε ≤ 320016 * n * (2 * n) * n := by
      rw [div_le_iff₀ hε]
      calc 320016 * (n : ℝ) * p1 ≤ 320016 * n * (2 * n * (ε * n)) :=
            mul_le_mul_of_nonneg_left hp2 (by positivity)
        _ = 320016 * n * (2 * n) * n * ε := by ring
    have e : 320016 * (n : ℝ) * (2 * n) * n = 640032 * (n : ℝ) ^ 3 := by ring
    linarith
  have hNsq8 : (Nn : ℝ) * Nn ≤ (n : ℝ) ^ 8 := by
    have h1 : (Nn : ℝ) * Nn ≤ (640032 * (n : ℝ) ^ 3) * (640032 * (n : ℝ) ^ 3) :=
      mul_le_mul hN3 hN3 hNr.le (by positivity)
    have hn2 : (640032 : ℝ) * 640032 ≤ (n : ℝ) ^ 2 := by linarith [mul_le_mul hn20r hn20r (by positivity) hnpos.le]
    have : (640032 * (n : ℝ) ^ 3) * (640032 * (n : ℝ) ^ 3) = (640032 * 640032) * (n : ℝ) ^ 6 := by ring
    rw [this] at h1
    have h6 : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
    calc (Nn : ℝ) * Nn ≤ (640032 * 640032) * (n : ℝ) ^ 6 := h1
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hn2 h6
      _ = (n : ℝ) ^ 8 := by ring
  -- combine
  refine ⟨Δ, ?_⟩
  have hNT : (0 : ℝ) ≤ (Nn : ℝ) ^ Tt := by positivity
  have t1 : (Nn : ℝ) ^ Tt * (Nn * Δ) ≤ (Nn : ℝ) ^ Tt * (100 * n * (th + 1)) := by
    have : ((Nn * Δ : ℕ) : ℝ) ≤ ((100 * n * (th + 1) : ℕ) : ℝ) := by exact_mod_cast hΔN
    push_cast at this
    exact mul_le_mul_of_nonneg_left this hNT
  have t2 : (Nn : ℝ) * (Nn * (((Nn - (Δ + 1) : ℕ) : ℝ)) ^ Tt) ≤ (Nn : ℝ) ^ Tt := by
    have h1 : (Nn : ℝ) * (Nn * (((Nn - (Δ + 1) : ℕ) : ℝ)) ^ Tt) ≤
        (Nn : ℝ) * Nn * ((Nn : ℝ) ^ Tt * (1 / (n : ℝ) ^ 8)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left htail (by positivity)
    have h2 : (Nn : ℝ) * Nn * ((Nn : ℝ) ^ Tt * (1 / (n : ℝ) ^ 8)) ≤ (n : ℝ) ^ 8 * ((Nn : ℝ) ^ Tt * (1 / (n : ℝ) ^ 8)) :=
      mul_le_mul_of_nonneg_right hNsq8 (by positivity)
    have h3 : (n : ℝ) ^ 8 * ((Nn : ℝ) ^ Tt * (1 / (n : ℝ) ^ 8)) = (Nn : ℝ) ^ Tt := by
      field_simp
    linarith
  have hth0 : (0 : ℝ) ≤ th := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 100 * n * (th + 1) := by linarith [mul_nonneg hnpos.le hth0]
  have h2 : (Nn : ℝ) ^ Tt ≤ (Nn : ℝ) ^ Tt * (100 * n * (th + 1)) := le_mul_of_one_le_right hNT h1
  have h3 : ((th : ℝ) + 1) * ((Nn : ℝ) ^ Tt * (200 * n)) =
      2 * ((Nn : ℝ) ^ Tt * (100 * n * (th + 1))) := by ring
  rw [h3]
  linarith

end Numerics

end MTSPS9F

end TAUD2


open scoped Classical in
open MTSPS9E MetricTSPSublinear in
theorem solution {n : ℕ} {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : ∃ Δ : ℕ,
    ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ (MTSPS9F.TpE (Par.std ε a) n) * ((2 ^ (Par.std ε a).mU n : ℕ) * Δ) +
      ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) * ((2 ^ (Par.std ε a).mU n : ℕ) *
        (((2 ^ (Par.std ε a).mU n - (Δ + 1) : ℕ) : ℝ)) ^ (MTSPS9F.TpE (Par.std ε a) n)) ≤
      (((Par.std ε a).thr n : ℝ) + 1) *
        (((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ (MTSPS9F.TpE (Par.std ε a) n) * (200 * n)) :=
  MTSPS9F.xp_num hε hε7 ha ha' hn
