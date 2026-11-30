-- Prove2me | solution 1 for MetricTSPSublinear.alg91e_tauHat_acc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:31:07.565785+00:00
-- url     : https://prove2.me/submissions/318fe0d5-6c45-4b11-ae1a-c218e1573a00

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

section ASM0
-- from Solutions.C813.Tree

open scoped Classical

namespace MTSP813
open SimpleGraph MetricTSPSublinear

variable {n : ℕ}

abbrev graphOf (E : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))

lemma pathEdges_subset (E : Finset (Sym2 (Fin n))) (u v : Fin n) : pathEdges E u v ⊆ E :=
  Finset.filter_subset _ _

lemma mem_pathEdges {E : Finset (Sym2 (Fin n))} {u v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ pathEdges E u v ↔
      e ∈ E ∧ ¬ (SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e})).Reachable u v := by
  unfold pathEdges; simp

lemma pathEdges_triangle (E : Finset (Sym2 (Fin n))) (u v w : Fin n) :
    pathEdges E u w ⊆ pathEdges E u v ∪ pathEdges E v w := by
  intro e he
  rw [mem_pathEdges] at he
  rw [Finset.mem_union, mem_pathEdges, mem_pathEdges]
  by_contra h
  push Not at h
  exact he.2 ((h.1 he.1).trans (h.2 he.1))

lemma reach_of_not_mem {E : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)} :
    ∀ {u v : Fin n} (q : (graphOf E).Walk u v), e ∉ q.edges →
      (SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e})).Reachable u v := by
  intro u v q
  induction q with
  | nil => intro _; exact Reachable.refl _
  | @cons a b c h q ih =>
    intro he
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    have hadj : (SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e})).Adj a b := by
      rw [fromEdgeSet_adj] at h ⊢
      exact ⟨⟨h.1, fun h' => he.1 (h'.symm ▸ rfl)⟩, h.2⟩
    exact hadj.reachable.trans (ih he.2)

lemma pathEdges_subset_walk {E : Finset (Sym2 (Fin n))} {u v : Fin n} (q : (graphOf E).Walk u v) :
    ∀ e ∈ pathEdges E u v, e ∈ q.edges := by
  intro e he
  by_contra h
  exact (mem_pathEdges.mp he).2 (reach_of_not_mem q h)

lemma mem_pathEdges_of_path {E : Finset (Sym2 (Fin n))} (hac : (graphOf E).IsAcyclic) {u v : Fin n}
    (p : (graphOf E).Walk u v) (hp : p.IsPath) : ∀ e ∈ p.edges, e ∈ pathEdges E u v := by
  intro e he
  have heE : e ∈ E := by
    have := p.edges_subset_edgeSet he
    rw [edgeSet_fromEdgeSet] at this
    exact this.1
  rw [mem_pathEdges]
  refine ⟨heE, ?_⟩
  rintro ⟨q⟩
  have hle : SimpleGraph.fromEdgeSet ((E : Set (Sym2 (Fin n))) \ {e}) ≤ graphOf E :=
    fromEdgeSet_mono Set.sdiff_subset
  let q' := q.bypass
  have hq' : q'.IsPath := q.bypass_isPath
  have heq : (⟨q'.mapLe hle, hq'.mapLe hle⟩ : (graphOf E).Path u v) = ⟨p, hp⟩ :=
    (hac.subsingleton_path u v).elim _ _
  have hmem : e ∈ (q'.mapLe hle).edges := by
    have := congrArg Subtype.val heq
    simp only at this
    rw [this]; exact he
  rw [Walk.edges_mapLe_eq_edges] at hmem
  have := q'.edges_subset_edgeSet hmem
  rw [edgeSet_fromEdgeSet] at this
  exact this.1.2 rfl

lemma walk_exit (F : Finset (Fin n)) {G : SimpleGraph (Fin n)} :
    ∀ {v x : Fin n} (p : G.Walk v x), v ∈ F → x ∉ F →
      ∃ b c, ∃ h : G.Adj b c, ∃ q : G.Walk v b, ∃ r : G.Walk c x,
        b ∈ F ∧ c ∉ F ∧ p = q.append (Walk.cons h r) := by
  intro v x p
  induction p with
  | nil => intro hv hx; exact absurd hv hx
  | @cons a y z h p ih =>
    intro ha hz
    by_cases hy : y ∈ F
    · obtain ⟨b, c, hbc, q, r, hb, hc, hp⟩ := ih hy hz
      exact ⟨b, c, hbc, Walk.cons h q, r, hb, hc, by rw [hp, Walk.cons_append]⟩
    · exact ⟨a, y, h, Walk.nil, p, ha, hy, by rw [Walk.nil_append]⟩

lemma exists_exit_edge {E : Finset (Sym2 (Fin n))} (hT : (graphOf E).IsTree) (F : Finset (Fin n))
    {v x : Fin n} (hv : v ∈ F) (hx : x ∉ F) :
    ∃ b c, b ∈ F ∧ c ∉ F ∧ s(b, c) ∈ E ∧ s(b, c) ∈ pathEdges E v x ∧
      pathEdges E v b ⊆ (pathEdges E v x).erase s(b, c) := by
  obtain ⟨p0⟩ := hT.connected.preconnected v x
  let p := p0.bypass
  have hp : p.IsPath := p0.bypass_isPath
  obtain ⟨b, c, hbc, q, r, hb, hc, hpq⟩ := walk_exit F p hv hx
  have hedges : p.edges = q.edges ++ s(b, c) :: r.edges := by
    rw [hpq, Walk.edges_append, Walk.edges_cons]
  have hnd := hp.isTrail.edges_nodup
  rw [hedges] at hnd
  have hbcq : s(b, c) ∉ q.edges := by
    intro hm
    rw [List.nodup_append] at hnd
    exact hnd.2.2 _ hm _ List.mem_cons_self rfl
  have hsub : ∀ e ∈ q.edges, e ∈ pathEdges E v x := fun e he =>
    mem_pathEdges_of_path hT.isAcyclic p hp e (by rw [hedges]; exact List.mem_append_left _ he)
  have hbcmem : s(b, c) ∈ pathEdges E v x :=
    mem_pathEdges_of_path hT.isAcyclic p hp _ (by rw [hedges]; simp)
  refine ⟨b, c, hb, hc, pathEdges_subset E v x hbcmem, hbcmem, ?_⟩
  intro e he
  have heq := pathEdges_subset_walk q e he
  rw [Finset.mem_erase]
  exact ⟨fun h => hbcq (h ▸ heq), hsub e heq⟩

lemma treeDist_triangle (E : Finset (Sym2 (Fin n))) (f : Sym2 (Fin n) → ℝ) (hf : ∀ e ∈ E, 0 ≤ f e)
    (u v w : Fin n) : treeDist E f u w ≤ treeDist E f u v + treeDist E f v w := by
  unfold treeDist
  have h1 : ∑ e ∈ pathEdges E u w, f e ≤ ∑ e ∈ pathEdges E u v ∪ pathEdges E v w, f e :=
    Finset.sum_le_sum_of_subset_of_nonneg (pathEdges_triangle E u v w) (fun e he _ => by
      rcases Finset.mem_union.mp he with h | h
      · exact hf e (pathEdges_subset E u v h)
      · exact hf e (pathEdges_subset E v w h))
  have h2 := Finset.sum_union_inter (s₁ := pathEdges E u v) (s₂ := pathEdges E v w) (f := f)
  have h3 : 0 ≤ ∑ e ∈ pathEdges E u v ∩ pathEdges E v w, f e :=
    Finset.sum_nonneg (fun e he => hf e (pathEdges_subset E u v (Finset.mem_inter.mp he).1))
  linarith

lemma treeDist_mono (E : Finset (Sym2 (Fin n))) {f g : Sym2 (Fin n) → ℝ} (h : ∀ e ∈ E, f e ≤ g e)
    (u v : Fin n) : treeDist E f u v ≤ treeDist E g u v :=
  Finset.sum_le_sum (fun e he => h e (pathEdges_subset E u v he))

lemma exit_bound {E : Finset (Sym2 (Fin n))} (hT : (graphOf E).IsTree) (F : Finset (Fin n))
    {v x : Fin n} (hv : v ∈ F) (hx : x ∉ F) (f : Sym2 (Fin n) → ℝ) (hf : ∀ e ∈ E, 0 ≤ f e) :
    ∃ b c, b ∈ F ∧ c ∉ F ∧ s(b, c) ∈ E ∧ treeDist E f v b + f s(b, c) ≤ treeDist E f v x := by
  obtain ⟨b, c, hb, hc, hE, hmem, hsub⟩ := exists_exit_edge hT F hv hx
  refine ⟨b, c, hb, hc, hE, ?_⟩
  unfold treeDist
  rw [← Finset.add_sum_erase _ _ hmem]
  have : ∑ e ∈ pathEdges E v b, f e ≤ ∑ e ∈ (pathEdges E v x).erase s(b, c), f e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e he _ =>
      hf e (pathEdges_subset E v x (Finset.mem_of_mem_erase he)))
  linarith

end MTSP813

end ASM0


section ASM1
-- from Solutions.C813.Correct

open scoped Classical

namespace MTSP813

lemma correct_one {α : Type*} [Fintype α] (s : α → ℝ) (hs : ∀ e, 0 ≤ s e) (P : Finset α) (b : ℝ)
    (hb : 0 ≤ b) :
    ∃ s' : α → ℝ, (∀ e, 0 ≤ s' e) ∧ (∀ e, s' e ≤ s e) ∧ ∑ e ∈ P, s' e ≤ b ∧
      ∑ e, (s e - s' e) ≤ max 0 (∑ e ∈ P, s e - b) := by
  by_cases h : ∑ e ∈ P, s e ≤ b
  · exact ⟨s, hs, fun _ => le_rfl, h, by simp⟩
  · push Not at h
    set σ := ∑ e ∈ P, s e with hσ
    have hσpos : 0 < σ := lt_of_le_of_lt hb h
    have hq0 : 0 ≤ b / σ := div_nonneg hb hσpos.le
    have hq1 : b / σ ≤ 1 := (div_le_one hσpos).mpr h.le
    refine ⟨fun e => if e ∈ P then s e * (b / σ) else s e, ?_, ?_, ?_, ?_⟩
    · intro e; dsimp only; split_ifs
      · exact mul_nonneg (hs e) hq0
      · exact hs e
    · intro e; dsimp only; split_ifs
      · exact mul_le_of_le_one_right (hs e) hq1
      · exact le_rfl
    · have : ∑ e ∈ P, (if e ∈ P then s e * (b / σ) else s e) = ∑ e ∈ P, s e * (b / σ) :=
        Finset.sum_congr rfl (fun e he => by rw [if_pos he])
      rw [this, ← Finset.sum_mul, ← hσ, mul_div_cancel₀ _ hσpos.ne']
    · have h1 : ∑ e, (s e - if e ∈ P then s e * (b / σ) else s e) =
          ∑ e ∈ P, (s e - if e ∈ P then s e * (b / σ) else s e) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ P)
        intro e _ he; rw [if_neg he]; ring
      have h2 : ∑ e ∈ P, (s e - if e ∈ P then s e * (b / σ) else s e) = σ - b := by
        rw [Finset.sum_congr rfl (fun e he => by rw [if_pos he])]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hσ, mul_div_cancel₀ _ hσpos.ne']
      rw [h1, h2]; exact le_max_right _ _

lemma correct_all {α κ : Type*} [Fintype α] (c : α → ℝ) (hc : ∀ e, 0 ≤ c e) (P : κ → Finset α)
    (b : κ → ℝ) (K : Finset κ) (hb : ∀ k ∈ K, 0 ≤ b k) :
    ∃ s : α → ℝ, (∀ e, 0 ≤ s e) ∧ (∀ e, s e ≤ c e) ∧ (∀ k ∈ K, ∑ e ∈ P k, s e ≤ b k) ∧
      ∑ e, (c e - s e) ≤ ∑ k ∈ K, max 0 (∑ e ∈ P k, c e - b k) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨c, hc, fun _ => le_rfl, by simp, by simp⟩
  | @insert k K hk ih =>
    obtain ⟨s, hs0, hsc, hsK, hcost⟩ := ih (fun k' hk' => hb k' (Finset.mem_insert_of_mem hk'))
    obtain ⟨s', hs'0, hs's, hs'P, hcost'⟩ :=
      correct_one s hs0 (P k) (b k) (hb k (Finset.mem_insert_self k K))
    refine ⟨s', hs'0, fun e => (hs's e).trans (hsc e), ?_, ?_⟩
    · intro k' hk'
      rcases Finset.mem_insert.mp hk' with rfl | hk'
      · exact hs'P
      · exact (Finset.sum_le_sum (fun e _ => hs's e)).trans (hsK k' hk')
    · rw [Finset.sum_insert hk]
      have hsplit : ∑ e, (c e - s' e) = ∑ e, (c e - s e) + ∑ e, (s e - s' e) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun e _ => by ring)
      have hmono : max 0 (∑ e ∈ P k, s e - b k) ≤ max 0 (∑ e ∈ P k, c e - b k) := by
        apply max_le_max le_rfl
        linarith [Finset.sum_le_sum (fun e (_ : e ∈ P k) => hsc e)]
      linarith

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

lemma edgeCost_mk (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u) (a b : Fin n) :
    DoublingMST.edgeCost d s(a, b) = d a b := by
  simp only [DoublingMST.edgeCost, Sym2.lift_mk, hsymm b a, min_self]

lemma insideEdges_subset (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) : insideEdges E F ⊆ E :=
  Finset.filter_subset _ _

lemma sum_indicator_le_one {ι : Type*} [Fintype ι] (F : ι → Finset (Fin n))
    (hF : Pairwise fun j k => Disjoint (F j) (F k)) (a : Fin n) :
    ∑ j, (if a ∈ F j then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  exact_mod_cast Finset.card_le_one.mpr (fun j hj k hk => by
    by_contra hne
    exact Finset.disjoint_left.mp (hF hne) (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2)

lemma crossPairs_injOn (E : Finset (Sym2 (Fin n))) (F : Finset (Fin n)) :
    Set.InjOn (fun p : Fin n × Fin n => s(p.1, p.2)) (crossPairs E F) := by
  intro p hp q hq hpq
  obtain ⟨-, -, hp1, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, -, hq1, hq2⟩ := Finset.mem_filter.mp hq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exact absurd (h1 ▸ hp1) hq2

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

lemma isAnc_refl (u : V) : T.IsAnc u u := ⟨0, rfl⟩

lemma isAnc_trans {x y u : V} (h1 : T.IsAnc x y) (h2 : T.IsAnc y u) : T.IsAnc x u := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2
  exact ⟨a + b, Function.iterate_add_apply _ _ _ _⟩

lemma isAnc_par (u : V) : T.IsAnc (T.par u) u := ⟨1, rfl⟩

lemma isAnc_of_par {x u : V} (h : T.IsAnc x (T.par u)) : T.IsAnc x u := isAnc_trans h (isAnc_par u)

lemma isAnc_par_of_succ {u x : V} {k : ℕ} (h : T.par^[k + 1] u = x) : T.par^[k] (T.par u) = x :=
  (Function.iterate_succ_apply _ _ _).symm.trans h

lemma isAnc_cases {x u : V} (h : T.IsAnc x u) : x = u ∨ T.IsAnc x (T.par u) := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | zero => left; rfl
  | succ k => right; exact ⟨k, isAnc_par_of_succ rfl⟩

lemma iterate_root (k : ℕ) : T.par^[k] T.root = T.root := Function.iterate_fixed T.par_root k

lemma eq_root_of_isAnc_root {x : V} (h : T.IsAnc x T.root) : x = T.root := by
  obtain ⟨k, rfl⟩ := h; exact iterate_root k

lemma eq_root_of_isAnc_par {u : V} (h : T.IsAnc u (T.par u)) : u = T.root := by
  obtain ⟨k, hk⟩ := h
  have hk' : T.par^[k + 1] u = u := by rw [Function.iterate_succ_apply]; exact hk
  have hper : ∀ i, T.par^[(k + 1) * i] u = u := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ, Function.iterate_add_apply, hk', ih]
  obtain ⟨K, hK⟩ := T.reach u
  have hle : K ≤ (k + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos k)
  have := hper K
  rw [← Nat.sub_add_cancel hle, Function.iterate_add_apply, hK, iterate_root] at this
  exact this.symm

lemma isAnc_antisymm {x u : V} (h1 : T.IsAnc x u) (h2 : T.IsAnc u x) : x = u := by
  rcases isAnc_cases h1 with h | h
  · exact h
  · have hu : u = T.root := eq_root_of_isAnc_par (isAnc_trans h2 h)
    subst hu; exact eq_root_of_isAnc_root h1

lemma isAnc_total {x y u : V} (hx : T.IsAnc x u) (hy : T.IsAnc y u) : T.IsAnc x y ∨ T.IsAnc y x := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rcases le_total a b with h | h
  · right; exact ⟨b - a, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · left; exact ⟨a - b, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩

lemma isAnc_par_of_ne {y x : V} (h : T.IsAnc y x) (hne : y ≠ x) : T.IsAnc y (T.par x) := by
  rcases isAnc_cases h with h | h
  · exact absurd h hne
  · exact h

lemma mem_anc {x u : V} : x ∈ T.anc u ↔ x ≠ T.root ∧ T.IsAnc x u := by simp [anc]

lemma anc_mono {x u : V} (h : T.IsAnc x u) : T.anc x ⊆ T.anc u := fun y hy => by
  rw [mem_anc] at hy ⊢; exact ⟨hy.1, isAnc_trans hy.2 h⟩

lemma mem_up {r u x : V} : x ∈ T.up r u ↔ x ≠ T.root ∧ T.IsAnc x u ∧ ¬ T.IsAnc x r := by
  unfold up; rw [Finset.mem_sdiff, mem_anc, mem_anc]; tauto

lemma up_self (r : V) : T.up r r = ∅ := Finset.sdiff_self _

lemma up_mono (r : V) {a b : V} (h : T.IsAnc a b) : T.up r a ⊆ T.up r b :=
  Finset.sdiff_subset_sdiff (anc_mono h) le_rfl

lemma isAnc_of_mem_up {r u x : V} (hr : T.IsAnc r u) (hx : x ∈ T.up r u) :
    T.IsAnc r x ∧ x ≠ r ∧ x ≠ T.root ∧ T.IsAnc x u := by
  rw [mem_up] at hx
  rcases isAnc_total hx.2.1 hr with h | h
  · exact absurd h hx.2.2
  · exact ⟨h, fun e => hx.2.2 (e ▸ isAnc_refl _), hx.1, hx.2.1⟩

lemma up_step {r u : V} (hr : T.IsAnc r u) (hu : u ≠ r) :
    u ≠ T.root ∧ T.IsAnc r (T.par u) ∧ T.up r u = insert u (T.up r (T.par u)) ∧
      u ∉ T.up r (T.par u) := by
  have hroot : u ≠ T.root := by
    rintro rfl; exact hu (eq_root_of_isAnc_root hr).symm
  have hpar : T.IsAnc r (T.par u) := isAnc_par_of_ne hr (Ne.symm hu)
  refine ⟨hroot, hpar, ?_, ?_⟩
  · ext x
    rw [Finset.mem_insert, mem_up, mem_up]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases isAnc_cases h2 with rfl | h2
      · left; rfl
      · right; exact ⟨h1, h2, h3⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hroot, isAnc_refl _, fun h => hu (isAnc_antisymm h hr)⟩
      · exact ⟨h1, isAnc_of_par h2, h3⟩
  · rw [mem_up]; rintro ⟨-, h, -⟩; exact hroot (eq_root_of_isAnc_par h)

lemma up_split {r u x : V} (hr : T.IsAnc r u) (hx : x ∈ T.up r u) :
    T.up r u = (T.anc u \ T.anc x) ∪ T.up r x ∧ Disjoint (T.anc u \ T.anc x) (T.up r x) := by
  obtain ⟨hrx, -, -, hxu⟩ := isAnc_of_mem_up hr hx
  have h1 := anc_mono hrx
  have h2 := anc_mono hxu
  refine ⟨?_, ?_⟩
  · ext y; simp only [up, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hy1, hy2⟩; by_cases hy : y ∈ T.anc x
      · right; exact ⟨hy, hy2⟩
      · left; exact ⟨hy1, hy⟩
    · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
      · exact ⟨hy1, fun h => hy2 (h1 h)⟩
      · exact ⟨h2 hy1, hy2⟩
  · rw [Finset.disjoint_left]; intro y hy hy'
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hy').1

lemma up_induction (r : V) {P : V → Prop} (h0 : P r)
    (hs : ∀ u, T.IsAnc r u → u ≠ r → P (T.par u) → P u) : ∀ u, T.IsAnc r u → P u := by
  intro u ⟨k, hk⟩
  induction k generalizing u with
  | zero => simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact h0
  | succ k ih =>
    by_cases hu : u = r
    · subst hu; exact h0
    · exact hs u ⟨k + 1, hk⟩ hu (ih (T.par u) (isAnc_par_of_succ hk))

lemma first_entry (S : Finset V) {y v : V} (hy : y ∈ S) (hv : v ∉ S) (h : T.IsAnc y v) :
    ∃ z, T.IsAnc z v ∧ z ∉ S ∧ T.par z ∈ S ∧ T.IsAnc y (T.par z) := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing v with
  | zero => simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact absurd hy hv
  | succ k ih =>
    by_cases hp : T.par v ∈ S
    · exact ⟨v, isAnc_refl v, hv, hp, ⟨k, isAnc_par_of_succ hk⟩⟩
    · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := ih hp (isAnc_par_of_succ hk)
      exact ⟨z, isAnc_of_par hz1, hz2, hz3, hz4⟩

lemma mem_of_upClosed {H : Finset V} (hH : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H) {x y : V}
    (hy : y ∈ H) (hxy : T.IsAnc x y) (hx : x ≠ T.root) : x ∈ H := by
  obtain ⟨k, hk⟩ := hxy
  induction k generalizing y with
  | zero => simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact hy
  | succ k ih =>
    have hp : T.par y ≠ T.root := by
      intro h; apply hx; rw [← hk, Function.iterate_succ_apply, h, iterate_root]
    exact ih (hH y hy hp) (isAnc_par_of_succ hk)

noncomputable def att (T : RTree V) (H : Finset V) (u : V) : V :=
  T.par^[Nat.find (show ∃ k, T.par^[k] u ∈ H ∨ T.par^[k] u = T.root from
    ⟨_, Or.inr (T.reach u).choose_spec⟩)] u

lemma att_isAnc (H : Finset V) (u : V) : T.IsAnc (T.att H u) u := ⟨_, rfl⟩

lemma att_mem (H : Finset V) (u : V) : T.att H u ∈ H ∨ T.att H u = T.root :=
  Nat.find_spec (p := fun k => T.par^[k] u ∈ H ∨ T.par^[k] u = T.root) _

lemma not_mem_of_mem_up_att {H : Finset V} {u y : V} (hy : y ∈ T.up (T.att H u) u) : y ∉ H := by
  rw [mem_up] at hy
  obtain ⟨hyr, ⟨i, rfl⟩, hya⟩ := hy
  set k := Nat.find (show ∃ k, T.par^[k] u ∈ H ∨ T.par^[k] u = T.root from
    ⟨_, Or.inr (T.reach u).choose_spec⟩) with hk
  by_cases hik : k ≤ i
  · exfalso; apply hya
    refine ⟨i - k, ?_⟩
    change T.par^[i - k] (T.par^[k] u) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hik]
  · push Not at hik
    have := Nat.find_min (p := fun k => T.par^[k] u ∈ H ∨ T.par^[k] u = T.root) _ hik
    exact fun h => this (Or.inl h)

lemma att_unique {H : Finset V} {u r : V} (hr : T.IsAnc r u) (hrH : r ∈ H ∨ r = T.root)
    (hpath : ∀ y ∈ T.up r u, y ∉ H) : T.att H u = r := by
  set a := T.att H u
  have ha : T.IsAnc a u := att_isAnc H u
  rcases isAnc_total ha hr with h | h
  · by_contra hne
    have hrr : r ≠ T.root := by
      intro e; subst e; exact hne (eq_root_of_isAnc_root h)
    have hrH' : r ∈ H := hrH.resolve_right hrr
    refine not_mem_of_mem_up_att (T := T) (u := u) ?_ hrH'
    rw [mem_up]; exact ⟨hrr, hr, fun h' => hne (isAnc_antisymm h h')⟩
  · by_contra hne
    have har : a ≠ T.root := by
      intro e; rw [e] at h; exact hne (e.trans (eq_root_of_isAnc_root h).symm)
    have haH : a ∈ H := (att_mem (T := T) H u).resolve_right har
    refine hpath a ?_ haH
    rw [mem_up]; exact ⟨har, ha, fun h' => hne (isAnc_antisymm h' h)⟩

end RTree

end MTSP814E

end ASM3


section ASM4
-- from Solutions.C814.Union

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

variable {V : Type*} [Fintype V]

lemma mem_segsOn {S : Finset V} {N : V → ℕ} {p : V × ℕ} : p ∈ segsOn S N ↔ p.1 ∈ S ∧ p.2 < N p.1 := by
  constructor
  · intro h
    obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx'
    exact ⟨hx, Finset.mem_range.mp hk⟩
  · intro h
    exact Finset.mem_biUnion.mpr ⟨p.1, h.1, Finset.mem_image.mpr ⟨p.2, Finset.mem_range.mpr h.2, rfl⟩⟩

lemma mem_segsOf {N : V → ℕ} {p : V × ℕ} : p ∈ segsOf N ↔ p.2 < N p.1 := by
  simp [segsOf, mem_segsOn]

lemma sum_segsOn {M : Type*} [AddCommMonoid M] (S : Finset V) (N : V → ℕ) (f : V × ℕ → M) :
    ∑ p ∈ segsOn S N, f p = ∑ x ∈ S, ∑ k ∈ Finset.range (N x), f (x, k) :=
  Finset.sum_finset_product _ S (fun x => Finset.range (N x)) (fun p => by simp [mem_segsOn])

namespace RTree

variable (T : RTree V)

variable {T}

lemma sum_up_step {r u : V} (hr : T.IsAnc r u) (hu : u ≠ r) (f : V → ℕ) :
    ∑ y ∈ T.up r u, f y = f u + ∑ y ∈ T.up r (T.par u), f y := by
  obtain ⟨-, -, heq, hnot⟩ := up_step hr hu
  rw [heq, Finset.sum_insert hnot]

lemma chain_search (r : V) (Δ : V → ℕ) :
    ∀ w, T.IsAnc r w → ∀ pos, pos < ∑ y ∈ T.up r w, Δ y →
      ∃ y ∈ T.up r w, ∑ z ∈ T.up r (T.par y), Δ z ≤ pos ∧
        pos < ∑ z ∈ T.up r (T.par y), Δ z + Δ y := by
  refine up_induction r ?_ ?_
  · intro pos h; rw [up_self] at h; simp at h
  · intro u hr hu ih pos h
    obtain ⟨-, hpar, heq, -⟩ := up_step hr hu
    rw [sum_up_step hr hu] at h
    by_cases hp : pos < ∑ y ∈ T.up r (T.par u), Δ y
    · obtain ⟨y, hy, h1, h2⟩ := ih pos hp
      exact ⟨y, by rw [heq]; exact Finset.mem_insert_of_mem hy, h1, h2⟩
    · push Not at hp
      exact ⟨u, by rw [heq]; exact Finset.mem_insert_self _ _, hp, by omega⟩

lemma pos_lt {r x x' : V} (N : V → ℕ) (hrx : T.IsAnc r x) (hxr : x ≠ r) (hrx' : T.IsAnc r x')
    (hx'r : x' ≠ r) (h : T.IsAnc x' x) (hne : x' ≠ x) {k k' : ℕ} (hk : k < N x) (hk' : k' < N x') :
    ∑ y ∈ T.up r x', N y - k' - 1 < ∑ y ∈ T.up r x, N y - k - 1 := by
  have h1 := sum_up_step hrx hxr N
  have h2 := sum_up_step hrx' hx'r N
  have h3 : ∑ y ∈ T.up r x', N y ≤ ∑ y ∈ T.up r (T.par x), N y :=
    Finset.sum_le_sum_of_subset (up_mono r (isAnc_par_of_ne h hne))
  omega

theorem union_bound (r : V) (W : Finset V) (hW : ∀ u ∈ W, T.IsAnc r u) (N c : V → ℕ)
    (hc : ∀ x, c x ≤ N x) :
    ((segsOf N).filter fun p => ∃ u ∈ W, p.1 ∈ T.up r u ∧
        ∑ y ∈ T.up r u, c y < T.segIdx N u p.1 p.2).card ≤
      ∑ x ∈ W.biUnion (T.up r), (N x - c x) := by
  set D := (segsOf N).filter fun p => ∃ u ∈ W, p.1 ∈ T.up r u ∧
        ∑ y ∈ T.up r u, c y < T.segIdx N u p.1 p.2 with hD
  set X := W.biUnion (T.up r) with hX
  set Δ : V → ℕ := fun x => N x - c x with hΔ
  set dep : V → ℕ := fun x => ∑ y ∈ T.up r x, N y with hdep
  set Tg := segsOn X Δ with hTg
  have hTgcard : Tg.card = ∑ x ∈ X, Δ x := by
    rw [Finset.card_eq_sum_ones, sum_segsOn]; simp
  have hcΔ : ∀ S : Finset V, ∑ y ∈ S, c y + ∑ y ∈ S, Δ y = ∑ y ∈ S, N y := by
    intro S; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => by simp only [hΔ]; have := hc y; omega)
  have hΔN : ∀ S : Finset V, ∑ y ∈ S, Δ y ≤ ∑ y ∈ S, N y :=
    fun S => Finset.sum_le_sum (fun y _ => Nat.sub_le _ _)
  have hXr : ∀ y ∈ X, T.IsAnc r y := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := Finset.mem_biUnion.mp hy
    exact (isAnc_of_mem_up (hW u hu) hyu).1
  let good : V × ℕ → V × ℕ → Prop := fun p q =>
    q ∈ Tg ∧ ∑ z ∈ T.up r (T.par q.1), Δ z + q.2 = dep p.1 - p.2 - 1 ∧ p.1 ∈ T.up r q.1
  have hex : ∀ p ∈ D, ∃ q, good p q := by
    intro p hp
    obtain ⟨hpN, u, huW, hxu, hlt⟩ := Finset.mem_filter.mp hp
    rw [mem_segsOf] at hpN
    have hr := hW u huW
    obtain ⟨hrx, hxr, hxroot, hxu'⟩ := isAnc_of_mem_up hr hxu
    obtain ⟨hsplit, hdisj⟩ := up_split hr hxu
    have hdu : dep u = ∑ y ∈ T.anc u \ T.anc p.1, N y + dep p.1 := by
      simp only [hdep]; rw [hsplit, Finset.sum_union hdisj]
    have hdx : dep p.1 = N p.1 + dep (T.par p.1) := sum_up_step hrx hxr N
    have hcu : ∑ y ∈ T.up r u, c y + ∑ y ∈ T.up r u, Δ y = dep u := hcΔ _
    simp only [segIdx] at hlt
    have hpos : dep p.1 - p.2 - 1 < ∑ y ∈ T.up r u, Δ y := by omega
    obtain ⟨y, hyu, h1, h2⟩ := chain_search r Δ u hr _ hpos
    obtain ⟨hry, hyr, -, hyu'⟩ := isAnc_of_mem_up hr hyu
    refine ⟨(y, dep p.1 - p.2 - 1 - ∑ z ∈ T.up r (T.par y), Δ z), ?_, ?_, ?_⟩
    · rw [mem_segsOn]
      exact ⟨Finset.mem_biUnion.mpr ⟨u, huW, hyu⟩, show _ < Δ y by omega⟩
    · dsimp only; omega
    · have key : T.IsAnc p.1 y := by
        rcases isAnc_total hxu' hyu' with h | h
        · exact h
        · by_cases hyx : y = p.1
          · rw [hyx]; exact isAnc_refl _
          · exfalso
            have e1 := sum_up_step hry hyr Δ
            have e2 := hΔN (T.up r y)
            have e3 : ∑ z ∈ T.up r y, N z ≤ dep (T.par p.1) :=
              Finset.sum_le_sum_of_subset (up_mono r (isAnc_par_of_ne h hyx))
            omega
      exact mem_up.mpr ⟨hxroot, key, (mem_up.mp hxu).2.2⟩
  let f : V × ℕ → V × ℕ := fun p => if h : ∃ q, good p q then h.choose else p
  have hf : ∀ p ∈ D, good p (f p) := by
    intro p hp
    have h := hex p hp
    simp only [f, dif_pos h]
    exact h.choose_spec
  rw [← hTgcard]
  refine Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1) ?_
  intro p hp p' hp' hpp
  obtain ⟨hq, he, hm⟩ := hf p hp
  obtain ⟨-, he', hm'⟩ := hf p' hp'
  rw [← hpp] at he' hm'
  have hpN := mem_segsOf.mp (Finset.mem_filter.mp hp).1
  have hpN' := mem_segsOf.mp (Finset.mem_filter.mp hp').1
  have hrq := hXr _ (mem_segsOn.mp hq).1
  obtain ⟨hrx, hxr, -, hxq⟩ := isAnc_of_mem_up hrq hm
  obtain ⟨hrx', hxr', -, hxq'⟩ := isAnc_of_mem_up hrq hm'
  have hpos : dep p.1 - p.2 - 1 = dep p'.1 - p'.2 - 1 := by omega
  by_cases hx : p.1 = p'.1
  · have : p.2 = p'.2 := by
      rw [← hx] at hpos hpN'
      simp only [hdep] at hpos
      have hdx : dep p.1 = N p.1 + dep (T.par p.1) := sum_up_step hrx hxr N
      simp only [hdep] at hdx
      omega
    exact Prod.ext hx this
  · exfalso
    rcases isAnc_total hxq hxq' with h | h
    · have := pos_lt N hrx' hxr' hrx hxr h hx hpN' hpN
      simp only [hdep] at hpos; omega
    · have := pos_lt N hrx hxr hrx' hxr' h (Ne.symm hx) hpN hpN'
      simp only [hdep] at hpos; omega

end RTree

end MTSP814E

end ASM4


section ASM5
-- from Solutions.C814.Correct

open scoped Classical

namespace MTSP814E

lemma correct_one_nat {α : Type*} [Fintype α] (s : α → ℕ) (P : Finset α) :
    ∀ b : ℕ, ∃ s' : α → ℕ, (∀ e, s' e ≤ s e) ∧ (∀ e ∉ P, s' e = s e) ∧ ∑ e ∈ P, s' e ≤ b ∧
      ∑ e, s e ≤ ∑ e, s' e + (∑ e ∈ P, s e - b) := by
  induction P using Finset.induction_on with
  | empty => intro b; exact ⟨s, fun _ => le_rfl, fun _ _ => rfl, by simp, by simp⟩
  | @insert a P ha ih =>
    intro b
    obtain ⟨s1, h1, h2, h3, h4⟩ := ih (b - min (s a) b)
    have hs1a : s1 a = s a := h2 a ha
    have hP : ∑ e ∈ P, Function.update s1 a (min (s a) b) e = ∑ e ∈ P, s1 e :=
      Finset.sum_congr rfl (fun e he => Function.update_of_ne (by rintro rfl; exact ha he) _ _)
    refine ⟨Function.update s1 a (min (s a) b), ?_, ?_, ?_, ?_⟩
    · intro e
      by_cases he : e = a
      · subst he; rw [Function.update_self]; exact min_le_left _ _
      · rw [Function.update_of_ne he]; exact h1 e
    · intro e he
      rw [Function.update_of_ne (by rintro rfl; exact he (Finset.mem_insert_self _ _))]
      exact h2 e (fun h => he (Finset.mem_insert_of_mem h))
    · rw [Finset.sum_insert ha, Function.update_self, hP]
      omega
    · have e1 : ∑ e, s1 e = s1 a + ∑ e ∈ Finset.univ.erase a, s1 e :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      have e2 : ∑ e, Function.update s1 a (min (s a) b) e =
          min (s a) b + ∑ e ∈ Finset.univ.erase a, s1 e := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl (fun e he => Function.update_of_ne (Finset.ne_of_mem_erase he) _ _)
      rw [Finset.sum_insert ha]
      omega

lemma correct_all_nat {α κ : Type*} [Fintype α] (c0 : α → ℕ) (P : κ → Finset α) (b : κ → ℕ)
    (K : Finset κ) :
    ∃ c : α → ℕ, (∀ e, c e ≤ c0 e) ∧ (∀ k ∈ K, ∑ e ∈ P k, c e ≤ b k) ∧
      ∑ e, c0 e ≤ ∑ e, c e + ∑ k ∈ K, (∑ e ∈ P k, c0 e - b k) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨c0, fun _ => le_rfl, by simp, by simp⟩
  | @insert k K hk ih =>
    obtain ⟨s, hs1, hs2, hs3⟩ := ih
    obtain ⟨s', h1, -, h2, h3⟩ := correct_one_nat s (P k) (b k)
    refine ⟨s', fun e => (h1 e).trans (hs1 e), ?_, ?_⟩
    · intro k' hk'
      rcases Finset.mem_insert.mp hk' with rfl | hk'
      · exact h2
      · exact (Finset.sum_le_sum (fun e _ => h1 e)).trans (hs2 k' hk')
    · rw [Finset.sum_insert hk]
      have : ∑ e ∈ P k, s e - b k ≤ ∑ e ∈ P k, c0 e - b k :=
        Nat.sub_le_sub_right (Finset.sum_le_sum (fun e _ => hs1 e)) _
      omega

end MTSP814E

end ASM5


section ASM6
-- from Solutions.C814.Main

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E
open RTree

variable {V ι : Type*} [Fintype V] [Fintype ι]

lemma mem_allSegs {N : ι → V → ℕ} {s : ι × V × ℕ} : s ∈ allSegs N ↔ s.2.2 < N s.1 s.2.1 := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact mem_segsOf.mp hp
  · intro h
    exact Finset.mem_biUnion.mpr ⟨s.1, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨s.2, mem_segsOf.mpr h, rfl⟩⟩

lemma sum_allSegs {M : Type*} [AddCommMonoid M] (N : ι → V → ℕ) (f : ι × V × ℕ → M) :
    ∑ s ∈ allSegs N, f s = ∑ j, ∑ p ∈ segsOf (N j), f (j, p) :=
  Finset.sum_finset_product _ _ _ (fun s => by simp [mem_allSegs, mem_segsOf])

lemma conflict_symm {T : RTree V} {d : V → V → ℝ} {σ : ℝ} {F : ι → Finset V} {o : ι → V}
    {N : ι → V → ℕ} (hsymm : ∀ u v, d u v = d v u) {s s' : ι × V × ℕ}
    (h : Conflict T d σ F o N s s') : Conflict T d σ F o N s' s := by
  obtain ⟨hne, u, hu, v, hv, hxu, hxv, hlt⟩ := h
  exact ⟨Ne.symm hne, v, hv, u, hu, hxv, hxu, by rw [hsymm, add_comm]; exact hlt⟩

def InD1 (T : RTree V) (F : ι → Finset V) (o : ι → V) (N c : ι → V → ℕ) (s : ι × V × ℕ) : Prop :=
  ∃ u ∈ F s.1, s.2.1 ∈ T.up (o s.1) u ∧
    ∑ y ∈ T.up (o s.1) u, c s.1 y < T.segIdx (N s.1) u s.2.1 s.2.2

def InD2 (T : RTree V) (H : Finset V) (F : ι → Finset V) (N : ι → V → ℕ) (m : V → ℕ)
    (s : ι × V × ℕ) : Prop :=
  ∃ u ∈ F s.1, s.2.1 ∈ T.up (T.att H u) u ∧
    ∑ y ∈ T.up (T.att H u) u, min (N s.1 y) (m y) < T.segIdx (N s.1) u s.2.1 s.2.2

lemma cast_sub_le {σ W : ℝ} (a b : ℕ) (h1 : σ * a ≤ W) (h2 : σ * b ≤ W) :
    σ * ((a - b : ℕ) : ℝ) ≤ W - σ * b := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, mul_sub]; linarith
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simp; linarith

lemma clamp_le {σ W : ℝ} (a b : ℕ) (h1 : σ * a ≤ W) (h2 : σ * b ≤ W) :
    σ * ((a - min a b : ℕ) : ℝ) ≤ W - σ * b := by
  have : a - min a b = a - b := by omega
  rw [this]; exact cast_sub_le a b h1 h2

lemma sum_disj_le {S : ι → Finset V} (g : V → ℝ) (A : Finset V)
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) (hsub : ∀ j, S j ⊆ A) (hg : ∀ x ∈ A, 0 ≤ g x) :
    ∑ j, ∑ x ∈ S j, g x ≤ ∑ x ∈ A, g x := by
  rw [← Finset.sum_biUnion (fun i _ j _ hij => hS hij)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr fun j _ => hsub j)
    (fun x hx _ => hg x hx)

section Frag

variable {T : RTree V} {F : ι → Finset V} {o : ι → V} {H : Finset V}

lemma mem_up_att (hHup : ∀ x ∈ H, T.par x ≠ T.root → T.par x ∈ H) {r u x : V}
    (hx : x ∈ T.up r u) (hxH : x ∉ H) : x ∈ T.up (T.att H u) u := by
  obtain ⟨hxroot, hxu, -⟩ := mem_up.mp hx
  refine mem_up.mpr ⟨hxroot, hxu, fun h => ?_⟩
  rcases att_mem (T := T) H u with ha | ha
  · exact hxH (mem_of_upClosed hHup ha h hxroot)
  · rw [ha] at h; exact hxroot (eq_root_of_isAnc_root h)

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

lemma not_isAnc_par {x : Fin n} (hx : x ≠ T.root) : ¬ T.IsAnc x (T.par x) :=
  fun h => hx (eq_root_of_isAnc_par h)

lemma par_ne_self {x : Fin n} (hx : x ≠ T.root) : T.par x ≠ x :=
  fun h => not_isAnc_par hx ⟨0, h⟩

lemma edgeOf_injective : Function.Injective (edgeOf T) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · have hb : T.IsAnc b (T.par b) := ⟨1, by
      show T.par (T.par b) = b
      rw [← h1]; exact h2⟩
    have hbr := eq_root_of_isAnc_par hb
    rw [h1, hbr, T.par_root]

lemma mem_edges {e : Sym2 (Fin n)} : e ∈ edges T ↔ ∃ x, x ≠ T.root ∧ edgeOf T x = e := by
  simp [edges]

lemma edgeOf_mem {x : Fin n} (hx : x ≠ T.root) : edgeOf T x ∈ edges T := mem_edges.mpr ⟨x, hx, rfl⟩

lemma edgeOf_root_not_mem : edgeOf T T.root ∉ edges T := by
  rw [mem_edges]; rintro ⟨x, hx, h⟩; exact hx (edgeOf_injective h)

lemma isAnc_iff_par {x y : Fin n} (hy : y ≠ x) : T.IsAnc x y ↔ T.IsAnc x (T.par y) :=
  ⟨fun h => isAnc_par_of_ne h (Ne.symm hy), isAnc_of_par⟩

lemma reach_iter (S : Set (Sym2 (Fin n))) (u : Fin n) :
    ∀ k, (∀ i < k, T.par^[i] u ≠ T.root → edgeOf T (T.par^[i] u) ∈ S) →
      (fromEdgeSet S).Reachable u (T.par^[k] u) := by
  intro k
  induction k with
  | zero => intro _; exact Reachable.refl _
  | succ k ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    rw [Function.iterate_succ_apply']
    set z := T.par^[k] u
    by_cases hz : z = T.root
    · rw [hz, T.par_root]; rw [hz] at h1; exact h1
    · refine h1.trans (Adj.reachable ?_)
      rw [fromEdgeSet_adj]
      exact ⟨h k (by omega) hz, fun e => par_ne_self hz e.symm⟩

lemma reach_sep {x : Fin n} (hx : x ≠ T.root) (u v : Fin n) :
    (fromEdgeSet ((edges T : Set (Sym2 (Fin n))) \ {edgeOf T x})).Reachable u v ↔
      (T.IsAnc x u ↔ T.IsAnc x v) := by
  set G := fromEdgeSet ((edges T : Set (Sym2 (Fin n))) \ {edgeOf T x})
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | @cons a b c hab q ih =>
      refine Iff.trans ?_ ih
      rw [fromEdgeSet_adj] at hab
      obtain ⟨⟨hE, hne⟩, -⟩ := hab
      obtain ⟨y, hy, hye⟩ := mem_edges.mp (show s(a, b) ∈ edges T from hE)
      have hyx : y ≠ x := by
        rintro rfl; exact hne (by rw [Set.mem_singleton_iff, hye])
      rcases Sym2.eq_iff.mp hye with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isAnc_iff_par hyx
      · exact (isAnc_iff_par hyx).symm
  ·
    have key : ∀ w, (T.IsAnc x w → G.Reachable w x) ∧ (¬ T.IsAnc x w → G.Reachable w T.root) := by
      intro w
      refine ⟨fun ⟨k, hk⟩ => ?_, fun hw => ?_⟩
      · rw [← hk]
        refine reach_iter _ w k (fun i hi hr => ⟨edgeOf_mem hr, fun he => ?_⟩)
        have he' : T.par^[i] w = x := edgeOf_injective (Set.mem_singleton_iff.mp he)
        apply not_isAnc_par hx
        have h3 : T.par^[(k - i - 1).succ] (T.par^[i] w) = x := by
          rw [← Function.iterate_add_apply, show (k - i - 1).succ + i = k by omega]; exact hk
        rw [he', Function.iterate_succ_apply] at h3
        exact ⟨k - i - 1, h3⟩
      · obtain ⟨k, hk⟩ := T.reach w
        rw [← hk]
        refine reach_iter _ w k (fun i hi hr => ⟨edgeOf_mem hr, fun he => ?_⟩)
        have he' : T.par^[i] w = x := edgeOf_injective (Set.mem_singleton_iff.mp he)
        exact hw ⟨i, he'⟩
    intro h
    by_cases hu : T.IsAnc x u
    · exact ((key u).1 hu).trans ((key v).1 (h.mp hu)).symm
    · exact ((key u).2 hu).trans ((key v).2 (fun hv => hu (h.mpr hv))).symm

theorem isTree_edges (T : RTree (Fin n)) :
    (SimpleGraph.fromEdgeSet (edges T : Set (Sym2 (Fin n)))).IsTree := by
  refine ⟨?_, ?_⟩
  · rw [connected_iff]
    refine ⟨fun u v => ?_, ⟨T.root⟩⟩
    have hr : ∀ w, (fromEdgeSet (edges T : Set (Sym2 (Fin n)))).Reachable w T.root := by
      intro w
      obtain ⟨k, hk⟩ := T.reach w
      rw [← hk]
      exact reach_iter _ w k (fun i _ hr => edgeOf_mem hr)
    exact (hr u).trans (hr v).symm
  · rw [isAcyclic_iff_forall_adj_isBridge]
    intro a b hab
    rw [fromEdgeSet_adj] at hab
    obtain ⟨hE, -⟩ := hab
    obtain ⟨y, hy, hye⟩ := mem_edges.mp (show s(a, b) ∈ edges T from hE)
    rw [isBridge_iff, deleteEdges, ← fromEdgeSet_sdiff, ← hye, reach_sep hy]
    have h1 : T.IsAnc y y := isAnc_refl y
    have h2 := not_isAnc_par (T := T) hy
    rcases Sym2.eq_iff.mp hye with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · tauto
    · tauto

lemma mem_pathEdges_iff {u v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ pathEdges (edges T) u v ↔ e ∈ (symmDiff (T.anc u) (T.anc v)).image (edgeOf T) := by
  rw [MTSP813.mem_pathEdges, Finset.mem_image]
  constructor
  · rintro ⟨hE, hr⟩
    obtain ⟨x, hx, rfl⟩ := mem_edges.mp hE
    rw [reach_sep hx] at hr
    refine ⟨x, ?_, rfl⟩
    rw [Finset.mem_symmDiff, mem_anc, mem_anc]
    tauto
  · rintro ⟨x, hxs, rfl⟩
    have hx : x ≠ T.root := by
      rw [Finset.mem_symmDiff, mem_anc, mem_anc] at hxs
      rcases hxs with h | h
      · exact h.1.1
      · exact h.1.1
    refine ⟨edgeOf_mem hx, ?_⟩
    rw [reach_sep hx]
    rw [Finset.mem_symmDiff, mem_anc, mem_anc] at hxs
    tauto

theorem pathEdges_eq (u v : Fin n) :
    pathEdges (edges T) u v = (symmDiff (T.anc u) (T.anc v)).image (edgeOf T) := by
  ext e; exact mem_pathEdges_iff

theorem treeDist_eq (g : Sym2 (Fin n) → ℝ) (u v : Fin n) :
    treeDist (edges T) g u v = ∑ x ∈ symmDiff (T.anc u) (T.anc v), g (edgeOf T x) := by
  unfold treeDist
  rw [pathEdges_eq, Finset.sum_image (fun a _ b _ h => edgeOf_injective h)]

lemma liftE_edgeOf (f : Fin n → ℝ) {x : Fin n} (hx : x ≠ T.root) : liftE T f (edgeOf T x) = f x := by
  unfold liftE
  rw [show Finset.univ.filter (fun y => y ≠ T.root ∧ edgeOf T y = edgeOf T x) = {x} by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact edgeOf_injective h
    · rintro rfl; exact ⟨hx, rfl⟩]
  simp

lemma mem_symmDiff_ne_root {u v x : Fin n} (hx : x ∈ symmDiff (T.anc u) (T.anc v)) : x ≠ T.root := by
  rw [Finset.mem_symmDiff, mem_anc, mem_anc] at hx
  rcases hx with h | h
  · exact h.1.1
  · exact h.1.1

theorem treeDist_liftE (f : Fin n → ℝ) (u v : Fin n) :
    treeDist (edges T) (liftE T f) u v = distR T f u v := by
  rw [treeDist_eq]
  exact Finset.sum_congr rfl fun x hx => liftE_edgeOf f (mem_symmDiff_ne_root hx)

lemma sum_edges {M : Type*} [AddCommMonoid M] (g : Sym2 (Fin n) → M) :
    ∑ e ∈ edges T, g e = ∑ x ∈ Finset.univ.erase T.root, g (edgeOf T x) :=
  Finset.sum_image (fun _ _ _ _ h => edgeOf_injective h)

lemma symmDiff_anc_of_isAnc {r u : Fin n} (h : T.IsAnc r u) :
    symmDiff (T.anc u) (T.anc r) = T.anc u \ T.anc r :=
  symmDiff_of_ge (anc_mono h)

lemma symmDiff_anc_eq_up {r u : Fin n} (h : T.IsAnc r u) :
    symmDiff (T.anc u) (T.anc r) = T.up r u := by
  rw [symmDiff_anc_of_isAnc h]; ext y; simp [RTree.up]

lemma distR_up {r u : Fin n} (f : Fin n → ℝ) (h : T.IsAnc r u) :
    distR T f u r = ∑ x ∈ T.up r u, f x := by
  unfold distR; rw [symmDiff_anc_eq_up h]

lemma edgeCost_edgeOf (d : Fin n → Fin n → ℝ) (hsymm : ∀ u v, d u v = d v u) (x : Fin n) :
    DoublingMST.edgeCost d (edgeOf T x) = d x (T.par x) :=
  MTSP813.edgeCost_mk d hsymm _ _

end MTSP811E

end ASM7


section ASM8
-- from Solutions.L811.Main

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {ι : Type*} [Fintype ι]

lemma tau_le {T : RTree (Fin n)} {d : Fin n → Fin n → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) {F : ι → Finset (Fin n)}
    {o : ι → Fin n} {N : ι → Fin n → ℕ} {y : ι × Fin n × ℕ → ℝ} (hy : IsFracCover T d σ F o N y) :
    tau T d σ F o N ≤ σ * ∑ s ∈ allSegs N, y s := by
  unfold tau
  refine mul_le_mul_of_nonneg_left (csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩) hσ
  rintro _ ⟨z, hz, rfl⟩
  exact Finset.sum_nonneg fun s _ => (hz.1 s).1

lemma disc_le {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 ≤ a) : σ * (⌊a / σ⌋₊ : ℝ) ≤ a := by
  have h := Nat.floor_le (div_nonneg ha hσ.le)
  calc σ * (⌊a / σ⌋₊ : ℝ) ≤ σ * (a / σ) := mul_le_mul_of_nonneg_left h hσ.le
    _ = a := by field_simp

lemma lt_disc {σ : ℝ} (hσ : 0 < σ) (a : ℝ) : a < σ * (⌊a / σ⌋₊ : ℝ) + σ := by
  have h := Nat.lt_floor_add_one (a / σ)
  calc a = σ * (a / σ) := by field_simp
    _ < σ * ((⌊a / σ⌋₊ : ℝ) + 1) := mul_lt_mul_of_pos_left h hσ
    _ = _ := by ring

lemma dist_cast (T : RTree (Fin n)) (σ : ℝ) (m : Fin n → ℕ) (u v : Fin n) :
    distR T (fun x => σ * m x) u v = σ * (T.dist m u v : ℝ) := by
  unfold distR RTree.dist
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  congr <;> exact Subsingleton.elim _ _

end MTSP811E

end ASM8


section ASM9
-- from Solutions.GL.Tree

open scoped Classical

namespace MTSPGLE
open SimpleGraph

section TreeLem
variable {V : Type*} {G : SimpleGraph V}
lemma reach_or_reach_aux {a b : V} : ∀ (w t : V), G.Walk w t → t = a →
    (G.deleteEdges {s(a, b)}).Reachable w a ∨ (G.deleteEdges {s(a, b)}).Reachable w b := by
  intro w t p
  induction p with
  | nil => intro h; subst h; exact Or.inl (Reachable.refl _)
  | @cons u u' _ h p ih =>
    intro ht
    have ih := ih ht
    by_cases he : s(u, u') = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Reachable.refl _)
      · exact Or.inr (Reachable.refl _)
    · have hadj : (G.deleteEdges {s(a, b)}).Adj u u' := by
        rw [deleteEdges_adj]; exact ⟨h, by simpa using he⟩
      rcases ih with h1 | h1
      · exact Or.inl (hadj.reachable.trans h1)
      · exact Or.inr (hadj.reachable.trans h1)

lemma reach_or_reach (hconn : G.Connected) {a b : V} (w : V) :
    (G.deleteEdges {s(a, b)}).Reachable w a ∨ (G.deleteEdges {s(a, b)}).Reachable w b := by
  obtain ⟨p⟩ := hconn.preconnected w a
  exact reach_or_reach_aux w a p rfl

lemma not_reach_of_adj (hac : G.IsAcyclic) {a b : V} (hadj : G.Adj a b) :
    ¬ (G.deleteEdges {s(a, b)}).Reachable a b :=
  isAcyclic_iff_forall_adj_isBridge.mp hac hadj

lemma mem_path_edges_iff (hT : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (e : Sym2 V) : e ∈ p.edges ↔ ¬ (G.deleteEdges {e}).Reachable u v := by
  classical
  constructor
  · intro he hR
    obtain ⟨q⟩ := hR
    let q' := q.toPath
    have hq'p : (q'.val.mapLe (G.deleteEdges_le {e})).IsPath := q'.property.mapLe _
    have heq : q'.val.mapLe (G.deleteEdges_le {e}) = p := by
      have := (hT.existsUnique_path u v).unique hq'p hp
      exact this
    rw [← heq, Walk.edges_mapLe_eq_edges] at he
    have := q'.val.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at this
    exact this.2 rfl
  · intro hR
    by_contra he
    exact hR ⟨p.toDeleteEdge e he⟩

lemma reach_iff_reach (hT : G.IsTree) {a b : V} (hadj : G.Adj a b) (x p q : V) :
    ((G.deleteEdges {s(a, b)}).Reachable x p ↔ (G.deleteEdges {s(a, b)}).Reachable x q) ↔
      (G.deleteEdges {s(a, b)}).Reachable p q := by
  set R := (G.deleteEdges {s(a, b)}).Reachable with hRdef
  have hab : ¬ R a b := not_reach_of_adj hT.isAcyclic hadj
  have hx := reach_or_reach hT.connected (a := a) (b := b) x
  have hp := reach_or_reach hT.connected (a := a) (b := b) p
  have hq := reach_or_reach hT.connected (a := a) (b := b) q
  constructor
  · intro h
    by_cases hxp : R x p
    · exact hxp.symm.trans (h.mp hxp)
    · have hxq : ¬ R x q := fun hh => hxp (h.mpr hh)
      rcases hx with hx | hx
      · have hpb : R p b := by
          rcases hp with hp | hp
          · exact absurd (hx.trans hp.symm) hxp
          · exact hp
        have hqb : R q b := by
          rcases hq with hq | hq
          · exact absurd (hx.trans hq.symm) hxq
          · exact hq
        exact hpb.trans hqb.symm
      · have hpa : R p a := by
          rcases hp with hp | hp
          · exact hp
          · exact absurd (hx.trans hp.symm) hxp
        have hqa : R q a := by
          rcases hq with hq | hq
          · exact hq
          · exact absurd (hx.trans hq.symm) hxq
        exact hpa.trans hqa.symm
  · intro h
    exact ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩

lemma exists_leaf_behind [Fintype V] [DecidableEq V] (hT : G.IsTree) {a b : V} (hadj : G.Adj a b) :
    ∃ c, (G.deleteEdges {s(a, b)}).Reachable b c ∧ ∀ y₁ y₂, G.Adj c y₁ → G.Adj c y₂ → y₁ = y₂ := by
  classical
  let s : Set ℕ := {k | ∃ (c : V) (q : G.Walk b c), q.IsPath ∧ a ∉ q.support ∧ q.length = k}
  have hfin : s.Finite := Set.Finite.subset (Set.finite_le_nat (Fintype.card V))
    (fun k ⟨_, q, hq, _, hk⟩ => hk ▸ le_of_lt hq.length_lt)
  have hb0 : (0 : ℕ) ∈ s := ⟨b, Walk.nil, Walk.IsPath.nil, by
    simp only [Walk.support_nil, List.mem_singleton]; exact hadj.ne, rfl⟩
  obtain ⟨k, ⟨c, q, hq, haq, hk⟩, hmax⟩ := hfin.exists_maximal ⟨0, hb0⟩
  have hext : ∀ y, G.Adj c y → y ∉ q.support → y ≠ a → False := by
    intro y hcy hy hya
    have hq2 : (q.concat hcy).IsPath := hq.concat hy hcy
    have hmem : (q.concat hcy).length ∈ s := ⟨y, q.concat hcy, hq2, by
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton,
        not_or]
      exact ⟨haq, fun h => hya h.symm⟩, rfl⟩
    have := hmax hmem (by rw [Walk.length_concat, hk]; omega)
    rw [Walk.length_concat, hk] at this
    omega
  have hRq : (G.deleteEdges {s(a, b)}).Reachable b c := by
    refine ⟨q.toDeleteEdge (s(a, b)) ?_⟩
    intro hmem
    exact haq (q.fst_mem_support_of_mem_edges hmem)
  refine ⟨c, hRq, ?_⟩

  have hnb : ∀ y, G.Adj c y → y = (if c = b then a else q.penultimate) := by
    intro y hcy
    by_cases hcb : c = b
    · subst hcb
      rw [if_pos rfl]
      have hqnil : q = Walk.nil := (Walk.isPath_iff_nil.mp hq).eq_nil
      by_contra hya
      apply hext y hcy _ hya
      rw [hqnil, Walk.support_nil, List.mem_singleton]
      exact hcy.ne.symm
    · rw [if_neg hcb]
      by_cases hy : y ∈ q.support
      · exact hT.isAcyclic.eq_penultimate_of_adj_end hq hcy hy
      · by_cases hya : y = a
        · exfalso
          subst hya

          have hP : (Walk.cons hadj q).IsPath := hq.cons haq
          have h1 : (⟨Walk.cons hadj q, hP⟩ : G.Path y c) = Path.singleton hcy.symm :=
            (hT.isAcyclic.subsingleton_path y c).elim _ _
          have hlen := congrArg (fun P : G.Path y c => P.val.length) h1
          simp only [Walk.length_cons, Path.singleton_coe, Walk.length_cons, Walk.length_nil] at hlen
          have : q.length = 0 := by omega
          exact hcb (Walk.eq_of_length_eq_zero this).symm
        · exact absurd (hext y hcy hy hya) id
  intro y₁ y₂ h1 h2
  rw [hnb y₁ h1, hnb y₂ h2]

lemma exists_first_edge : ∀ {a b : V} (W : G.Walk a b), a ≠ b → ∃ z, G.Adj a z ∧ s(a, z) ∈ W.edges
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons h _, _ => ⟨_, h, by simp⟩

end TreeLem

namespace WT
open TreeCoverLB

variable {X : Type*} (T : WeightedTree X)

lemma path_isPath (a b : X) : (T.path a b).IsPath :=
  (T.isTree.existsUnique_path a b).exists.choose_spec

lemma mem_path_edges (a b : X) (e : Sym2 X) :
    e ∈ (T.path a b).edges ↔ ¬ (T.G.deleteEdges {e}).Reachable a b :=
  mem_path_edges_iff T.isTree _ (path_isPath T a b) e

lemma path_edges_subset {a b : X} (W : T.G.Walk a b) {e : Sym2 X} (he : e ∈ (T.path a b).edges) :
    e ∈ W.edges := by
  by_contra h
  exact (mem_path_edges T a b e).mp he ⟨W.toDeleteEdge e h⟩

lemma dist_eq_sum [Fintype X] (a b : X) :
    T.dist a b = ∑ e ∈ T.G.edgeFinset, if e ∈ (T.path a b).edges then T.w e else 0 := by
  have hp := path_isPath T a b
  have h1 : T.dist a b = ((T.path a b).edges.map T.w).sum := by
    unfold TreeCoverLB.WeightedTree.dist KServer.walkWeight
    rw [Walk.edges, List.map_map]
    rfl
  rw [h1, ← List.sum_toFinset _ hp.isTrail.edges_nodup, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [List.mem_toFinset, Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h => ⟨(T.path a b).edges_subset_edgeSet h, h⟩, fun h => h.2⟩

lemma dist_comm [Fintype X] (a b : X) : T.dist a b = T.dist b a := by
  rw [dist_eq_sum, dist_eq_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [mem_path_edges, reachable_comm]

lemma dist_self [Fintype X] (a : X) : T.dist a a = 0 := by
  rw [dist_eq_sum]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  rw [if_neg]
  rw [mem_path_edges]
  exact fun h => h (Reachable.refl _)

lemma sep_iff (r a b : X) {f : Sym2 X} (hf : f ∈ T.G.edgeSet) :
    ¬ ((¬ (T.G.deleteEdges {f}).Reachable r a) ↔ (¬ (T.G.deleteEdges {f}).Reachable r b)) ↔
      f ∈ (T.path a b).edges := by
  rw [mem_path_edges]
  induction f with
  | _ x y =>
    have := reach_iff_reach T.isTree (show T.G.Adj x y from hf) r a b
    tauto

lemma exists_leaf_side [Fintype X] (r : X) {f : Sym2 X} (hf : f ∈ T.G.edgeSet) :
    ∃ c, (∀ y₁ y₂, T.G.Adj c y₁ → T.G.Adj c y₂ → y₁ = y₂) ∧
      ¬ (T.G.deleteEdges {f}).Reachable r c := by
  induction f with
  | _ a' b' =>
    have hadj : T.G.Adj a' b' := hf
    have key : ∀ a b : X, T.G.Adj a b → s(a, b) = s(a', b') →
        (T.G.deleteEdges {s(a, b)}).Reachable r a → ∃ c, (∀ y₁ y₂, T.G.Adj c y₁ → T.G.Adj c y₂ → y₁ = y₂) ∧
          ¬ (T.G.deleteEdges {s(a', b')}).Reachable r c := by
      intro a b hab heq hra
      obtain ⟨c, hbc, hleaf⟩ := exists_leaf_behind T.isTree hab
      refine ⟨c, hleaf, fun hrc => ?_⟩
      rw [← heq] at hrc
      exact not_reach_of_adj T.isTree.isAcyclic hab (hra.symm.trans (hrc.trans hbc.symm))
    rcases reach_or_reach T.isTree.connected (a := a') (b := b') r with h | h
    · exact key a' b' hadj rfl h
    · exact key b' a' hadj.symm Sym2.eq_swap (by rw [Sym2.eq_swap]; exact h)

end WT

end MTSPGLE

end ASM9


section ASM10
-- from Solutions.CC.CellTree

open scoped Classical

namespace MTSPCC
open SimpleGraph TreeCoverLB

lemma dist_nonneg {X : Type*} [Fintype X] (T : WeightedTree X) (a b : X) : 0 ≤ T.dist a b := by
  rw [MTSPGLE.WT.dist_eq_sum]
  refine Finset.sum_nonneg (fun e he => ?_)
  split_ifs
  · exact T.w_nonneg e (mem_edgeFinset.mp he)
  · exact le_refl 0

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

lemma anc_zero : anc par hpar 0 = [] := by rw [anc]; simp

lemma anc_of_ne {x : Fin (N + 1)} (hx : x ≠ 0) : anc par hpar x = x :: anc par hpar (par x) := by
  rw [anc, dif_neg hx]

lemma mem_anc {z x : Fin (N + 1)} (h : z ∈ anc par hpar x) : z ≠ 0 ∧ z ≤ x := by
  revert h
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  intro h
  by_cases hx : x = 0
  · rw [hx, anc_zero] at h; simp at h
  · rw [anc_of_ne par hpar hx] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hx, le_refl _⟩
    · obtain ⟨h1, h2⟩ := ih _ (hpar x hx) h
      exact ⟨h1, h2.trans (hpar x hx).le⟩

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

lemma del_adj {x z : Fin (N + 1)} (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) :
    ((graph par).deleteEdges {s(z, par z)}).Adj x (par x) := by
  rw [deleteEdges_adj]
  exact ⟨adj_par par hpar hx, by simpa using s_ne par hpar hx hz hxz⟩

lemma reach_of_not_mem {z : Fin (N + 1)} (hz : z ≠ 0) (x : Fin (N + 1)) (h : z ∉ anc par hpar x) :
    ((graph par).deleteEdges {s(z, par z)}).Reachable x 0 := by
  revert h
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  intro h
  by_cases hx : x = 0
  · rw [hx]
  · rw [anc_of_ne par hpar hx, List.mem_cons, not_or] at h
    exact (del_adj par hpar hx hz (Ne.symm h.1)).reachable.trans (ih _ (hpar x hx) h.2)

lemma reach_of_mem {z : Fin (N + 1)} (hz : z ≠ 0) (x : Fin (N + 1)) (h : z ∈ anc par hpar x) :
    ((graph par).deleteEdges {s(z, par z)}).Reachable x z := by
  revert h
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  intro h
  by_cases hx : x = 0
  · rw [hx, anc_zero] at h; simp at h
  · by_cases hxz : x = z
    · rw [hxz]
    · rw [anc_of_ne par hpar hx, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm hxz
      · exact (del_adj par hpar hx hz hxz).reachable.trans (ih _ (hpar x hx) h)

lemma sep {z : Fin (N + 1)} (hz : z ≠ 0) (x : Fin (N + 1)) :
    ¬ ((graph par).deleteEdges {s(z, par z)}).Reachable 0 x ↔ z ∈ anc par hpar x := by
  constructor
  · intro h
    by_contra h'
    exact h (reach_of_not_mem par hpar hz x h').symm
  · intro h hr
    have h1 := reach_of_mem par hpar hz x h
    have h2 : z ∉ anc par hpar (par z) := fun hm =>
      absurd (mem_anc par hpar hm).2 (not_le.mpr (hpar z hz))
    have h3 := reach_of_not_mem par hpar hz (par z) h2
    exact MTSPGLE.not_reach_of_adj (isTree par hpar).isAcyclic (adj_par par hpar hz)
      (h1.symm.trans (hr.symm.trans h3.symm))

variable (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x)

theorem ptree_dist (a b : Fin (N + 1)) : (ptree par hpar c hc).dist a b =
    ∑ z, if z ≠ 0 ∧ ¬ (z ∈ anc par hpar a ↔ z ∈ anc par hpar b) then c z else 0 := by
  rw [MTSPGLE.WT.dist_eq_sum]
  calc _ = ∑ f ∈ (ptree par hpar c hc).G.edgeFinset, ∑ z,
        if f ∈ ((ptree par hpar c hc).path a b).edges then
          (if z ≠ 0 ∧ s(z, par z) = f then c z else 0) else 0 := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        split_ifs
        · rfl
        · simp
    _ = _ := ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hz : z = 0
  · simp [hz]
  · rw [Finset.sum_eq_single (s(z, par z))]
    · have hsep := MTSPGLE.WT.sep_iff (ptree par hpar c hc) 0 a b (f := s(z, par z)) (adj_par par hpar hz)
      have e1 : ¬ ((ptree par hpar c hc).G.deleteEdges {s(z, par z)}).Reachable 0 a ↔
          z ∈ anc par hpar a := sep par hpar hz a
      have e2 : ¬ ((ptree par hpar c hc).G.deleteEdges {s(z, par z)}).Reachable 0 b ↔
          z ∈ anc par hpar b := sep par hpar hz b
      rw [e1, e2] at hsep
      have hzz : z ≠ 0 ∧ s(z, par z) = s(z, par z) := ⟨hz, rfl⟩
      rw [if_pos hzz]
      by_cases hm : s(z, par z) ∈ ((ptree par hpar c hc).path a b).edges
      · rw [if_pos hm, if_pos ⟨hz, hsep.mpr hm⟩]
      · rw [if_neg hm, if_neg (fun h => hm (hsep.mp h.2))]
    · intro f _ hf
      split_ifs with h1 h2
      · exact absurd h2.2.symm hf
      · rfl
      · rfl
    · intro h
      exact absurd (by rw [mem_edgeFinset]; exact adj_par par hpar hz) h

theorem ptree_dist_symmDiff (a b : Fin (N + 1)) : (ptree par hpar c hc).dist a b =
    ∑ z ∈ symmDiff (anc par hpar a).toFinset (anc par hpar b).toFinset, c z := by
  rw [ptree_dist, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, List.mem_toFinset]
  have ha := fun h => (mem_anc par hpar (z := z) (x := a) h).1
  have hb := fun h => (mem_anc par hpar (z := z) (x := b) h).1
  tauto

theorem ptree_weight : ∑ e ∈ (ptree par hpar c hc).G.edgeFinset, (ptree par hpar c hc).w e =
    ∑ x ∈ Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0), c x := by
  rw [Finset.sum_filter]
  change ∑ e ∈ (ptree par hpar c hc).G.edgeFinset, wt par c e = _
  unfold wt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : x = 0
  · simp [hx]
  · have : ∀ e, (x ≠ 0 ∧ s(x, par x) = e) ↔ s(x, par x) = e := fun e => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    simp only [this]
    rw [Finset.sum_ite_eq, if_pos, if_pos hx]
    rw [mem_edgeFinset]; exact adj_par par hpar hx

lemma ptree_leaf {x : Fin (N + 1)} (hx : x ≠ 0)
    (hleaf : ∀ y₁ y₂, (ptree par hpar c hc).G.Adj x y₁ → (ptree par hpar c hc).G.Adj x y₂ → y₁ = y₂) :
    ∀ z, z ≠ 0 → par z ≠ x := by
  intro z hz hzx
  have h1 : (graph par).Adj x (par x) := adj_par par hpar hx
  have h2 : (graph par).Adj x z := (adj_iff par hpar _ _).mpr (Or.inr ⟨hz, hzx⟩)
  have := hleaf _ _ h1 h2
  have a := hpar x hx
  have b := hpar z hz
  rw [this] at a
  rw [hzx] at b
  exact lt_asymm a b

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

include hconn in

lemma path_inside {P : ι} {a b : Fin m} (ha : a ∈ cellNodes P) (hb : b ∈ cellNodes P) :
    ∀ e ∈ (K.path a b).edges, Inside cellNodes P e := by
  intro e he
  obtain ⟨W⟩ := hconn P ⟨a, ha⟩ ⟨b, hb⟩
  have he' := WT.path_edges_subset K (W.map (Embedding.induce _).toHom) he
  rw [Walk.edges_map, List.mem_map] at he'
  obtain ⟨e', -, rfl⟩ := he'
  intro z hz
  induction e' with
  | _ x y =>
    simp only [Sym2.map_mk, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact x.2
    · exact y.2

include hedge in
lemma inside_unique {e : Sym2 (Fin m)} (he : e ∈ K.G.edgeSet) {P R : ι}
    (hP : Inside cellNodes P e) (hR : Inside cellNodes R e) : P = R := by
  induction e with
  | _ a b =>
    obtain ⟨Q, -, hQ⟩ := hedge a b he
    rw [hQ P ⟨hP a (Sym2.mem_mk_left a b), hP b (Sym2.mem_mk_right a b)⟩,
      hQ R ⟨hR a (Sym2.mem_mk_left a b), hR b (Sym2.mem_mk_right a b)⟩]

include hconn in
lemma isProj_unique {P : ι} {x p p' : Fin m} (h : IsProj K cellNodes P x p)
    (h' : IsProj K cellNodes P x p') : p = p' := by
  obtain ⟨hp, W, hW⟩ := h
  obtain ⟨hp', W', hW'⟩ := h'
  by_contra hne
  obtain ⟨z, -, hz⟩ := exists_first_edge (K.path p p') hne
  have hin := path_inside K cellNodes hconn hp hp' _ hz
  have := WT.path_edges_subset K (W.reverse.append W') hz
  rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at this
  rcases this with h1 | h1
  · exact hW _ h1 hin
  · exact hW' _ h1 hin

lemma exists_isProj_aux {P : ι} : ∀ {x r : Fin m} (_ : K.G.Walk x r), r ∈ cellNodes P →
    ∃ p, IsProj K cellNodes P x p := by
  intro x r W
  induction W with
  | nil => intro hr; exact ⟨_, hr, Walk.nil, by simp⟩
  | @cons x y r h W ih =>
    intro hr
    obtain ⟨p, hp, W', hW'⟩ := ih hr
    by_cases hx : x ∈ cellNodes P
    · exact ⟨x, hx, Walk.nil, by simp⟩
    · refine ⟨p, hp, Walk.cons h W', ?_⟩
      intro e he hin
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hx (hin x (Sym2.mem_mk_left _ _))
      · exact hW' e he hin

lemma proj_spec {P : ι} (hP : (cellNodes P).Nonempty) (x : Fin m) :
    IsProj K cellNodes P x (proj K cellNodes P x) := by
  have h : ∃ p, IsProj K cellNodes P x p := by
    obtain ⟨r, hr⟩ := hP
    obtain ⟨W⟩ := K.isTree.connected.preconnected x r
    exact exists_isProj_aux K cellNodes W hr
  unfold proj
  rw [dif_pos h]
  exact h.choose_spec

include hconn in
lemma proj_of_mem {P : ι} {x : Fin m} (hx : x ∈ cellNodes P) : proj K cellNodes P x = x :=
  isProj_unique K cellNodes hconn (proj_spec K cellNodes ⟨x, hx⟩ x) ⟨hx, Walk.nil, by simp⟩

omit hconn in
lemma proj_mem {P : ι} (hP : (cellNodes P).Nonempty) (x : Fin m) :
    proj K cellNodes P x ∈ cellNodes P :=
  (proj_spec K cellNodes hP x).1

include hconn hedge in

lemma proj_eq_of_mem {P₀ P : ι} (hne : P₀ ≠ P) (hP : (cellNodes P).Nonempty) {x y : Fin m}
    (hx : x ∈ cellNodes P₀) (hy : y ∈ cellNodes P₀) :
    proj K cellNodes P x = proj K cellNodes P y := by
  obtain ⟨hp, W, hW⟩ := proj_spec K cellNodes hP y
  refine isProj_unique K cellNodes hconn (proj_spec K cellNodes hP x) ⟨hp, (K.path x y).append W, ?_⟩
  intro e he hin
  rw [Walk.edges_append, List.mem_append] at he
  rcases he with he | he
  · exact hne (inside_unique K cellNodes hedge ((K.path x y).edges_subset_edgeSet he)
      (path_inside K cellNodes hconn hx hy e he) hin)
  · exact hW e he hin

include hconn hedge in

lemma proj_isPort {P R : ι} (hRP : R ≠ P) (hP : (cellNodes P).Nonempty) {x : Fin m}
    (hx : x ∈ cellNodes R) : IsPort cellNodes P (proj K cellNodes P x) := by
  by_cases hxP : x ∈ cellNodes P
  · rw [proj_of_mem K cellNodes hconn hxP]
    exact ⟨hxP, R, hRP, hx⟩
  · obtain ⟨hp, W, hW⟩ := proj_spec K cellNodes hP x
    have hne : proj K cellNodes P x ≠ x := fun h => hxP (h ▸ hp)
    obtain ⟨z, hz, hzW⟩ := exists_first_edge W.reverse hne
    rw [Walk.edges_reverse, List.mem_reverse] at hzW
    have hzP : z ∉ cellNodes P := by
      intro hzP
      apply hW _ hzW
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hp
      · exact hzP
    obtain ⟨Q, hQ, -⟩ := hedge _ _ hz
    exact ⟨hp, Q, fun h => hzP (h ▸ hQ.2), hQ.1⟩

include hconn in

lemma path_proj {P : ι} (hP : (cellNodes P).Nonempty) (x y : Fin m) {e : Sym2 (Fin m)}
    (he : e ∈ (K.path (proj K cellNodes P x) (proj K cellNodes P y)).edges) :
    Inside cellNodes P e ∧ e ∈ (K.path x y).edges := by
  obtain ⟨hpx, Wx, hWx⟩ := proj_spec K cellNodes hP x
  obtain ⟨hpy, Wy, hWy⟩ := proj_spec K cellNodes hP y
  have hin := path_inside K cellNodes hconn hpx hpy e he
  refine ⟨hin, ?_⟩
  rw [WT.mem_path_edges] at he ⊢
  intro hxy
  apply he
  have h1 : (K.G.deleteEdges {e}).Reachable x (proj K cellNodes P x) :=
    ⟨Wx.toDeleteEdge e (fun h => hWx e h hin)⟩
  have h2 : (K.G.deleteEdges {e}).Reachable y (proj K cellNodes P y) :=
    ⟨Wy.toDeleteEdge e (fun h => hWy e h hin)⟩
  exact h1.symm.trans (hxy.trans h2)

include hconn hedge in

lemma sum_dist_proj_le [Fintype ι] (hne : ∀ P, (cellNodes P).Nonempty) (x y : Fin m) :
    ∑ P, K.dist (proj K cellNodes P x) (proj K cellNodes P y) ≤ K.dist x y := by
  simp only [WT.dist_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun e he => ?_)
  rw [mem_edgeFinset] at he
  by_cases h : ∃ P₀, e ∈ (K.path (proj K cellNodes P₀ x) (proj K cellNodes P₀ y)).edges
  · obtain ⟨P₀, hP₀⟩ := h
    obtain ⟨hin₀, hxy⟩ := path_proj K cellNodes hconn (hne P₀) x y hP₀
    rw [Finset.sum_eq_single P₀, if_pos hP₀, if_pos hxy]
    · intro P _ hP
      rw [if_neg]
      intro hP'
      exact hP (inside_unique K cellNodes hedge he
        (path_proj K cellNodes hconn (hne P) x y hP').1 hin₀)
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at h
    simp only [h, if_false, Finset.sum_const_zero]
    split_ifs
    · exact K.w_nonneg e he
    · exact le_refl 0

include hconn hedge in

lemma exists_leaf_proj {P : ι} {p : Fin m} (hport : IsPort cellNodes P p)
    (hcellEdge : ∀ R, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes R ∧ b ∈ cellNodes R) :
    ∃ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) ∧ c ∉ cellNodes P ∧
      proj K cellNodes P c = p := by
  obtain ⟨hp, R, hRP, hpR⟩ := hport
  obtain ⟨a, b, hab, ha, hb⟩ := hcellEdge R

  have hz : ∃ z, K.G.Adj p z ∧ z ∈ cellNodes R := by
    by_cases hpa : p = a
    · exact ⟨b, hpa ▸ hab, hb⟩
    · obtain ⟨z, hz, hzp⟩ := exists_first_edge (K.path p a) hpa
      exact ⟨z, hz, path_inside K cellNodes hconn hpR ha _ hzp z (Sym2.mem_mk_right _ _)⟩
  obtain ⟨z, hpz, hzR⟩ := hz
  have hzP : z ∉ cellNodes P := by
    intro hzP
    exact hRP (inside_unique K cellNodes hedge (e := s(p, z)) (K.G.mem_edgeSet.mpr hpz)
      (fun w hw => by rcases Sym2.mem_iff.mp hw with h | h <;> rw [h] <;> assumption)
      (fun w hw => by rcases Sym2.mem_iff.mp hw with h | h <;> rw [h] <;> assumption))
  have noP : ∀ y, (K.G.deleteEdges {s(p, z)}).Reachable z y → y ∉ cellNodes P := by
    intro y hy hyP
    have h1 : s(p, z) ∉ (K.path y p).edges := fun h =>
      hzP (path_inside K cellNodes hconn hyP hp _ h z (Sym2.mem_mk_right _ _))
    have h2 : (K.G.deleteEdges {s(p, z)}).Reachable y p := by
      by_contra hh
      exact h1 ((WT.mem_path_edges K y p _).mpr hh)
    exact not_reach_of_adj K.isTree.isAcyclic hpz (hy.trans h2).symm
  obtain ⟨c, hzc, hleaf⟩ := exists_leaf_behind K.isTree hpz
  refine ⟨c, hleaf, noP c hzc, ?_⟩
  obtain ⟨Wd⟩ := hzc.symm
  have hfree : ∀ e ∈ ((Wd.mapLe (K.G.deleteEdges_le _)).concat hpz.symm).edges,
      ¬ Inside cellNodes P e := by
    intro e he hin
    rw [Walk.edges_concat, Walk.edges_mapLe_eq_edges, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at he
    rcases he with he | rfl
    · induction e with
      | _ e₁ e₂ =>
        have hs := Wd.fst_mem_support_of_mem_edges he
        exact noP e₁ (hzc.trans ⟨Wd.takeUntil e₁ hs⟩) (hin e₁ (Sym2.mem_mk_left _ _))
    · exact hzP (hin z (Sym2.mem_mk_left _ _))
  exact isProj_unique K cellNodes hconn (proj_spec K cellNodes ⟨p, hp⟩ c) ⟨hp, _, hfree⟩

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

lemma sum_dualY [Fintype ι] (v₀ : Fin n) :
    ∑ A, dualY K q cellNodes cell t ev ep v₀ A = ∑ P, ∑ f ∈ (t P).G.edgeFinset, (t P).w f := by
  unfold dualY
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

lemma sep_dualY [Fintype ι] (v₀ u v : Fin n) :
    ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => ¬ ((u ∈ A) ↔ (v ∈ A))),
        dualY K q cellNodes cell t ev ep v₀ A =
      ∑ P, (t P).dist (anchor K q cellNodes cell ev ep P u) (anchor K q cellNodes cell ev ep P v) := by
  unfold dualY
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_comm, WT.dist_eq_sum]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  rw [Finset.sum_ite_eq]
  rw [mem_edgeFinset] at hf
  have hsep := WT.sep_iff (t P) (anchor K q cellNodes cell ev ep P v₀)
    (anchor K q cellNodes cell ev ep P u) (anchor K q cellNodes cell ev ep P v) hf
  have : sideCut K q cellNodes cell t ev ep v₀ P f ∈
      Finset.univ.filter (fun A : Finset (Fin n) => ¬ ((u ∈ A) ↔ (v ∈ A))) ↔
      f ∈ ((t P).path (anchor K q cellNodes cell ev ep P u) (anchor K q cellNodes cell ev ep P v)).edges := by
    rw [← hsep]
    simp [sideCut]
  by_cases h : f ∈ ((t P).path (anchor K q cellNodes cell ev ep P u)
      (anchor K q cellNodes cell ev ep P v)).edges
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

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

lemma cell_nonempty (hcellEdge : ∀ P, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes P ∧ b ∈ cellNodes P)
    (P : ι) : (cellNodes P).Nonempty := by
  obtain ⟨a, -, -, ha, -⟩ := hcellEdge P
  exact ⟨a, ha⟩

include hconn hedge hcellEdge hcell hleafK hleafT in

lemma leaf_anchor (P : ι) (c : Fin (mm P))
    (hc : ∀ y₁ y₂, (t P).G.Adj c y₁ → (t P).G.Adj c y₂ → y₁ = y₂) :
    ∃ v, anchor K q cellNodes cell ev ep P v = c := by
  rcases hleafT P c hc with ⟨v, hv, hvc⟩ | ⟨p, hp, hpc⟩
  · exact ⟨v, by rw [anchor, if_pos hv, hvc]⟩
  · obtain ⟨c', hleaf, hc'P, hproj⟩ := exists_leaf_proj K cellNodes hconn hedge hp hcellEdge
    obtain ⟨s, hs⟩ := hleafK c' hleaf
    have hsP : cell s ≠ P := by
      intro h
      have := hcell s
      rw [h, hs] at this
      exact hc'P this
    exact ⟨s, by rw [anchor, if_neg hsP, hs, hproj, hpc]⟩

include hconn hedge hcellEdge hcell hq h9a h9b h9c in

lemma sum_anchor_le [Fintype ι] (u v : Fin n) :
    ∑ P, (t P).dist (anchor K q cellNodes cell ev ep P u) (anchor K q cellNodes cell ev ep P v) ≤
      d u v := by
  have hne := cell_nonempty K cellNodes hcellEdge
  by_cases huv : cell u = cell v
  · rw [Finset.sum_eq_single (cell u)]
    · rw [anchor, anchor, if_pos rfl, if_pos huv.symm]
      exact h9a _ u v rfl huv.symm
    · intro P _ hP
      rw [anchor, anchor, if_neg (Ne.symm hP), if_neg (huv ▸ Ne.symm hP),
        proj_eq_of_mem K cellNodes hconn hedge (Ne.symm hP) (hne P) (hcell u) (huv ▸ hcell v),
        WT.dist_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine le_trans ?_ (le_trans (sum_dist_proj_le K cellNodes hconn hedge hne (q u) (q v)) (hq u v))
    refine Finset.sum_le_sum (fun P _ => ?_)
    unfold anchor
    by_cases hu : cell u = P
    · have hv : cell v ≠ P := fun hv => huv (hu.trans hv.symm)
      rw [if_pos hu, if_neg hv, proj_of_mem K cellNodes hconn (x := q u) (by rw [← hu]; exact hcell u)]
      exact h9b P u _ hu (proj_isPort K cellNodes hconn hedge hv (hne P) (hcell v))
    · by_cases hv : cell v = P
      · rw [if_neg hu, if_pos hv, proj_of_mem K cellNodes hconn (x := q v) (by rw [← hv]; exact hcell v),
          WT.dist_comm,
          WT.dist_comm K]
        exact h9b P v _ hv (proj_isPort K cellNodes hconn hedge hu (hne P) (hcell u))
      · rw [if_neg hu, if_neg hv]
        exact h9c P _ _ (proj_isPort K cellNodes hconn hedge hu (hne P) (hcell u))
          (proj_isPort K cellNodes hconn hedge hv (hne P) (hcell v))

include hconn hedge hcellEdge hcell hleafK hleafT hq h9a h9b h9c in
lemma dualY_feasible [Fintype ι] (v₀ : Fin n) :
    IsDualFeasible d Finset.univ (dualY K q cellNodes cell t ev ep v₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    unfold dualY
    refine Finset.sum_nonneg (fun P _ => Finset.sum_nonneg (fun f hf => ?_))
    split_ifs
    · exact (t P).w_nonneg f (mem_edgeFinset.mp hf)
    · exact le_refl 0
  · intro A hA
    unfold dualY
    refine Finset.sum_eq_zero (fun P _ => Finset.sum_eq_zero (fun f hf => ?_))
    rw [if_neg]
    rintro rfl
    apply hA
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · obtain ⟨c, hc, hrc⟩ := WT.exists_leaf_side (t P) (anchor K q cellNodes cell ev ep P v₀)
        (mem_edgeFinset.mp hf)
      obtain ⟨v, hv⟩ := leaf_anchor K q cellNodes cell t ev ep hconn hedge hcellEdge hcell hleafK
        hleafT P c hc
      exact ⟨v, by simp [sideCut, hv, hrc]⟩
    · intro h
      have : v₀ ∈ sideCut K q cellNodes cell t ev ep v₀ P f := h ▸ Finset.mem_univ v₀
      simp [sideCut] at this
  · intro u _ v _ _
    rw [sep_dualY]
    exact sum_anchor_le d K q cellNodes cell t ev ep hconn hedge hcellEdge hcell hq h9a h9b h9c u v

end Hyp

theorem glue_le_cutLP (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (K : WeightedTree (Fin m)) (q : Fin n → Fin m) (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)
    {ι : Type*} [Fintype ι] (cellNodes : ι → Finset (Fin m))
    (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
    (hcellEdge : ∀ P, ∃ a b, K.G.Adj a b ∧ a ∈ cellNodes P ∧ b ∈ cellNodes P)
    (cell : Fin n → ι) (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
    (mm : ι → ℕ) (t : ∀ P, WeightedTree (Fin (mm P)))
    (ev : ∀ P, Fin n → Fin (mm P)) (ep : ∀ P, Fin m → Fin (mm P))
    (h9a : ∀ P u v, cell u = P → cell v = P → (t P).dist (ev P u) (ev P v) ≤ d u v)
    (h9b : ∀ P v p, cell v = P → IsPort cellNodes P p →
      (t P).dist (ev P v) (ep P p) ≤ K.dist (q v) p)
    (h9c : ∀ P p p', IsPort cellNodes P p → IsPort cellNodes P p' →
      (t P).dist (ep P p) (ep P p') ≤ K.dist p p')
    (hleafT : ∀ P c, (∀ y₁ y₂, (t P).G.Adj c y₁ → (t P).G.Adj c y₂ → y₁ = y₂) →
      (∃ v, cell v = P ∧ ev P v = c) ∨ (∃ p, IsPort cellNodes P p ∧ ep P p = c)) :
    ∑ P, ∑ e ∈ (t P).G.edgeFinset, (t P).w e ≤ cutLP d Finset.univ := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨v₀⟩ := hn
    rw [← sum_dualY K q cellNodes cell t ev ep v₀]
    exact cutLP_weak_duality d hd _ _
      (dualY_feasible d K q cellNodes cell t ev ep hconn hedge hcellEdge hcell hleafK hleafT hq
        h9a h9b h9c v₀)
  ·
    have h0 : ∀ P, ∑ e ∈ (t P).G.edgeFinset, (t P).w e = 0 := by
      intro P
      refine Finset.sum_eq_zero (fun f hf => ?_)
      exfalso
      have : Nonempty (Fin (mm P)) := ⟨(Quot.out f).1⟩
      obtain ⟨c, hc, -⟩ := WT.exists_leaf_side (t P) (Classical.arbitrary _ : Fin (mm P))
        (mem_edgeFinset.mp hf)
      obtain ⟨v, -⟩ := leaf_anchor K q cellNodes cell t ev ep hconn hedge hcellEdge hcell hleafK
        hleafT P c hc
      exact hn ⟨v⟩
    simp only [h0, Finset.sum_const_zero]
    have := cutLP_weak_duality d hd Finset.univ (fun _ => 0)
      ⟨fun _ => le_refl 0, fun _ _ => rfl, fun u _ => absurd ⟨u⟩ hn⟩
    simpa using this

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

lemma pullTree_dist (a b : Y) : (pullTree K f hc).dist a b = K.dist (f a) (f b) := by
  let φ : K.G.comap f →g K.G := SimpleGraph.Hom.comap f K.G
  let W : (K.G.comap f).Walk a b := (pullTree K f hc).path a b
  have hW : (W.map φ).IsPath := Walk.IsPath.map (f := φ) f.injective (WT.path_isPath _ a b)
  have heq : W.map φ = K.path (f a) (f b) :=
    (K.isTree.existsUnique_path _ _).unique hW (WT.path_isPath K _ _)
  have hmap : ∀ {u v : Y} (W : (K.G.comap f).Walk u v),
      KServer.walkWeight (fun x y => K.w s(x, y)) (W.map φ) =
        KServer.walkWeight (fun x y => K.w (Sym2.map f s(x, y))) W := by
    intro u v W
    unfold KServer.walkWeight
    rw [Walk.darts_map, List.map_map]
    rfl
  unfold WeightedTree.dist
  rw [← heq]
  exact (hmap W).symm

lemma pullTree_weight [Fintype X] [Fintype Y] :
    ∑ e ∈ (pullTree K f hc).G.edgeFinset, (pullTree K f hc).w e =
      ∑ g ∈ K.G.edgeFinset.filter (fun g => ∀ z ∈ g, z ∈ Set.range f), K.w g := by
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  have himg : (pullTree K f hc).G.edgeFinset.image (Sym2.map f) =
      K.G.edgeFinset.filter (fun g => ∀ z ∈ g, z ∈ Set.range f) := by
    ext g
    induction g with
    | _ x y =>
      simp only [Finset.mem_image, mem_edgeFinset, Finset.mem_filter]
      constructor
      · rintro ⟨e, he, hge⟩
        induction e with
        | _ a b =>
          rw [← hge, Sym2.map_mk]
          refine ⟨by simpa [pullTree] using he, fun z hz => ?_⟩
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact ⟨a, rfl⟩
          · exact ⟨b, rfl⟩
      · rintro ⟨hxy, hr⟩
        obtain ⟨a, rfl⟩ := hr x (Sym2.mem_mk_left x y)
        obtain ⟨b, rfl⟩ := hr y (Sym2.mem_mk_right _ y)
        exact ⟨s(a, b), by simpa [pullTree] using hxy, rfl⟩
  rw [← himg, Finset.sum_image (fun e _ e' _ h => hinj h)]
  rfl

end Pull

section Cell
variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)

theorem coreCell_feasible (P : ι)
    (hconn : (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! R, a ∈ cellNodes R ∧ b ∈ cellNodes R)
    (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
    (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v) (hne : (cellNodes P).Nonempty) :
    ∃ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      Feasible d K q cellNodes cell P t ev ep ∧
      (∀ u v, cell u = P → cell v = P → t.dist (ev u) (ev v) = K.dist (q u) (q v)) ∧
      (∀ v p, cell v = P → p ∈ cellNodes P → t.dist (ev v) (ep p) = K.dist (q v) p) ∧
      (∀ p p', p ∈ cellNodes P → p' ∈ cellNodes P → t.dist (ep p) (ep p') = K.dist p p') ∧
      ∑ e ∈ t.G.edgeFinset, t.w e = cellWeight K cellNodes P := by
  set s : Set (Fin m) := (cellNodes P : Set (Fin m)) with hs
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nonempty s := ⟨⟨x₀, hx₀⟩⟩
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let f : Fin (Fintype.card s) ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hf : ∀ i, f i = (e i : Fin m) := fun _ => rfl
  have hc : (K.G.comap f).Connected :=
    (Iso.comap e (K.G.induce s)).connected_iff.mpr ⟨hconn⟩
  let t := pullTree K f hc
  let r : Fin m → Fin (Fintype.card s) := fun x =>
    if h : x ∈ cellNodes P then e.symm ⟨x, h⟩ else e.symm ⟨x₀, hx₀⟩
  have hfr : ∀ x ∈ cellNodes P, f (r x) = x := by
    intro x hx
    simp only [r, dif_pos hx, hf, Equiv.apply_symm_apply]
  have hfS : ∀ i, f i ∈ cellNodes P := fun i => (e i).2
  have hrf : ∀ i, r (f i) = i := by
    intro i
    dsimp only [r]
    rw [dif_pos (hfS i)]
    exact e.symm_apply_apply i
  have hdist : ∀ x y, x ∈ cellNodes P → y ∈ cellNodes P → t.dist (r x) (r y) = K.dist x y := by
    intro x y hx hy
    rw [pullTree_dist, hfr x hx, hfr y hy]
  have hqP : ∀ v, cell v = P → q v ∈ cellNodes P := fun v hv => hv ▸ hcell v
  refine ⟨Fintype.card s, t, fun v => r (q v), r, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    rw [hdist _ _ (hqP u hu) (hqP v hv)]
    exact hq u v
  · intro v p hv hp
    rw [hdist _ _ (hqP v hv) hp.1]
  · intro p p' hp hp'
    rw [hdist _ _ hp.1 hp'.1]
  · intro c hleaf
    by_cases hport : IsPort cellNodes P (f c)
    · exact Or.inr ⟨f c, hport, hrf c⟩
    · left
      have hnb : ∀ y, K.G.Adj (f c) y → y ∈ cellNodes P := by
        intro y hy
        obtain ⟨R, ⟨hcR, hyR⟩, -⟩ := hedge _ _ hy
        by_cases hRP : R = P
        · exact hRP ▸ hyR
        · exact absurd ⟨hfS c, R, hRP, hcR⟩ hport
      have hKleaf : ∀ y₁ y₂, K.G.Adj (f c) y₁ → K.G.Adj (f c) y₂ → y₁ = y₂ := by
        intro y₁ y₂ h₁ h₂
        have a₁ : t.G.Adj c (r y₁) := by
          show K.G.Adj (f c) (f (r y₁))
          rwa [hfr _ (hnb _ h₁)]
        have a₂ : t.G.Adj c (r y₂) := by
          show K.G.Adj (f c) (f (r y₂))
          rwa [hfr _ (hnb _ h₂)]
        have := hleaf _ _ a₁ a₂
        rw [← hfr _ (hnb _ h₁), ← hfr _ (hnb _ h₂), this]
      obtain ⟨s', hs'⟩ := hleafK _ hKleaf
      refine ⟨s', ?_, by simp only [hs', hrf]⟩
      by_contra hne'
      exact hport ⟨hfS c, cell s', hne', hs' ▸ hcell s'⟩
  · intro u v hu hv
    exact hdist _ _ (hqP u hu) (hqP v hv)
  · intro v p hv hp
    exact hdist _ _ (hqP v hv) hp
  · intro p p' hp hp'
    exact hdist _ _ hp hp'
  · rw [pullTree_weight, cellWeight]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [Finset.mem_filter, Inside]
    refine and_congr_right (fun _ => forall₂_congr (fun z _ => ?_))
    constructor
    · rintro ⟨i, rfl⟩; exact hfS i
    · intro hz; exact ⟨r z, hfr z hz⟩

def IsInterval (P : ι) (p₁ p₂ : Fin m) : Prop :=
  cellNodes P = (K.path p₁ p₂).support.toFinset

theorem cellWeight_interval {P : ι} {p₁ p₂ : Fin m} (hI : IsInterval K cellNodes P p₁ p₂) :
    cellWeight K cellNodes P = K.dist p₁ p₂ := by
  rw [WT.dist_eq_sum, cellWeight, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  rw [mem_edgeFinset] at hg
  suffices key : Inside cellNodes P g ↔ g ∈ (K.path p₁ p₂).edges by
    by_cases h : g ∈ (K.path p₁ p₂).edges
    · rw [if_pos h, if_pos (key.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (key.mp h'))]
  have hI' : cellNodes P = (K.path p₁ p₂).support.toFinset := hI
  simp only [Inside, hI', List.mem_toFinset]
  induction g with
  | _ x y =>
    constructor
    · intro hin
      by_contra hne
      have hx := hin x (Sym2.mem_mk_left x y)
      have hy := hin y (Sym2.mem_mk_right x y)
      have reach : ∀ z ∈ (K.path p₁ p₂).support, (K.G.deleteEdges {s(x, y)}).Reachable p₁ z := by
        intro z hz
        exact ⟨((K.path p₁ p₂).takeUntil z hz).toDeleteEdge s(x, y)
          (fun h => hne ((K.path p₁ p₂).edges_takeUntil_subset_edges hz h))⟩
      exact not_reach_of_adj K.isTree.isAcyclic hg ((reach x hx).symm.trans (reach y hy))
    · intro h z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact (K.path p₁ p₂).fst_mem_support_of_mem_edges h
      · exact (K.path p₁ p₂).snd_mem_support_of_mem_edges h

theorem interval_KP_ge (P : ι) (p₁ p₂ : Fin m) (hI : IsInterval K cellNodes P p₁ p₂)
    (hconn : (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! R, a ∈ cellNodes R ∧ b ∈ cellNodes R)
    (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
    (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v) :
    (∃ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      Feasible d K q cellNodes cell P t ev ep ∧ ∑ e ∈ t.G.edgeFinset, t.w e = K.dist p₁ p₂) ∧
    ∀ KP : ℝ, (∀ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      Feasible d K q cellNodes cell P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP) →
      K.dist p₁ p₂ ≤ KP := by
  have hne : (cellNodes P).Nonempty := ⟨p₁, by rw [show cellNodes P = _ from hI, List.mem_toFinset]; exact Walk.start_mem_support _⟩
  obtain ⟨k, t, ev, ep, hF, -, -, -, hw⟩ :=
    coreCell_feasible d K q cellNodes cell P hconn hedge hcell hleafK hq hne
  rw [cellWeight_interval K cellNodes hI] at hw
  exact ⟨⟨k, t, ev, ep, hF, hw⟩, fun KP hKP => hw ▸ hKP k t ev ep hF⟩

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

lemma ne_zero_iff (z : Fin (N + 1)) : z ≠ 0 ↔ z.val ≠ 0 := by
  rw [Ne, Fin.ext_iff, Fin.val_zero]

lemma mem_sp {i : ℕ} {z : Fin (N + 1)} : z ∈ sp N i ↔ 0 < z.val ∧ z.val ≤ i := by
  simp only [sp, Finset.mem_filter, Finset.mem_univ, true_and, ne_zero_iff]
  omega

lemma sp_zero : sp N 0 = ∅ := by
  ext z; simp only [mem_sp, Finset.notMem_empty, iff_false]; omega

lemma sp_mono {i j : ℕ} (h : i ≤ j) : sp N i ⊆ sp N j := by
  intro z hz; rw [mem_sp] at hz ⊢; omega

lemma sum_sp_sdiff (g : Fin (N + 1) → ℝ) {i j : ℕ} (h : i ≤ j) :
    ∑ z ∈ sp N j \ sp N i, g z = ps g j - ps g i :=
  Finset.sum_sdiff_eq_sub (sp_mono h)

lemma sp_filter_le (i k : ℕ) : (sp N i).filter (fun z => z.val ≤ k) = sp N (min i k) := by
  ext z; simp only [Finset.mem_filter, mem_sp]; omega

lemma sp_sdiff_filter (i j k : ℕ) :
    (sp N j \ sp N i).filter (fun z => k < z.val) = sp N j \ sp N (max i k) := by
  ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_sp]; omega

lemma ps_nonneg (g : Fin (N + 1) → ℝ) (hg : ∀ z, 0 ≤ g z) (i : ℕ) : 0 ≤ ps g i :=
  Finset.sum_nonneg (fun z _ => hg z)

lemma ps_mono (g : Fin (N + 1) → ℝ) (hg : ∀ z, 0 ≤ g z) {i j : ℕ} (h : i ≤ j) : ps g i ≤ ps g j :=
  Finset.sum_le_sum_of_subset_of_nonneg (sp_mono h) (fun z _ _ => hg z)

lemma ps_le (g g' : Fin (N + 1) → ℝ) (h : ∀ z, g z ≤ g' z) (i : ℕ) : ps g i ≤ ps g' i :=
  Finset.sum_le_sum (fun z _ => h z)

lemma ps_sub_le (g g' : Fin (N + 1) → ℝ) (h : ∀ z, g z ≤ g' z) {i j : ℕ} (hij : i ≤ j) :
    ps g j - ps g i ≤ ps g' j - ps g' i := by
  rw [← sum_sp_sdiff g hij, ← sum_sp_sdiff g' hij]
  exact Finset.sum_le_sum (fun z _ => h z)

lemma sum_symmDiff_sp (g : Fin (N + 1) → ℝ) (hg : ∀ z, 0 ≤ g z) (i j : ℕ) :
    ∑ z ∈ symmDiff (sp N i) (sp N j), g z = |ps g i - ps g j| := by
  rcases le_total i j with h | h
  · rw [symmDiff_of_le (sp_mono h), sum_sp_sdiff g h, abs_sub_comm,
      abs_of_nonneg (by linarith [ps_mono g hg h])]
  · rw [symmDiff_of_ge (sp_mono h), sum_sp_sdiff g h, abs_of_nonneg (by linarith [ps_mono g hg h])]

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

lemma foot_of_le {x : Fin (N + 1)} (h : x.val ≤ L) : foot par hpar L x = x := by
  rw [foot, dif_pos h]

lemma foot_of_lt {x : Fin (N + 1)} (h : L < x.val) : foot par hpar L x = foot par hpar L (par x) := by
  rw [foot, dif_neg (by omega)]

lemma foot_le (x : Fin (N + 1)) : (foot par hpar L x).val ≤ L := by
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  by_cases h : x.val ≤ L
  · rw [foot_of_le par hpar L h]; exact h
  · have hx : x ≠ 0 := fun h0 => h (by rw [h0]; exact Nat.zero_le _)
    rw [foot_of_lt par hpar L (by omega)]
    exact ih _ (hpar x hx)

lemma hang_of_le {x : Fin (N + 1)} (h : x.val ≤ L) : hang par hpar L x = ∅ := by
  ext z
  simp only [hang, Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and,
    not_lt]
  intro hz
  have := (mem_anc par hpar hz).2
  rw [Fin.le_def] at this
  omega

variable (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)

include hspine in

lemma anc_spine (x : Fin (N + 1)) :
    (anc par hpar x).toFinset.filter (fun z => ¬ L < z.val) = sp N (foot par hpar L x).val := by
  induction x using WellFoundedLT.induction with | _ x ih => ?_
  by_cases hx : x = 0
  · subst hx
    rw [anc_zero, foot_of_le par hpar L (by simp), Fin.val_zero, sp_zero]
    rfl
  · rw [anc_of_ne par hpar hx, List.toFinset_cons, Finset.filter_insert, ih _ (hpar x hx)]
    by_cases hL : x.val ≤ L
    · have hp := hspine x hx hL
      rw [if_pos (by omega), foot_of_le par hpar L hL, foot_of_le par hpar L (by omega)]
      ext z
      simp only [Finset.mem_insert, mem_sp, Fin.ext_iff]
      have := (ne_zero_iff x).mp hx
      omega
    · rw [if_neg (by omega), foot_of_lt par hpar L (x := x) (by omega)]

variable (c : Fin (N + 1) → ℝ) (hc : ∀ x, 0 ≤ c x)

lemma filter_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) (p : α → Prop) [DecidablePred p] :
    (symmDiff s t).filter p = symmDiff (s.filter p) (t.filter p) := by
  ext z; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto

include hspine in

theorem ptree_dist_split (x y : Fin (N + 1)) :
    (ptree par hpar c hc).dist x y =
      ∑ z ∈ symmDiff (hang par hpar L x) (hang par hpar L y), c z +
        ∑ z ∈ symmDiff (sp N (foot par hpar L x).val) (sp N (foot par hpar L y).val), c z := by
  rw [ptree_dist_symmDiff, ← Finset.sum_filter_add_sum_filter_not _ (fun z => L < z.val),
    filter_symmDiff, filter_symmDiff, anc_spine par hpar L hspine, anc_spine par hpar L hspine]
  rfl

end Spine

section Regular
variable {N : ℕ} (L : ℕ) (b hw : Fin (N + 1) → ℝ) (g₁ g₂ : ℕ)

noncomputable def regW (z : Fin (N + 1)) : ℝ :=
  if z.val ≤ L then (if z.val ≤ g₁ ∨ g₂ < z.val then 0 else b z) else hw z

variable {L b hw g₁ g₂}

lemma regW_nonneg (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z) (z : Fin (N + 1)) :
    0 ≤ regW L b hw g₁ g₂ z := by
  unfold regW; split_ifs <;> first | exact le_refl 0 | exact hb0 z | exact hw0 z

lemma regW_le (hb0 : ∀ z, 0 ≤ b z) {z : Fin (N + 1)} (hz : z.val ≤ L) : regW L b hw g₁ g₂ z ≤ b z := by
  unfold regW; rw [if_pos hz]; split_ifs
  · exact hb0 z
  · exact le_refl _

lemma regW_hang {z : Fin (N + 1)} (hz : L < z.val) : regW L b hw g₁ g₂ z = hw z := by
  unfold regW; rw [if_neg (by omega)]

lemma regW_le_g₁ (hb0 : ∀ z, 0 ≤ b z) {z : Fin (N + 1)} (hz : z.val ≤ L) :
    regW L b hw g₁ g₂ z ≤ b z - (if z.val ≤ g₁ then b z else 0) := by
  unfold regW; rw [if_pos hz]
  have := hb0 z
  by_cases h1 : z.val ≤ g₁ <;> by_cases h2 : g₂ < z.val <;> simp [h1, h2] <;> linarith

lemma regW_le_g₂ (hb0 : ∀ z, 0 ≤ b z) {z : Fin (N + 1)} (hz : z.val ≤ L) :
    regW L b hw g₁ g₂ z ≤ b z - (if g₂ < z.val then b z else 0) := by
  unfold regW; rw [if_pos hz]
  have := hb0 z
  by_cases h1 : z.val ≤ g₁ <;> by_cases h2 : g₂ < z.val <;> simp [h1, h2] <;> linarith

lemma regW_ge (hb0 : ∀ z, 0 ≤ b z) {z : Fin (N + 1)} (hz : z.val ≤ L) :
    b z - (if z.val ≤ g₁ then b z else 0) - (if g₂ < z.val then b z else 0) ≤ regW L b hw g₁ g₂ z := by
  unfold regW; rw [if_pos hz]
  have := hb0 z
  by_cases h1 : z.val ≤ g₁ <;> by_cases h2 : g₂ < z.val <;> simp [h1, h2] <;> linarith

lemma ps_regW_le₁ (hb0 : ∀ z, 0 ≤ b z) (r : ℝ) (hund₁ : 3 * r ≤ ps b g₁) {f : ℕ} (hf : f ≤ L) :
    ps (regW L b hw g₁ g₂) f ≤ max 0 (ps b f - 3 * r) := by
  have h1 : ps (regW L b hw g₁ g₂) f ≤ ps b f - ps b (min f g₁) := by
    unfold ps
    refine le_trans (Finset.sum_le_sum (fun z hz => regW_le_g₁ hb0 (le_trans (mem_sp.mp hz).2 hf)))
      (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, sp_filter_le]
  rcases le_total f g₁ with h | h
  · rw [min_eq_left h] at h1; exact le_trans h1 (by simp)
  · rw [min_eq_right h] at h1; exact le_trans h1 (by linarith [le_max_right 0 (ps b f - 3 * r)])

lemma ps_regW_le₂ (hb0 : ∀ z, 0 ≤ b z) (r : ℝ) (hg₂ : g₂ ≤ L) (hund₂ : 3 * r ≤ ps b L - ps b g₂)
    {f : ℕ} (hf : f ≤ L) :
    ps (regW L b hw g₁ g₂) L - ps (regW L b hw g₁ g₂) f ≤ max 0 ((ps b L - ps b f) - 3 * r) := by
  have h1 : ps (regW L b hw g₁ g₂) L - ps (regW L b hw g₁ g₂) f ≤
      (ps b L - ps b f) - (ps b L - ps b (max f g₂)) := by
    rw [← sum_sp_sdiff _ hf, ← sum_sp_sdiff _ hf, ← sum_sp_sdiff _ (max_le hf hg₂)]
    refine le_trans (Finset.sum_le_sum (fun z hz => regW_le_g₂ hb0
      (mem_sp.mp (Finset.mem_sdiff.mp hz).1).2)) (le_of_eq ?_)
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, sp_sdiff_filter]
  rcases le_total g₂ f with h | h
  · rw [max_eq_left h] at h1; exact le_trans h1 (by simp)
  · rw [max_eq_right h] at h1; exact le_trans h1 (by linarith [le_max_right 0 (ps b L - ps b f - 3 * r)])

variable (L b hw g₁ g₂) (par : Fin (N + 1) → Fin (N + 1)) (hpar : ∀ x, x ≠ 0 → par x < x)
  (hb0 : ∀ z, 0 ≤ b z) (hw0 : ∀ z, 0 ≤ hw z)

noncomputable def regTree : WeightedTree (Fin (N + 1)) :=
  ptree par hpar (regW L b hw g₁ g₂) (regW_nonneg hb0 hw0)

variable (hL : L ≤ N) (hspine : ∀ z : Fin (N + 1), z ≠ 0 → z.val ≤ L → (par z).val + 1 = z.val)

def lnode {l k : ℕ} (h : l ≤ k) : Fin (k + 1) := ⟨l, Nat.lt_succ_of_le h⟩

include hspine in
lemma regTree_dist (x y : Fin (N + 1)) :
    (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist x y =
      ∑ z ∈ symmDiff (hang par hpar L x) (hang par hpar L y), hw z +
        ∑ z ∈ symmDiff (sp N (foot par hpar L x).val) (sp N (foot par hpar L y).val),
          regW L b hw g₁ g₂ z := by
  rw [regTree, ptree_dist_split par hpar L hspine]
  congr 1
  refine Finset.sum_congr rfl (fun z hz => regW_hang ?_)
  rcases Finset.mem_symmDiff.mp hz with ⟨h, -⟩ | ⟨h, -⟩ <;> exact (Finset.mem_filter.mp h).2

include hspine in

lemma regTree_dist_p₁ (x : Fin (N + 1)) :
    (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist x 0 =
      depth par hpar L hw x + ps (regW L b hw g₁ g₂) (foot par hpar L x).val := by
  rw [regTree_dist L b hw g₁ g₂ par hpar hb0 hw0 hspine, hang_of_le par hpar L (x := 0) (by simp),
    foot_of_le par hpar L (x := 0) (by simp), Fin.val_zero, sp_zero, ← Finset.bot_eq_empty, symmDiff_bot,
    symmDiff_bot]
  rfl

include hspine in

lemma regTree_dist_p₂ (x : Fin (N + 1)) :
    (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist x (lnode hL) =
      depth par hpar L hw x + (ps (regW L b hw g₁ g₂) L - ps (regW L b hw g₁ g₂) (foot par hpar L x).val) := by
  have hl : (lnode hL : Fin (N + 1)).val ≤ L := le_refl L
  rw [regTree_dist L b hw g₁ g₂ par hpar hb0 hw0 hspine, hang_of_le par hpar L hl,
    foot_of_le par hpar L hl, show ((lnode hL : Fin (N + 1)) : ℕ) = L from rfl,
    ← Finset.bot_eq_empty, symmDiff_bot, symmDiff_of_le (sp_mono (foot_le par hpar L x)),
    sum_sp_sdiff _ (foot_le par hpar L x)]
  rfl

include hspine in
lemma regTree_dist_ports :
    (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist 0 (lnode hL) = ps (regW L b hw g₁ g₂) L := by
  rw [regTree_dist_p₂ L b hw g₁ g₂ par hpar hb0 hw0 hL hspine, depth, hang_of_le par hpar L (x := 0) (by simp),
    foot_of_le par hpar L (x := 0) (by simp), Fin.val_zero]
  simp [ps, sp_zero]

include hspine in

theorem regTree_h9 {n : ℕ} (d : Fin n → Fin n → ℝ) (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z)
    (r : ℝ) (hr : 0 ≤ r) (hg₂ : g₂ ≤ L)
    (hund₁ : 3 * r ≤ ps b g₁) (hund₂ : 3 * r ≤ ps b L - ps b g₂)
    (inP : Fin n → Prop) (ev : Fin n → Fin (N + 1)) (pos : Fin n → ℕ)
    (hpos : ∀ v, inP v → pos v ≤ L)
    (halign : ∀ v, inP v → |ps b (foot par hpar L (ev v)).val - ps b (pos v)| ≤ r)
    (hdepth : ∀ v, inP v → depth par hpar L hw (ev v) ≤ r)
    (hguard : ∀ v, inP v → (ps a (pos v) ≤ 6 * r ∨ ps a L - ps a (pos v) ≤ 6 * r) →
      depth par hpar L hw (ev v) = 0)
    (hdom : ∀ u v, inP u → inP v →
      ∑ z ∈ symmDiff (hang par hpar L (ev u)) (hang par hpar L (ev v)), hw z +
        |ps b (foot par hpar L (ev u)).val - ps b (foot par hpar L (ev v)).val| ≤ d u v)
    (hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → par z ≠ x) → ∃ v, inP v ∧ ev v = x) :
    let t := regTree L b hw g₁ g₂ par hpar hb0 hw0
    (∀ u v, inP u → inP v → t.dist (ev u) (ev v) ≤ d u v) ∧
    (∀ v, inP v → t.dist (ev v) 0 ≤ ps a (pos v)) ∧
    (∀ v, inP v → t.dist (ev v) (lnode hL) ≤ ps a L - ps a (pos v)) ∧
    t.dist 0 (lnode hL) ≤ ps a L ∧
    (∀ c, (∀ y₁ y₂, t.G.Adj c y₁ → t.G.Adj c y₂ → y₁ = y₂) →
      (∃ v, inP v ∧ ev v = c) ∨ c = 0 ∨ c = lnode hL) := by
  intro t
  have ha0 : ∀ z, 0 ≤ a z := fun z => (hb0 z).trans (hba z)
  have hdep0 : ∀ x, 0 ≤ depth par hpar L hw x := fun x => Finset.sum_nonneg (fun z _ => hw0 z)
  refine ⟨fun u v hu hv => ?_, fun v hv => ?_, fun v hv => ?_, ?_, fun c hc => ?_⟩
  ·
    show (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev u) (ev v) ≤ d u v
    rw [regTree_dist L b hw g₁ g₂ par hpar hb0 hw0 hspine]
    refine le_trans ?_ (hdom u v hu hv)
    rw [← sum_symmDiff_sp b hb0]
    refine add_le_add_right (Finset.sum_le_sum (fun z hz => regW_le hb0 ?_)) _
    rcases Finset.mem_symmDiff.mp hz with ⟨h, -⟩ | ⟨h, -⟩
    · exact le_trans (mem_sp.mp h).2 (foot_le par hpar L _)
    · exact le_trans (mem_sp.mp h).2 (foot_le par hpar L _)
  ·
    show (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev v) 0 ≤ _
    rw [regTree_dist_p₁ L b hw g₁ g₂ par hpar hb0 hw0 hspine]
    have hf := foot_le par hpar L (ev v)
    have h1 := ps_regW_le₁ (hw := hw) (g₂ := g₂) hb0 r hund₁ hf
    have h2 := (abs_le.mp (halign v hv)).2
    have h3 := ps_le b a hba (pos v)
    have h4 := ps_nonneg a ha0 (pos v)
    by_cases hg : ps a (pos v) ≤ 6 * r ∨ ps a L - ps a (pos v) ≤ 6 * r
    · rw [hguard v hv hg, zero_add]
      refine le_trans h1 (max_le h4 (by linarith))
    · push Not at hg
      have h5 := hdepth v hv
      rcases le_total (ps b (foot par hpar L (ev v)).val - 3 * r) 0 with h | h
      · rw [max_eq_left h] at h1; linarith
      · rw [max_eq_right h] at h1; linarith
  ·
    show (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist (ev v) (lnode hL) ≤ _
    rw [regTree_dist_p₂ L b hw g₁ g₂ par hpar hb0 hw0 hL hspine]
    have hf := foot_le par hpar L (ev v)
    have h1 := ps_regW_le₂ (hw := hw) (g₁ := g₁) hb0 r hg₂ hund₂ hf
    have h2 := (abs_le.mp (halign v hv)).1
    have h3 := ps_sub_le b a hba (hpos v hv)
    have h4 : 0 ≤ ps a L - ps a (pos v) := by linarith [ps_mono a ha0 (hpos v hv)]
    by_cases hg : ps a (pos v) ≤ 6 * r ∨ ps a L - ps a (pos v) ≤ 6 * r
    · rw [hguard v hv hg, zero_add]
      refine le_trans h1 (max_le h4 (by linarith))
    · push Not at hg
      have h5 := hdepth v hv
      rcases le_total (ps b L - ps b (foot par hpar L (ev v)).val - 3 * r) 0 with h | h
      · rw [max_eq_left h] at h1; linarith
      · rw [max_eq_right h] at h1; linarith
  ·
    show (regTree L b hw g₁ g₂ par hpar hb0 hw0).dist 0 (lnode hL) ≤ _
    rw [regTree_dist_ports L b hw g₁ g₂ par hpar hb0 hw0 hL hspine]
    exact le_trans (Finset.sum_le_sum (fun z hz => regW_le hb0 (mem_sp.mp hz).2)) (ps_le b a hba L)
  ·
    by_cases h0 : c = 0
    · exact Or.inr (Or.inl h0)
    by_cases hcL : c.val = L
    · exact Or.inr (Or.inr (Fin.ext hcL))
    have hnochild := ptree_leaf par hpar _ (regW_nonneg hb0 hw0) h0 hc
    by_cases hlt : c.val < L
    · exfalso
      let z : Fin (N + 1) := ⟨c.val + 1, by omega⟩
      have hz0 : z ≠ 0 := by rw [ne_zero_iff]; simp [z]
      refine hnochild z hz0 (Fin.ext ?_)
      have hzv : z.val = c.val + 1 := rfl
      have := hspine z hz0 (by omega)
      omega
    · obtain ⟨v, hv, hev⟩ := hleafH c (by omega) hnochild
      exact Or.inl ⟨v, hv, hev⟩

lemma sp_filter_gt (j k : ℕ) : (sp N j).filter (fun z => k < z.val) = sp N j \ sp N k := by
  ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_sp]; omega

theorem regTree_weight (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z) (r : ℝ) (hg₁ : g₁ ≤ L) (hg₂ : g₂ ≤ L)
    (hlen₁ : ps a g₁ ≤ 6 * r) (hlen₂ : ps a L - ps a g₂ ≤ 6 * r) :
    ∑ e ∈ (regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset, (regTree L b hw g₁ g₂ par hpar hb0 hw0).w e =
      ps (regW L b hw g₁ g₂) L + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ∧
    ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤
      ∑ e ∈ (regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset, (regTree L b hw g₁ g₂ par hpar hb0 hw0).w e := by
  have hsplit : ∑ e ∈ (regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset,
      (regTree L b hw g₁ g₂ par hpar hb0 hw0).w e =
      ps (regW L b hw g₁ g₂) L + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z := by
    rw [regTree, ptree_weight, ← Finset.sum_filter_add_sum_filter_not _ (fun z => z.val ≤ L)]
    have e1 : (Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0)).filter (fun z => z.val ≤ L) = sp N L := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sp, ne_zero_iff]; omega
    have e2 : (Finset.univ.filter (fun x : Fin (N + 1) => x ≠ 0)).filter (fun z => ¬ z.val ≤ L) =
        Finset.univ.filter (fun z : Fin (N + 1) => L < z.val) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_zero_iff]; omega
    rw [e1, e2]
    congr 1
    exact Finset.sum_congr rfl (fun z hz => regW_hang (Finset.mem_filter.mp hz).2)
  refine ⟨hsplit, ?_⟩
  rw [hsplit]
  have hcore : ps b L - ps b g₁ - (ps b L - ps b g₂) ≤ ps (regW L b hw g₁ g₂) L := by
    unfold ps
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun z hz => regW_ge hb0 (mem_sp.mp hz).2))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
      sp_filter_le, min_eq_right hg₁, sp_filter_gt, sum_sp_sdiff _ hg₂]
    rfl
  have h1 := ps_le b a hba g₁
  have h2 := ps_sub_le b a hba hg₂
  linarith

include hspine in

theorem lemma_8_8 {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
    {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι) (P : ι) (p₁ p₂ : Fin m)
    (hp₁ : IsPort cellNodes P p₁) (hp₂ : IsPort cellNodes P p₂) (hp₁₂ : p₁ ≠ p₂)
    (hports : ∀ p, IsPort cellNodes P p → p = p₁ ∨ p = p₂)
    (a : Fin (N + 1) → ℝ) (hba : ∀ z, b z ≤ a z) (r : ℝ) (hr : 0 ≤ r) (hg₁ : g₁ ≤ L) (hg₂ : g₂ ≤ L)
    (hlen₁ : ps a g₁ ≤ 6 * r) (hlen₂ : ps a L - ps a g₂ ≤ 6 * r)
    (hund₁ : 3 * r ≤ ps b g₁) (hund₂ : 3 * r ≤ ps b L - ps b g₂)
    (ev : Fin n → Fin (N + 1)) (pos : Fin n → ℕ)
    (hK₁ : ∀ v, cell v = P → K.dist (q v) p₁ = ps a (pos v))
    (hK₂ : ∀ v, cell v = P → K.dist (q v) p₂ = ps a L - ps a (pos v))
    (hK₁₂ : K.dist p₁ p₂ = ps a L)
    (hpos : ∀ v, cell v = P → pos v ≤ L)
    (halign : ∀ v, cell v = P → |ps b (foot par hpar L (ev v)).val - ps b (pos v)| ≤ r)
    (hdepth : ∀ v, cell v = P → depth par hpar L hw (ev v) ≤ r)
    (hguard : ∀ v, cell v = P → (ps a (pos v) ≤ 6 * r ∨ ps a L - ps a (pos v) ≤ 6 * r) →
      depth par hpar L hw (ev v) = 0)
    (hdom : ∀ u v, cell u = P → cell v = P →
      ∑ z ∈ symmDiff (hang par hpar L (ev u)) (hang par hpar L (ev v)), hw z +
        |ps b (foot par hpar L (ev u)).val - ps b (foot par hpar L (ev v)).val| ≤ d u v)
    (hleafH : ∀ x : Fin (N + 1), L < x.val → (∀ z, z ≠ 0 → par z ≠ x) → ∃ v, cell v = P ∧ ev v = x) :
    Feasible d K q cellNodes cell P (regTree L b hw g₁ g₂ par hpar hb0 hw0) ev
        (fun p => if p = p₁ then 0 else lnode hL) ∧
    ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤
      ∑ e ∈ (regTree L b hw g₁ g₂ par hpar hb0 hw0).G.edgeFinset,
        (regTree L b hw g₁ g₂ par hpar hb0 hw0).w e ∧
    ∀ KP : ℝ, (∀ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      Feasible d K q cellNodes cell P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP) →
      ps b L - 12 * r + ∑ z ∈ Finset.univ.filter (fun z : Fin (N + 1) => L < z.val), hw z ≤ KP := by
  obtain ⟨h9a, h9b₁, h9b₂, h9c, hleaf⟩ := regTree_h9 L b hw g₁ g₂ par hpar hb0 hw0 hL hspine d a hba r hr
    hg₂ hund₁ hund₂ (fun v => cell v = P) ev pos hpos halign hdepth hguard hdom hleafH
  have hW := (regTree_weight L b hw g₁ g₂ par hpar hb0 hw0 a hba r hg₁ hg₂ hlen₁ hlen₂).2
  set t := regTree L b hw g₁ g₂ par hpar hb0 hw0
  have hF : Feasible d K q cellNodes cell P t ev (fun p => if p = p₁ then 0 else lnode hL) := by
    refine ⟨fun u v hu hv => h9a u v hu hv, fun v p hv hp => ?_, fun p p' hp hp' => ?_, fun c hc => ?_⟩
    · dsimp only
      rcases hports p hp with rfl | rfl
      · rw [if_pos rfl, hK₁ v hv]; exact h9b₁ v hv
      · rw [if_neg (Ne.symm hp₁₂), hK₂ v hv]; exact h9b₂ v hv
    · dsimp only
      rcases hports p hp with rfl | rfl <;> rcases hports p' hp' with rfl | rfl
      · rw [if_pos rfl, WT.dist_self, WT.dist_self]
      · rw [if_pos rfl, if_neg (Ne.symm hp₁₂), hK₁₂]; exact h9c
      · rw [if_pos rfl, if_neg (Ne.symm hp₁₂), WT.dist_comm, WT.dist_comm K, hK₁₂]; exact h9c
      · rw [if_neg (Ne.symm hp₁₂), WT.dist_self, WT.dist_self]
    · dsimp only
      rcases hleaf c hc with h | h | h
      · exact Or.inl h
      · exact Or.inr ⟨p₁, hp₁, by rw [if_pos rfl]; exact h.symm⟩
      · exact Or.inr ⟨p₂, hp₂, by rw [if_neg (Ne.symm hp₁₂)]; exact h.symm⟩
  exact ⟨hF, hW, fun KP hKP => le_trans hW (hKP _ t ev _ hF)⟩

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

lemma length_pathW : (pathW K p₁ p₂).length = (K.path p₁ p₂).length := by
  simp [pathW]

lemma dist_getVert_left (i : ℕ) :
    K.dist p₁ ((K.path p₁ p₂).getVert i) = ((pathW K p₁ p₂).take i).sum := by
  have hW : ((K.path p₁ p₂).take i).IsPath := (WT.path_isPath K p₁ p₂).take i
  have heq : (K.path p₁ p₂).take i = K.path p₁ ((K.path p₁ p₂).getVert i) :=
    (K.isTree.existsUnique_path _ _).unique hW (WT.path_isPath K _ _)
  unfold WeightedTree.dist KServer.walkWeight
  rw [← heq, Walk.darts_take, pathW, List.map_take]

lemma dist_getVert_right (i : ℕ) :
    K.dist ((K.path p₁ p₂).getVert i) p₂ = ((pathW K p₁ p₂).drop i).sum := by
  have hW : ((K.path p₁ p₂).drop i).IsPath := (WT.path_isPath K p₁ p₂).drop i
  have heq : (K.path p₁ p₂).drop i = K.path ((K.path p₁ p₂).getVert i) p₂ :=
    (K.isTree.existsUnique_path _ _).unique hW (WT.path_isPath K _ _)
  unfold WeightedTree.dist KServer.walkWeight
  rw [← heq, Walk.darts_drop, pathW, List.map_drop]

noncomputable def pathA (N : ℕ) (z : Fin (N + 1)) : ℝ :=
  if h : 0 < z.val ∧ z.val ≤ (pathW K p₁ p₂).length then (pathW K p₁ p₂)[z.val - 1] else 0

lemma pathA_nonneg (N : ℕ) (z : Fin (N + 1)) : 0 ≤ pathA K p₁ p₂ N z := by
  unfold pathA
  split_ifs with h
  · simp only [pathW, List.getElem_map]
    exact K.w_nonneg _ (Dart.edge_mem _)
  · exact le_refl 0

lemma ps_pathA {N : ℕ} (hN : (K.path p₁ p₂).length ≤ N) :
    ∀ i, i ≤ (K.path p₁ p₂).length → ps (pathA K p₁ p₂ N) i = ((pathW K p₁ p₂).take i).sum := by
  intro i
  induction i with
  | zero => intro _; simp [ps, sp_zero]
  | succ i ih =>
    intro hi
    have hl := length_pathW K p₁ p₂
    let z : Fin (N + 1) := ⟨i + 1, by omega⟩
    have hsp : sp N (i + 1) = insert z (sp N i) := by
      ext y; simp only [Finset.mem_insert, mem_sp, Fin.ext_iff, z]; omega
    have hz : z ∉ sp N i := by simp [mem_sp, z]
    have hlt : i < (pathW K p₁ p₂).length := by omega
    rw [ps, hsp, Finset.sum_insert hz, ← ps, ih (by omega), List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, List.sum_append, List.sum_singleton, add_comm]
    congr 1
    simp only [pathA, z]
    rw [dif_pos (by omega)]
    rfl

theorem interval_dists {N : ℕ} (hN : (K.path p₁ p₂).length ≤ N) :
    (∀ i, i ≤ (K.path p₁ p₂).length →
      K.dist ((K.path p₁ p₂).getVert i) p₁ = ps (pathA K p₁ p₂ N) i) ∧
    (∀ i, i ≤ (K.path p₁ p₂).length →
      K.dist ((K.path p₁ p₂).getVert i) p₂ =
        ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length - ps (pathA K p₁ p₂ N) i) ∧
    K.dist p₁ p₂ = ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length := by
  have hl := length_pathW K p₁ p₂
  have hall : K.dist p₁ p₂ = ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length := by
    rw [ps_pathA K p₁ p₂ hN _ le_rfl, ← hl, List.take_length]
    unfold WeightedTree.dist KServer.walkWeight
    rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, hall⟩
  · rw [WT.dist_comm, dist_getVert_left, ps_pathA K p₁ p₂ hN i hi]
  · rw [dist_getVert_right, ← hall, ps_pathA K p₁ p₂ hN i hi]
    have := List.sum_take_add_sum_drop (pathW K p₁ p₂) i
    have h2 : K.dist p₁ p₂ = (pathW K p₁ p₂).sum := by
      unfold WeightedTree.dist KServer.walkWeight; rfl
    linarith

lemma exists_pos {x : Fin m} (hx : x ∈ (K.path p₁ p₂).support) :
    ∃ i, i ≤ (K.path p₁ p₂).length ∧ (K.path p₁ p₂).getVert i = x := by
  obtain ⟨i, h1, h2⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  exact ⟨i, h2, h1⟩

theorem interval_hK {n N : ℕ} (hN : (K.path p₁ p₂).length ≤ N) (q : Fin n → Fin m) (inP : Fin n → Prop)
    (pos : Fin n → ℕ)
    (hpos : ∀ v, inP v → pos v ≤ (K.path p₁ p₂).length ∧ (K.path p₁ p₂).getVert (pos v) = q v) :
    (∀ v, inP v → K.dist (q v) p₁ = ps (pathA K p₁ p₂ N) (pos v)) ∧
    (∀ v, inP v → K.dist (q v) p₂ =
      ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length - ps (pathA K p₁ p₂ N) (pos v)) ∧
    K.dist p₁ p₂ = ps (pathA K p₁ p₂ N) (K.path p₁ p₂).length := by
  obtain ⟨h1, h2, h3⟩ := interval_dists K p₁ p₂ hN
  refine ⟨fun v hv => ?_, fun v hv => ?_, h3⟩
  · rw [← (hpos v hv).2]; exact h1 _ (hpos v hv).1
  · rw [← (hpos v hv).2]; exact h2 _ (hpos v hv).1

end MTSPRCE

end ASM15


section ASM16
-- from Solutions.AL.Tree

open scoped Classical

namespace MTSPAL
open SimpleGraph
section TreeLem
variable {V : Type*} {G : SimpleGraph V}

lemma mem_path_edges_iff (hT : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (e : Sym2 V) : e ∈ p.edges ↔ ¬ (G.deleteEdges {e}).Reachable u v := by
  classical
  constructor
  · intro he hR
    obtain ⟨q⟩ := hR
    let q' := q.toPath
    have hq'p : (q'.val.mapLe (G.deleteEdges_le {e})).IsPath := q'.property.mapLe _
    have heq : q'.val.mapLe (G.deleteEdges_le {e}) = p := by
      have := (hT.existsUnique_path u v).unique hq'p hp
      exact this
    rw [← heq, Walk.edges_mapLe_eq_edges] at he
    have := q'.val.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at this
    exact this.2 rfl
  · intro hR
    by_contra he
    exact hR ⟨p.toDeleteEdge e he⟩

end TreeLem

namespace WT
open TreeCoverLB

variable {X : Type*} (T : WeightedTree X)

lemma path_isPath (a b : X) : (T.path a b).IsPath :=
  (T.isTree.existsUnique_path a b).exists.choose_spec

lemma mem_path_edges (a b : X) (e : Sym2 X) :
    e ∈ (T.path a b).edges ↔ ¬ (T.G.deleteEdges {e}).Reachable a b :=
  mem_path_edges_iff T.isTree _ (path_isPath T a b) e

lemma dist_eq_sum [Fintype X] (a b : X) :
    T.dist a b = ∑ e ∈ T.G.edgeFinset, if e ∈ (T.path a b).edges then T.w e else 0 := by
  have hp := path_isPath T a b
  have h1 : T.dist a b = ((T.path a b).edges.map T.w).sum := by
    unfold TreeCoverLB.WeightedTree.dist KServer.walkWeight
    rw [Walk.edges, List.map_map]
    rfl
  rw [h1, ← List.sum_toFinset _ hp.isTrail.edges_nodup, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [List.mem_toFinset, Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h => ⟨(T.path a b).edges_subset_edgeSet h, h⟩, fun h => h.2⟩

lemma dist_comm [Fintype X] (a b : X) : T.dist a b = T.dist b a := by
  rw [dist_eq_sum, dist_eq_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [mem_path_edges, reachable_comm]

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

lemma mem_Pk {x y : Fin m} {f : Sym2 (Fin m)} :
    f ∈ Pk K x y ↔ f ∈ K.G.edgeSet ∧ ¬ (K.G.deleteEdges {f}).Reachable x y := by
  rw [Pk, Finset.mem_filter, mem_edgeFinset]

lemma Pk_subset (x y : Fin m) : Pk K x y ⊆ K.G.edgeFinset := Finset.filter_subset _ _

lemma dist_eq_Pk (x y : Fin m) : K.dist x y = ∑ f ∈ Pk K x y, K.w f := by
  rw [WT.dist_eq_sum, Pk, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  by_cases h : f ∈ (K.path x y).edges
  · rw [if_pos h, if_pos ((WT.mem_path_edges K x y f).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((WT.mem_path_edges K x y f).mpr h'))]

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

lemma mP_le {P : ι} {F : SimpleGraph (Fin n ⊕ Fin m)} (hF : IsPortRootedForest cellNodes cell P F) :
    mP d K q cellNodes cell P ≤ pfWeight d K q F :=
  ciInf_le (Set.finite_range _).bddBelow (⟨F, hF⟩ : {F // IsPortRootedForest cellNodes cell P F})

lemma dist_nonneg (a b : Fin m) : 0 ≤ K.dist a b := by
  rw [WT.dist_eq_sum]
  refine Finset.sum_nonneg (fun e he => ?_)
  split_ifs
  · exact K.w_nonneg e (mem_edgeFinset.mp he)
  · exact le_refl 0

section Hyp
variable (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
  (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
  (hcell : ∀ v, q v ∈ cellNodes (cell v))
  (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)

include hq in
lemma dist_le_edgeCost (a x : Fin n) : K.dist (q a) (q x) ≤ DoublingMST.edgeCost d s(a, x) :=
  le_min (hq a x) (by rw [WT.dist_comm]; exact hq x a)

include hq in
lemma edgeCost_nonneg (e : Sym2 (Fin n)) : 0 ≤ DoublingMST.edgeCost d e := by
  induction e with
  | _ a b => exact (dist_nonneg K _ _).trans (dist_le_edgeCost d K q hq a b)

include hq in
lemma pfCost_nonneg (e : Sym2 (Fin n ⊕ Fin m)) : 0 ≤ pfCost d K q e := by
  induction e with
  | _ x y =>
    show 0 ≤ cst d K q x y
    cases x <;> cases y
    · exact edgeCost_nonneg d K q hq _
    · exact dist_nonneg K _ _
    · exact dist_nonneg K _ _
    · exact le_refl 0

include hconn in

lemma dist_proj_le {P : ι} {a x : Fin n} (ha : q a ∈ cellNodes P) :
    K.dist (q a) (proj K cellNodes P (q x)) ≤ K.dist (q a) (q x) := by
  have hP : (cellNodes P).Nonempty := ⟨_, ha⟩
  conv_lhs => rw [← proj_of_mem K cellNodes hconn ha]
  rw [WT.dist_eq_sum, WT.dist_eq_sum]
  refine Finset.sum_le_sum (fun e he => ?_)
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (path_proj K cellNodes hconn hP _ _ h1).2 h2
  · exact K.w_nonneg e (mem_edgeFinset.mp he)
  · exact le_refl _

include hconn hedge hcell hq in

theorem mP_le_touch {E : Finset (Sym2 (Fin n))} (hE : (DoublingMST.completeGraph n).SpanConnected E)
    {P : ι} (hP : ∃ v, cell v ≠ P) :
    mP d K q cellNodes cell P ≤
      ∑ e ∈ E.filter (fun e => ∃ z ∈ e, cell z = P), DoublingMST.edgeCost d e := by

  set I := E.filter (fun e => ∀ z ∈ e, cell z = P) with hI
  set GI : SimpleGraph (Fin n) := fromEdgeSet (I : Set (Sym2 (Fin n))) with hGI
  set comp : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (GI.Reachable u) with hcomp
  have mem_comp : ∀ u w, w ∈ comp u ↔ GI.Reachable u w := by simp [hcomp]
  have comp_eq : ∀ u w, GI.Reachable u w → comp u = comp w := by
    intro u w h
    ext z
    rw [mem_comp, mem_comp]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have adjI : ∀ u w, s(u, w) ∈ I → GI.Reachable u w := by
    intro u w h
    by_cases huw : u = w
    · subst huw; exact Reachable.refl _
    · exact Adj.reachable (by rw [hGI, fromEdgeSet_adj]; exact ⟨h, huw⟩)

  have hout : ∀ u, cell u = P → ∃ a x, GI.Reachable u a ∧ cell a = P ∧ cell x ≠ P ∧ s(a, x) ∈ E := by
    intro u hu
    obtain ⟨v, hv⟩ := hP
    obtain ⟨W, hW⟩ := hE u v
    suffices key : ∀ a₀ b (W : (DoublingMST.completeGraph n).Walk a₀ b), (∀ e ∈ W.edges, e ∈ E) →
        cell b ≠ P → GI.Reachable u a₀ → cell a₀ = P →
        ∃ a x, GI.Reachable u a ∧ cell a = P ∧ cell x ≠ P ∧ s(a, x) ∈ E from
      key u v W hW hv (Reachable.refl _) hu
    intro a₀ b W
    induction W with
    | nil v => intro _ hb _ ha; exact absurd ha hb
    | @cons a₀ c b e h W ih =>
      intro hW hb hr ha
      have heE : e ∈ E := hW e (by simp [CombOpt.SpanningTree.Graph.Walk.edges])
      have he : e = s(a₀, c) := h
      subst he
      by_cases hc : cell c = P
      · refine ih (fun e' he' => hW e' (by simp [CombOpt.SpanningTree.Graph.Walk.edges, he'])) hb
          (hr.trans (adjI _ _ ?_)) hc
        rw [hI, Finset.mem_filter]
        refine ⟨heE, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · exact ⟨a₀, c, hr, ha, hc, heE⟩

  obtain ⟨v₀, -⟩ := hP
  have hout' : ∀ S : Finset (Fin n), ∃ ax : Fin n × Fin n, (∃ u, cell u = P ∧ comp u = S) →
      ax.1 ∈ S ∧ cell ax.1 = P ∧ cell ax.2 ≠ P ∧ s(ax.1, ax.2) ∈ E := by
    intro S
    by_cases hS : ∃ u, cell u = P ∧ comp u = S
    · obtain ⟨u, hu, rfl⟩ := hS
      obtain ⟨a, x, hr, ha, hx, hax⟩ := hout u hu
      exact ⟨(a, x), fun _ => ⟨(mem_comp u a).mpr hr, ha, hx, hax⟩⟩
    · exact ⟨(v₀, v₀), fun h => absurd h hS⟩
  choose ax hax using hout'
  set VP := Finset.univ.filter (fun u => cell u = P) with hVP
  set Comps := VP.image comp with hComps
  have hComp : ∀ S ∈ Comps, ∃ u, cell u = P ∧ comp u = S := by
    intro S hS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩
  have hcomp_a : ∀ S ∈ Comps, comp (ax S).1 = S := by
    intro S hS
    obtain ⟨u, hu, rfl⟩ := hComp S hS
    exact (comp_eq _ _ ((mem_comp _ _).mp (hax _ ⟨u, hu, rfl⟩).1)).symm
  have hnonempty : ∀ S ∈ Comps, (cellNodes P).Nonempty := by
    intro S hS
    exact ⟨q (ax S).1, (hax S (hComp S hS)).2.1 ▸ hcell _⟩
  set pt : Finset (Fin n) → Fin m := fun S => proj K cellNodes P (q (ax S).2) with hpt
  have hpt_port : ∀ S ∈ Comps, IsPort cellNodes P (pt S) := fun S hS =>
    proj_isPort K cellNodes hconn hedge (hax S (hComp S hS)).2.2.1 (hnonempty S hS) (hcell _)
  set att : Finset (Fin n) → Sym2 (Fin n ⊕ Fin m) := fun S => s(.inl (ax S).1, .inr (pt S)) with hatt

  set H : Finset (Sym2 (Fin n ⊕ Fin m)) := I.image (Sym2.map Sum.inl) ∪ Comps.image att with hH
  set GH : SimpleGraph (Fin n ⊕ Fin m) := fromEdgeSet (H : Set (Sym2 (Fin n ⊕ Fin m))) with hGH
  have hIadj : ∀ u w, GI.Adj u w → GH.Adj (.inl u) (.inl w) := by
    intro u w huw
    rw [hGI, fromEdgeSet_adj] at huw
    rw [hGH, fromEdgeSet_adj]
    refine ⟨?_, fun h => huw.2 (Sum.inl_injective h)⟩
    rw [Finset.mem_coe, hH]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(u, w), huw.1, rfl⟩)
  have hIreach : ∀ u w, GI.Reachable u w → GH.Reachable (.inl u) (.inl w) := by
    intro u w h
    exact h.map (⟨Sum.inl, fun h => hIadj _ _ h⟩ : GI →g GH)

  let φ : Fin n ⊕ Fin m → Fin m := fun z => match z with
    | .inl v => pt (comp v)
    | .inr p => p
  have hφadj : ∀ x y, GH.Adj x y → φ x = φ y := by
    intro x y hxy
    rw [hGH, fromEdgeSet_adj, Finset.mem_coe, hH, Finset.mem_union] at hxy
    rcases hxy.1 with h | h
    · obtain ⟨e, heI, he⟩ := Finset.mem_image.mp h
      induction e with
      | _ u w =>
        rw [Sym2.map_mk, Sym2.eq_iff] at he
        have hr := comp_eq u w (adjI u w heI)
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · show pt (comp u) = pt (comp w); rw [hr]
        · show pt (comp w) = pt (comp u); rw [hr]
    · obtain ⟨S, hS, he⟩ := Finset.mem_image.mp h
      rw [hatt, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show pt (comp (ax S).1) = pt S; rw [hcomp_a S hS]
      · show pt S = pt (comp (ax S).1); rw [hcomp_a S hS]
  have hφreach : ∀ x y, GH.Reachable x y → φ x = φ y := by
    intro x y ⟨W⟩
    induction W with
    | nil => rfl
    | cons h _ ih => exact (hφadj _ _ h).trans ih

  obtain ⟨F, hFle, hFac, hFr⟩ := GH.exists_isAcyclic_reachable_eq_le
  have hFr' : ∀ x y, F.Reachable x y ↔ GH.Reachable x y := fun x y => by rw [hFr]
  have hF : IsPortRootedForest cellNodes cell P F := by
    refine ⟨hFac, ?_, ?_⟩
    · intro x y hxy
      have hxy' := hFle hxy
      rw [hGH, fromEdgeSet_adj, Finset.mem_coe, hH, Finset.mem_union] at hxy'
      rcases hxy'.1 with h | h
      · obtain ⟨e, heI, he⟩ := Finset.mem_image.mp h
        induction e with
        | _ u w =>
          rw [Sym2.map_mk, Sym2.eq_iff] at he
          rw [hI, Finset.mem_filter] at heI
          have hu := heI.2 u (Sym2.mem_mk_left u w)
          have hw := heI.2 w (Sym2.mem_mk_right u w)
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hu, hw⟩
          · exact ⟨hw, hu⟩
      · obtain ⟨S, hS, he⟩ := Finset.mem_image.mp h
        rw [hatt, Sym2.eq_iff] at he
        have ha := (hax S (hComp S hS)).2.1
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨ha, hpt_port S hS⟩
        · exact ⟨ha, hpt_port S hS⟩
    · intro z hz
      refine ⟨φ z, ?_, fun p hp => (hφreach _ _ ((hFr' _ _).mp hp.2)).symm⟩
      cases z with
      | inr p => exact ⟨hz, Reachable.refl _⟩
      | inl v =>
        have hv : cell v = P := hz
        have hS : comp v ∈ Comps := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        refine ⟨hpt_port _ hS, (hFr' _ _).mpr ?_⟩
        refine (hIreach _ _ ((mem_comp _ _).mp (hax _ (hComp _ hS)).1)).trans (Adj.reachable ?_)
        rw [hGH, fromEdgeSet_adj]
        exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS), Sum.inl_ne_inr⟩

  have hc := pfCost_nonneg d K q hq
  have hc' := edgeCost_nonneg d K q hq
  refine (mP_le d K q cellNodes cell hF).trans ?_
  have h1 : pfWeight d K q F ≤ ∑ e ∈ H, pfCost d K q e := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => hc e)
    have := edgeSet_mono hFle (mem_edgeFinset.mp he)
    rw [hGH, edgeSet_fromEdgeSet] at this
    exact this.1
  have h2 : ∑ e ∈ H, pfCost d K q e ≤
      ∑ e ∈ I.image (Sym2.map Sum.inl), pfCost d K q e + ∑ e ∈ Comps.image att, pfCost d K q e := by
    have := Finset.sum_union_inter (s₁ := I.image (Sym2.map Sum.inl)) (s₂ := Comps.image att)
      (f := pfCost d K q)
    have h0 := Finset.sum_nonneg (fun e (_ : e ∈ I.image (Sym2.map Sum.inl) ∩ Comps.image att) => hc e)
    rw [hH]
    linarith
  have h3 : ∑ e ∈ I.image (Sym2.map Sum.inl), pfCost d K q e ≤ ∑ e ∈ I, DoublingMST.edgeCost d e := by
    refine (Finset.sum_image_le_of_nonneg (fun e _ => hc _)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun e _ => ?_)
    induction e with
    | _ u w => rfl
  set B := E.filter (fun e => (∃ z ∈ e, cell z = P) ∧ ¬ ∀ z ∈ e, cell z = P) with hB
  set out : Finset (Fin n) → Sym2 (Fin n) := fun S => s((ax S).1, (ax S).2) with hout_def
  have h4 : ∑ e ∈ Comps.image att, pfCost d K q e ≤ ∑ e ∈ B, DoublingMST.edgeCost d e := by
    refine (Finset.sum_image_le_of_nonneg (fun e _ => hc _)).trans ?_
    have hinj : Set.InjOn out Comps := by
      intro S hS T hT hST
      have hSa := hax S (hComp S hS)
      have hTa := hax T (hComp T hT)
      rcases Sym2.eq_iff.mp hST with ⟨h, -⟩ | ⟨h, -⟩
      · rw [← hcomp_a S hS, ← hcomp_a T hT, h]
      · exact absurd (h ▸ hSa.2.1) hTa.2.2.1
    calc ∑ S ∈ Comps, pfCost d K q (att S)
        ≤ ∑ S ∈ Comps, DoublingMST.edgeCost d (out S) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          have hSa := hax S (hComp S hS)
          show K.dist (q (ax S).1) (proj K cellNodes P (q (ax S).2)) ≤ _
          exact (dist_proj_le K q cellNodes hconn (hSa.2.1 ▸ hcell _)).trans
            (dist_le_edgeCost d K q hq _ _)
      _ = ∑ e ∈ Comps.image out, DoublingMST.edgeCost d e := (Finset.sum_image hinj).symm
      _ ≤ ∑ e ∈ B, DoublingMST.edgeCost d e := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => hc' e)
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
          have hSa := hax S (hComp S hS)
          rw [hB, Finset.mem_filter]
          exact ⟨hSa.2.2.2, ⟨_, Sym2.mem_mk_left _ _, hSa.2.1⟩,
            fun h => hSa.2.2.1 (h _ (Sym2.mem_mk_right _ _))⟩
  have h5 : ∑ e ∈ I, DoublingMST.edgeCost d e + ∑ e ∈ B, DoublingMST.edgeCost d e ≤
      ∑ e ∈ E.filter (fun e => ∃ z ∈ e, cell z = P), DoublingMST.edgeCost d e := by
    rw [← Finset.sum_union]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun e _ _ => hc' e)
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp he with h | h
      · rw [hI, Finset.mem_filter] at h
        exact ⟨h.1, ⟨_, Sym2.out_fst_mem e, h.2 _ (Sym2.out_fst_mem e)⟩⟩
      · rw [hB, Finset.mem_filter] at h
        exact ⟨h.1, h.2.1⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      rw [hI, Finset.mem_filter] at h1
      rw [hB, Finset.mem_filter] at h2
      exact h2.2.2 h1.2
  linarith

include hconn hedge hcell hq in

theorem sum_mP_le_two_mul {E : Finset (Sym2 (Fin n))}
    (hE : (DoublingMST.completeGraph n).SpanConnected E) (𝒮 : Finset ι)
    (h𝒮 : ∀ P ∈ 𝒮, ∃ v, cell v ≠ P) :
    ∑ P ∈ 𝒮, mP d K q cellNodes cell P ≤ 2 * ∑ e ∈ E, DoublingMST.edgeCost d e := by
  have hc' := edgeCost_nonneg d K q hq
  calc ∑ P ∈ 𝒮, mP d K q cellNodes cell P
      ≤ ∑ P ∈ 𝒮, ∑ e ∈ E.filter (fun e => ∃ z ∈ e, cell z = P), DoublingMST.edgeCost d e :=
        Finset.sum_le_sum (fun P hP =>
          mP_le_touch d K q cellNodes cell hconn hedge hcell hq hE (h𝒮 P hP))
    _ = ∑ e ∈ E, ∑ P ∈ 𝒮, if ∃ z ∈ e, cell z = P then DoublingMST.edgeCost d e else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [Finset.sum_filter]
    _ ≤ ∑ e ∈ E, 2 * DoublingMST.edgeCost d e := by
        refine Finset.sum_le_sum (fun e _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hc' e)
        induction e with
        | _ a b =>
          have hsub : 𝒮.filter (fun P => ∃ z ∈ s(a, b), cell z = P) ⊆ {cell a, cell b} := by
            intro P hP
            obtain ⟨z, hz, rfl⟩ := (Finset.mem_filter.mp hP).2
            rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * ∑ e ∈ E, DoublingMST.edgeCost d e := (Finset.mul_sum _ _ _).symm

include hconn hedge hcell hq in

theorem sum_mP_le_two_mul_MST {E : Finset (Sym2 (Fin n))} (hE : DoublingMST.IsMSTOf d Finset.univ E)
    (𝒮 : Finset ι) (h𝒮 : ∀ P ∈ 𝒮, ∃ v, cell v ≠ P) :
    ∑ P ∈ 𝒮, mP d K q cellNodes cell P ≤ 2 * DoublingMST.treeWeight d E :=
  sum_mP_le_two_mul d K q cellNodes cell hconn hedge hcell hq hE.1.1 𝒮 h𝒮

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

lemma anc_par (par : Fin n → Fin n) (u : Fin n) : Anc par u (par u) := ⟨1, rfl⟩

lemma anc_trans {par : Fin n → Fin n} {a b c : Fin n} (h1 : Anc par a b) (h2 : Anc par b c) :
    Anc par a c := by
  obtain ⟨i, rfl⟩ := h1
  obtain ⟨j, rfl⟩ := h2
  exact ⟨j + i, Function.iterate_add_apply _ _ _ _⟩

section Forest

variable (par : Fin n → Fin n) (rank : Fin n → ℕ) (R : Finset (Fin n))
  (hR : ∀ r ∈ R, par r = r) (hrank : ∀ v, v ∉ R → rank (par v) < rank v)
include hR

lemma Fsplit_up (S : Finset (Fin n)) {w x : Fin n} (hw : w ∈ Fsplit par R S)
    (hwx : Anc par w x) : x ∈ Fsplit par R S := by
  unfold Fsplit at hw ⊢
  rcases mem_union.1 hw with h | h
  · obtain ⟨k, rfl⟩ := hwx
    rw [Function.iterate_fixed (hR w h)]
    exact mem_union_left _ h
  · obtain ⟨y, hy, hyw⟩ := (mem_filter.1 h).2
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, y, hy, anc_trans hyw hwx⟩)

omit hR in
include hrank in
lemma reach_root : ∀ u, ∃ k, par^[k] u ∈ R := by
  intro u
  induction h : rank u using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    by_cases hu : u ∈ R
    · exact ⟨0, hu⟩
    · obtain ⟨k, hk⟩ := ih (rank (par u)) (h ▸ hrank u hu) (par u) rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

include hrank in
lemma top_exists (S : Finset (Fin n)) (u : Fin n) :
    ∃ j, par (par^[j] u) ∈ Fsplit par R S := by
  obtain ⟨k, hk⟩ := reach_root par rank R hrank u
  exact ⟨k, by rw [hR _ hk]; exact mem_union_left _ hk⟩

include hrank in
lemma top_spec (S : Finset (Fin n)) (u : Fin n) (hu : u ∉ Fsplit par R S) :
    Anc par u (top par (Fsplit par R S) u) ∧ top par (Fsplit par R S) u ∉ Fsplit par R S ∧
      par (top par (Fsplit par R S) u) ∈ Fsplit par R S := by
  have hex := top_exists par rank R hR hrank S u
  have ht : top par (Fsplit par R S) u = par^[Nat.find hex] u := by
    unfold top; rw [dif_pos hex]
  rw [ht]
  refine ⟨⟨_, rfl⟩, ?_, Nat.find_spec hex⟩
  rcases hm : Nat.find hex with _ | i
  · simpa using hu
  · have := Nat.find_min hex (show i < Nat.find hex by omega)
    rwa [Function.iterate_succ_apply']

lemma exit_unique (S : Finset (Fin n)) {u x y : Fin n} (hx : Anc par u x) (hy : Anc par u y)
    (hxF : x ∉ Fsplit par R S) (hyF : y ∉ Fsplit par R S)
    (hpx : par x ∈ Fsplit par R S) (hpy : par y ∈ Fsplit par R S) : x = y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rcases lt_trichotomy i j with h | h | h
  · exfalso; apply hyF
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine Fsplit_up par R hR S hpx ⟨d, ?_⟩
    rw [← Function.iterate_succ_apply' par i, ← Function.iterate_add_apply]
    congr 1; omega
  · rw [h]
  · exfalso; apply hxF
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine Fsplit_up par R hR S hpy ⟨d, ?_⟩
    rw [← Function.iterate_succ_apply' par j, ← Function.iterate_add_apply]
    congr 1; omega

include hrank in

lemma top_unique (S : Finset (Fin n)) {u x : Fin n} (hu : u ∉ Fsplit par R S)
    (hx : Anc par u x) (hxF : x ∉ Fsplit par R S) (hpx : par x ∈ Fsplit par R S) :
    x = top par (Fsplit par R S) u := by
  obtain ⟨h1, h2, h3⟩ := top_spec par rank R hR hrank S u hu
  exact exit_unique par R hR S hx h1 hxF h2 hpx h3

include hrank in

lemma no_sample_in_sub_top (S : Finset (Fin n)) {u : Fin n} (hu : u ∉ Fsplit par R S) :
    ∀ x ∈ S, x ∉ sub par (top par (Fsplit par R S) u) := by
  intro x hxS hx
  apply (top_spec par rank R hR hrank S u hu).2.1
  exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, x, hxS, (mem_filter.1 hx).2⟩)

lemma eqv_of_anc (S : Finset (Fin n)) :
    ∀ (k : ℕ) (w : Fin n), par^[k] w ∉ Fsplit par R S →
      Relation.EqvGen (FragRel par (Fsplit par R S)) w (par^[k] w) := by
  intro k
  induction k with
  | zero => intro w _; exact Relation.EqvGen.refl _
  | succ k ih =>
    intro w hw
    rw [Function.iterate_succ_apply] at hw ⊢
    have hpw : par w ∉ Fsplit par R S := fun h => hw (Fsplit_up par R hR S h ⟨k, rfl⟩)
    have hw0 : w ∉ Fsplit par R S := fun h => hpw (Fsplit_up par R hR S h (anc_par par w))
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨hw0, hpw, rfl⟩) (ih _ hw)

include hrank in

theorem frag_eq_sub_top (S : Finset (Fin n)) (u : Fin n) (hu : u ∉ Fsplit par R S) :
    frag par (Fsplit par R S) u = sub par (top par (Fsplit par R S) u) := by
  set F := Fsplit par R S with hF
  ext w
  simp only [frag, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    have key : ∀ a b, Relation.EqvGen (FragRel par F) a b →
        a = b ∨ (a ∉ F ∧ b ∉ F ∧ top par F a = top par F b) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨ha, hb, rfl⟩ := hab
        right
        refine ⟨ha, hb, ?_⟩
        obtain ⟨h1, h2, h3⟩ := top_spec par rank R hR hrank S (par a) hb
        exact (top_unique par rank R hR hrank S ha (anc_trans (anc_par par a) h1) h2 h3).symm
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with h | ⟨h1, h2, h3⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨h2, h1, h3.symm⟩
      | trans a b c _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨h1, h2, h3⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨h4, h5, h6⟩
          · exact Or.inr ⟨h1, h2, h3⟩
          · exact Or.inr ⟨h1, h5, h3.trans h6⟩
    rcases key u w h with rfl | ⟨_, hw, ht⟩
    · exact mem_filter.2 ⟨mem_univ _, (top_spec par rank R hR hrank S _ hu).1⟩
    · rw [ht]; exact mem_filter.2 ⟨mem_univ _, (top_spec par rank R hR hrank S w hw).1⟩
  · intro hw
    obtain ⟨h1, h2, _⟩ := top_spec par rank R hR hrank S u hu
    obtain ⟨k, hk⟩ := (mem_filter.1 hw).2
    obtain ⟨j, hj⟩ := h1
    have e1 := eqv_of_anc par R hR S k w (hk ▸ h2)
    have e2 := eqv_of_anc par R hR S j u (hj ▸ h2)
    rw [hk] at e1; rw [hj] at e2
    exact Relation.EqvGen.trans _ _ _ e2 (Relation.EqvGen.symm _ _ e1)

include hrank in

theorem fragments_small (S : Finset (Fin n)) (k : ℕ)
    (hhit : ∀ v, k ≤ (sub par v).card → ∃ x ∈ S, x ∈ sub par v) :
    ∀ u, u ∉ Fsplit par R S → (frag par (Fsplit par R S) u).card < k := by
  intro u hu
  rw [frag_eq_sub_top par rank R hR hrank S u hu]
  by_contra h
  obtain ⟨x, hxS, hx⟩ := hhit _ (not_lt.1 h)
  exact no_sample_in_sub_top par rank R hR hrank S hu x hxS hx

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

lemma avg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

lemma avg_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) : avg (fun ω => f ω - g ω) = avg f - avg g := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

lemma avg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma avg_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma avg_smul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) : avg (fun ω => c * f ω) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_sum {Ω : Type*} [Fintype Ω] {β : Type*} (s : Finset β) (f : β → Ω → ℝ) :
    avg (fun ω => ∑ b ∈ s, f b ω) = ∑ b ∈ s, avg (f b) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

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

lemma treeWeight_le_M : ∑ e ∈ I.E, DoublingMST.edgeCost I.d e ≤ I.M := by
  refine le_csInf ⟨_, I.E, I.hE.1, rfl⟩ ?_
  rintro w ⟨T', hT', rfl⟩
  exact I.hE.2.2 T' hT' (Finset.subset_univ _)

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

theorem exists_cmp {n : ℕ} (I : Inst n) (Co : Core I) : Nonempty (Cmp I Co) := by
  obtain ⟨w0, h0, h0w⟩ := lemma_4_3 I.d I.hd I.E I.hE
  obtain ⟨h1, -, h1w⟩ := lemma_5_2 I.d I.hd I.E I.hE w0 h0 Co.S Co.N Co.θ Co.hstop
  set w1 : Sym2 (Fin n) → ℝ := fun e => if e ∈ hull I.E (Co.S ∪ Co.N) \ hull I.E Co.S then 0 else w0 e
    with hw1
  have h1wT := h1w h0w
  have hβ : ∑ e ∈ I.E, (DoublingMST.edgeCost I.d e - w1 e) ≤ 4 * I.D + Co.θ := by
    rw [Finset.sum_sub_distrib]
    have := I.treeWeight_le_M
    simp only [Inst.D, Inst.M, Inst.Kv] at this ⊢
    linarith
  obtain ⟨Cs, wS, hG, hle, hS1, hS3, hhull, hSw, hdom, heq, hB, hT, hS⟩ :=
    lemma_5_5 I.d I.hd I.E I.hE Co.S Co.C Co.q Co.hq Co.hleaf 0 (by rw [Co.hCw]; simp)
      w1 h1 (4 * I.D + Co.θ) hβ
  refine ⟨{
      w0 := w0, h0 := h0, h0w := h0w, w1 := w1, h1def := rfl, h1 := h1, h1w := h1wT
      Cs := Cs, wS := wS, hCsG := hG, hCsle := hle, hS1 := hS1, hS3 := hS3, hShull := hhull
      hSw := hSw, hdomC := hdom, heqC := heq, hB := ?_, hT1S := ?_, hS := hS }⟩
  · simp only [Inst.D, Inst.M, Inst.Kv] at hB ⊢; linarith
  · simp only [Inst.D, Inst.M, Inst.Kv] at hT ⊢; linarith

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

lemma hconn' : ∀ P : Δ.Idx, (Co.C.G.induce (Δ.nodes P : Set (Fin Co.m))).Preconnected :=
  fun P => Δ.hconn P.1 P.2

lemma hedge' : ∀ a b, Co.C.G.Adj a b → ∃! P : Δ.Idx, a ∈ Δ.nodes P ∧ b ∈ Δ.nodes P := by
  intro a b hab
  obtain ⟨P, ⟨hP, ha, hb⟩, huniq⟩ := Δ.hedge a b hab
  refine ⟨⟨P, hP⟩, ⟨ha, hb⟩, fun R hR => Subtype.ext (huniq R.1 ⟨R.2, hR.1, hR.2⟩)⟩

lemma hcell' : ∀ v, Co.q v ∈ Δ.nodes (Δ.cell v) := fun v => (Δ.hcellOf v).2

lemma hcellEdge' : ∀ P : Δ.Idx, ∃ a b, Co.C.G.Adj a b ∧ a ∈ Δ.nodes P ∧ b ∈ Δ.nodes P :=
  fun P => Δ.hcellEdge P.1 P.2

lemma port_iff (P : Δ.Idx) (p : Fin Co.m) :
    Δ.Port P p ↔ (p ∈ P.1 ∧ ∃ R ∈ Δ.cells, R ≠ P.1 ∧ p ∈ R) := by
  constructor
  · rintro ⟨hp, R, hRP, hR⟩
    exact ⟨hp, R.1, R.2, fun h => hRP (Subtype.ext h), hR⟩
  · rintro ⟨hp, R, hR, hRP, hpR⟩
    exact ⟨hp, ⟨R, hR⟩, fun h => hRP (congrArg Subtype.val h), hpR⟩

lemma interval_of_not_buffer (P : Δ.Idx) (hP : P.1 ∉ Δ.buffer) :
    ∃ p₁ p₂, p₁ ≠ p₂ ∧ MTSPRCE.IsInterval Co.C Δ.nodes P p₁ p₂ ∧ Δ.Port P p₁ ∧ Δ.Port P p₂ ∧
      ∀ p, Δ.Port P p → p = p₁ ∨ p = p₂ := by
  obtain ⟨p₁, p₂, hne, hI, hports⟩ := Δ.hint P.1 P.2 hP
  refine ⟨p₁, p₂, hne, hI, ?_, ?_, fun p hp => (hports p).mp ((Δ.port_iff P p).mp hp)⟩
  · exact (Δ.port_iff P p₁).mpr ((hports p₁).mpr (Or.inl rfl))
  · exact (Δ.port_iff P p₂).mpr ((hports p₂).mpr (Or.inr rfl))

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

theorem KP_ge_wP {n : ℕ} {I : Inst n} {Co : Core I} (Δ : CellDec Co) (P : Δ.Idx) (hP : P.1 ∉ Δ.buffer)
    (KP : ℝ) (hKP : Δ.IsKPBound P KP) : Δ.wP P ≤ KP := by
  obtain ⟨p₁, p₂, -, hI, -⟩ := Δ.interval_of_not_buffer P hP
  have h := (MTSPRCE.interval_KP_ge I.d Co.C Co.q Δ.nodes Δ.cell P p₁ p₂ hI (Δ.hconn' P) Δ.hedge'
    Δ.hcell' (fun c hc => by obtain ⟨s, -, hs⟩ := Co.hleaf c hc; exact ⟨s, hs⟩) Co.hq).2 KP hKP
  rw [CellDec.wP, MTSPRCE.cellWeight_interval Co.C Δ.nodes hI]
  exact h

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

theorem isMatching_empty (H : SimpleGraph W) : IsMatching H ∅ := by
  simp [IsMatching]

variable [Fintype W] {H : SimpleGraph W}

theorem card_le_matchingNumber {M : Finset (Sym2 W)} (hM : IsMatching H M) :
    M.card ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ _, hM⟩)

theorem exists_matching_card (H : SimpleGraph W) :
    ∃ M, IsMatching H M ∧ M.card = matchingNumber H := by
  classical
  unfold matchingNumber
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Sym2 W))).filter (IsMatching H))
    ⟨∅, mem_filter.2 ⟨mem_univ _, isMatching_empty H⟩⟩ Finset.card
  exact ⟨M, (mem_filter.1 hM).2, h.symm⟩

theorem vcNumber_le {C : Finset W} (hC : IsVC H C) : vcNumber H ≤ C.card := by
  classical
  unfold vcNumber
  exact Nat.find_min' _ ⟨C, hC, rfl⟩

theorem exists_vc_card (H : SimpleGraph W) : ∃ C, IsVC H C ∧ C.card = vcNumber H := by
  classical
  unfold vcNumber
  exact Nat.find_spec (⟨_, univ, isVC_univ H, rfl⟩ : ∃ n, ∃ C : Finset W, IsVC H C ∧ C.card = n)

theorem card_le_sum_of_frac {M : Finset (Sym2 W)} (hM : IsMatching H M) (Y : W → ℝ)
    (hY0 : ∀ x, 0 ≤ Y x) (hY : ∀ x z, H.Adj x z → 1 ≤ Y x + Y z) :
    (M.card : ℝ) ≤ ∑ x, Y x := by
  classical
  let F : Sym2 W → Finset W := fun e => univ.filter (· ∈ e)
  have h1 : ∀ e ∈ M, (1 : ℝ) ≤ ∑ x ∈ F e, Y x := by
    intro e he
    have hE := hM.1 e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : H.Adj a b := hE
      have hne : a ≠ b := hab.ne
      have : F s(a, b) = {a, b} := by
        ext x; simp [F]
      rw [this, sum_pair hne]
      exact hY a b hab
  have hdisj : (M : Set (Sym2 W)).PairwiseDisjoint F := by
    intro e he f hf hef
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [F, mem_filter, mem_univ, true_and] at hx hx'
    exact hM.2 e he f hf hef x hx hx'
  calc (M.card : ℝ) = ∑ _e ∈ M, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ M, ∑ x ∈ F e, Y x := sum_le_sum h1
    _ = ∑ x ∈ M.biUnion F, Y x := (sum_biUnion hdisj).symm
    _ ≤ ∑ x, Y x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hY0 x)

theorem matching_le_vc {M : Finset (Sym2 W)} {C : Finset W} (hM : IsMatching H M)
    (hC : IsVC H C) : M.card ≤ C.card := by
  classical
  have := card_le_sum_of_frac hM (fun x => if x ∈ C then (1 : ℝ) else 0)
    (fun x => by split_ifs <;> norm_num)
    (fun x z hxz => by
      rcases hC x z hxz with h | h <;> simp only [h, if_true] <;> split_ifs <;> norm_num)
  rw [sum_boole] at this
  have hC' : (univ.filter (· ∈ C)) = C := by ext; simp
  rw [hC'] at this
  exact_mod_cast this

theorem matchingNumber_le_vcNumber (H : SimpleGraph W) : matchingNumber H ≤ vcNumber H := by
  obtain ⟨M, hM, hMc⟩ := exists_matching_card H
  obtain ⟨C, hC, hCc⟩ := exists_vc_card H
  rw [← hMc, ← hCc]
  exact matching_le_vc hM hC

end Matching

section Konig

variable {V : Type*} [Fintype V]

theorem konig (H : SimpleGraph (Bool × V))
    (hH : ∀ a u b v, H.Adj (a, u) (b, v) → a ≠ b) :
    vcNumber H = matchingNumber H := by
  classical
  let N : Finset V → Finset V := fun A =>
    univ.filter (fun v => ∃ u ∈ A, H.Adj (false, u) (true, v))
  obtain ⟨A, -, hA⟩ := Finset.exists_max_image (univ : Finset (Finset V))
    (fun B => (B.card : ℤ) - (N B).card) univ_nonempty
  have hN0 : N ∅ = ∅ := by ext; simp [N]
  have hk : (N A).card ≤ A.card := by
    have := hA ∅ (mem_univ _)
    simp only [hN0, card_empty, Nat.cast_zero, sub_zero] at this
    omega
  set k := A.card - (N A).card with hkdef

  have hvc : vcNumber H ≤ Fintype.card V - k := by
    let C : Finset (Bool × V) := Aᶜ.image (Prod.mk false) ∪ (N A).image (Prod.mk true)
    have hC : IsVC H C := by
      rintro ⟨a, u⟩ ⟨b, v⟩ huv
      have hab := hH a u b v huv
      cases a <;> cases b
      · exact absurd rfl hab
      · by_cases hu : u ∈ A
        · right; simp only [C, mem_union, mem_image]
          right; exact ⟨v, by simp [N]; exact ⟨u, hu, huv⟩, rfl⟩
        · left; simp only [C, mem_union, mem_image]
          left; exact ⟨u, by simpa using hu, rfl⟩
      · by_cases hv : v ∈ A
        · left; simp only [C, mem_union, mem_image]
          right; exact ⟨u, by simp [N]; exact ⟨v, hv, huv.symm⟩, rfl⟩
        · right; simp only [C, mem_union, mem_image]
          left; exact ⟨v, by simpa using hv, rfl⟩
      · exact absurd rfl hab
    have hcard : C.card ≤ Fintype.card V - A.card + (N A).card := by
      calc C.card ≤ (Aᶜ.image (Prod.mk false)).card + ((N A).image (Prod.mk true)).card :=
            card_union_le _ _
        _ ≤ Aᶜ.card + (N A).card := add_le_add card_image_le card_image_le
        _ = _ := by rw [card_compl]
    have := vcNumber_le hC
    have hAV : A.card ≤ Fintype.card V := card_le_univ A
    omega

  let t : V → Finset (V ⊕ Fin k) := fun u => (N {u}).disjSum univ
  have hall : ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨u0, hu0⟩
    · simp
    have hsub : (N s).disjSum (univ : Finset (Fin k)) ⊆ s.biUnion t := by
      intro x hx
      rcases x with v | j
      · rw [inl_mem_disjSum] at hx
        simp only [N, mem_filter, mem_univ, true_and] at hx
        obtain ⟨u, hu, huv⟩ := hx
        exact mem_biUnion.2 ⟨u, hu, by simp [t, N, huv]⟩
      · exact mem_biUnion.2 ⟨u0, hu0, by simp [t]⟩
    have h1 := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at h1
    have h2 : (s.card : ℤ) - (N s).card ≤ A.card - (N A).card := hA s (mem_univ _)
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let h : V → V := fun u => Sum.elim id (fun _ => u) (f u)
  let Q := univ.filter (fun u => (f u).isLeft = true)
  have hQ : ∀ u ∈ Q, f u = Sum.inl (h u) := by
    intro u hu
    simp only [Q, mem_filter, mem_univ, true_and] at hu
    simp only [h]
    rcases hfu : f u with v | j
    · rfl
    · rw [hfu] at hu; simp at hu
  have hQR : Fintype.card V - k ≤ Q.card := by
    have h1 : Q.card + (univ.filter (fun u => ¬ (f u).isLeft = true)).card = univ.card :=
      card_filter_add_card_filter_not (s := (univ : Finset V)) (fun u => (f u).isLeft = true)
    have h2 : (univ.filter (fun u => ¬ (f u).isLeft = true)).card ≤ k := by
      have := card_le_card_of_injOn (s := univ.filter (fun u => ¬ (f u).isLeft = true))
        (t := (univ : Finset (Fin k)).map Function.Embedding.inr) f
        (by
          intro u hu
          have hu : ¬ (f u).isLeft = true := by simpa using hu
          simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range,
            Function.Embedding.inr_apply]
          rcases hfu : f u with v | j
          · rw [hfu] at hu; simp at hu
          · exact ⟨j, rfl⟩)
        (hfinj.injOn)
      simpa using this
    rw [card_univ] at h1
    omega
  let M : Finset (Sym2 (Bool × V)) := Q.image (fun u => s((false, u), (true, h u)))
  have hMcard : M.card = Q.card := by
    apply card_image_of_injOn
    intro u _ u' _ huu
    simp only at huu
    rw [Sym2.eq_iff] at huu
    simp at huu
    exact huu.1
  have hM : IsMatching H M := by
    constructor
    · intro e he
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      have := hft u
      rw [hQ u hu] at this
      simp only [t, inl_mem_disjSum, N, mem_filter, mem_univ, true_and, mem_singleton,
        exists_eq_left] at this
      exact this
    · intro e he e' he' hne x hx hx'
      obtain ⟨u, hu, rfl⟩ := mem_image.1 he
      obtain ⟨u', hu', rfl⟩ := mem_image.1 he'
      have huu : u ≠ u' := by rintro rfl; exact hne rfl
      have hhu : h u ≠ h u' := by
        intro hh
        apply huu
        apply hfinj
        rw [hQ u hu, hQ u' hu', hh]
      rw [Sym2.mem_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h' | h' <;> simp_all
  have := card_le_matchingNumber hM
  have := matchingNumber_le_vcNumber H
  omega

theorem konig_doubleCover (G : SimpleGraph V) :
    vcNumber (doubleCover G) = matchingNumber (doubleCover G) :=
  konig _ (fun a u b v h => ((doubleCover_adj G a b u v).1 h).1)

end Konig

section FracVC

variable {V : Type*} [Fintype V]

theorem matchingNumber_le_two_mul_sum {G : SimpleGraph V} {y : V → ℝ} (hy : IsFracVC G y) :
    (matchingNumber (doubleCover G) : ℝ) ≤ 2 * ∑ v, y v := by
  obtain ⟨M, hM, hMc⟩ := exists_matching_card (doubleCover G)
  have := card_le_sum_of_frac hM (fun p => y p.2) (fun p => (hy.1 p.2).1)
    (fun p q hpq => hy.2 _ _ ((doubleCover_adj G _ _ _ _).1 hpq).2)
  rw [Fintype.sum_prod_type, Fintype.sum_bool, hMc] at this
  linarith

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

lemma card_le_matchingNumber' {H : SimpleGraph W} {M : Finset (Sym2 W)} (hM : IsMatching H M) :
    M.card ≤ matchingNumber H := by
  classical
  unfold matchingNumber
  exact Finset.le_sup (f := Finset.card) (by simp [hM])

lemma exists_max_matching (H : SimpleGraph W) : ∃ M, IsMatching H M ∧ M.card = matchingNumber H := by
  classical
  unfold matchingNumber
  obtain ⟨M, hM, hc⟩ := Finset.exists_mem_eq_sup
    ((univ : Finset (Finset (Sym2 W))).filter (IsMatching H)) ⟨∅, by simp [IsMatching]⟩ Finset.card
  exact ⟨M, (mem_filter.mp hM).2, hc.symm⟩

theorem matchingNumber_delVerts (H : SimpleGraph W) (R : Finset W) :
    matchingNumber H ≤ matchingNumber (delVerts H R) + R.card := by
  classical
  obtain ⟨M, hM, hc⟩ := exists_max_matching H

  set MR := M.filter (fun e => ∃ x ∈ R, x ∈ e)
  set M' := M.filter (fun e => ¬ ∃ x ∈ R, x ∈ e)
  have hsplit : M.card = MR.card + M'.card := by
    exact (Finset.card_filter_add_card_filter_not _).symm

  have hM' : IsMatching (delVerts H R) M' := by
    refine ⟨fun e he => ?_, fun e he f hf hef x hx => hM.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 hef x hx⟩
    have heM := (mem_filter.mp he).1
    have hnot := (mem_filter.mp he).2
    have hE := hM.1 e heM
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeSet] at hE ⊢
      refine ⟨hE, fun ha => hnot ⟨a, ha, Sym2.mem_mk_left a b⟩, fun hb => hnot ⟨b, hb, Sym2.mem_mk_right a b⟩⟩

  have hMR : MR.card ≤ R.card := by
    have : ∀ e ∈ MR, ∃ x ∈ R, x ∈ e := fun e he => (mem_filter.mp he).2
    choose g hgR hge using this
    let g' : MR → R := fun e => ⟨g e.1 e.2, hgR e.1 e.2⟩
    have hinj : Function.Injective g' := by
      intro e f hgf
      simp only [g', Subtype.mk.injEq] at hgf
      by_contra hne
      have hne' : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
      exact hM.2 e.1 (mem_filter.mp e.2).1 f.1 (mem_filter.mp f.2).1 hne' (g e.1 e.2) (hge e.1 e.2)
        (hgf ▸ hge f.1 f.2)
    simpa using Fintype.card_le_of_injective g' hinj
  have := card_le_matchingNumber' hM'
  omega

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

omit [Fintype W] [DecidableRel G.Adj] in
lemma inv_init : Inv G (init : PState W) := by simp [Inv, init]

lemma inv_step {s : PState W} (h : Inv G s) (u : W) : Inv G (step G s u) := by
  unfold step
  split_ifs with hu
  · exact h
  · obtain ⟨hX, hN⟩ := h
    refine ⟨?_, ?_⟩
    · show s.X ∪ insert u (nbr G u) = insert u s.I ∪ (s.NI ∪ (nbr G u \ s.X))
      rw [hX]; ext v; simp only [mem_union, mem_insert, mem_sdiff]; tauto
    · intro i hi v hv
      change i ∈ insert u s.I at hi
      change v ∈ s.NI ∪ (nbr G u \ s.X)
      rcases mem_insert.1 hi with rfl | hi
      · by_cases hvX : v ∈ s.X
        · rw [hX] at hvX
          rcases mem_union.1 hvX with hvI | hvN
          · exact absurd (hX ▸ mem_union_right _ (hN v hvI i hv.symm)) hu
          · exact mem_union_left _ hvN
        · exact mem_union_right _ (by simp [nbr, hv, hvX])
      · exact mem_union_left _ (hN i hi v hv)

lemma inv_runFrom : ∀ (T : ℕ) (s : PState W) (f : Fin T → W), Inv G s → Inv G (runFrom G T s f)
  | 0, _, _, h => h
  | T + 1, _, f, h => inv_runFrom T _ _ (inv_step G h (f 0))

lemma inv_run (T : ℕ) (f : Fin T → W) : Inv G (run G T f) :=
  inv_runFrom G T _ f (inv_init G)

omit [Fintype W] [DecidableRel G.Adj] in
lemma delVerts_eq_of_inv {s : PState W} (h : Inv G s) : delVerts G s.X = delVerts G s.NI := by
  ext x y
  show (G.Adj x y ∧ x ∉ s.X ∧ y ∉ s.X) ↔ (G.Adj x y ∧ x ∉ s.NI ∧ y ∉ s.NI)
  rw [h.1]
  constructor
  · rintro ⟨ha, hx, hy⟩
    exact ⟨ha, fun h' => hx (mem_union_right _ h'), fun h' => hy (mem_union_right _ h')⟩
  · rintro ⟨ha, hx, hy⟩
    refine ⟨ha, ?_, ?_⟩
    · simp only [mem_union, not_or]; exact ⟨fun hxI => hy (h.2 x hxI y ha), hx⟩
    · simp only [mem_union, not_or]; exact ⟨fun hyI => hx (h.2 y hyI x ha.symm), hy⟩

omit [DecidableRel G.Adj] in
theorem matchingNumber_le_peel {s : PState W} (h : Inv G s) :
    matchingNumber G ≤ matchingNumber (delVerts G s.X) + s.NI.card := by
  rw [delVerts_eq_of_inv G h]; exact matchingNumber_delVerts G s.NI

omit [DecidableRel G.Adj] in
theorem matchingNumber_peel_add_le {s : PState W} (h : Inv G s) {C : Finset W} (hC : IsVC G C) :
    matchingNumber (delVerts G s.X) + (s.NI ∩ C).card ≤ C.card := by
  obtain ⟨M, hM, hc⟩ := exists_max_matching (delVerts G s.X)
  have hVC : IsVC (delVerts G s.X) (C \ s.X) := by
    rintro x y ⟨ha, hx, hy⟩
    rcases hC x y ha with h' | h'
    · exact Or.inl (mem_sdiff.2 ⟨h', hx⟩)
    · exact Or.inr (mem_sdiff.2 ⟨h', hy⟩)
  have h1 := MTSPKV.matching_le_vc hM hVC
  have hsub : s.NI ∩ C ⊆ C ∩ s.X := fun v hv =>
    mem_inter.2 ⟨(mem_inter.1 hv).2, h.1 ▸ mem_union_right _ (mem_inter.1 hv).1⟩
  have h2 := card_sdiff_add_card_inter C s.X
  have h3 := card_le_card hsub
  omega

def sgn (C : Finset W) (v : W) : ℤ := if v ∈ C then 1 else -1

def phi (C : Finset W) (s : PState W) : ℤ := ∑ v ∈ s.NI, sgn C v

omit [Fintype W] in
lemma sum_sgn (S C : Finset W) : ∑ v ∈ S, sgn C v = ((S ∩ C).card : ℤ) - (S \ C).card := by
  rw [← sum_filter_add_sum_filter_not S (· ∈ C), filter_mem_eq_inter,
    show S.filter (fun v => v ∉ C) = S \ C from by ext; simp]
  have e1 : ∑ x ∈ S ∩ C, sgn C x = ∑ x ∈ S ∩ C, (1 : ℤ) :=
    sum_congr rfl fun v hv => if_pos (mem_inter.1 hv).2
  have e2 : ∑ x ∈ S \ C, sgn C x = ∑ x ∈ S \ C, (-1 : ℤ) :=
    sum_congr rfl fun v hv => if_neg (mem_sdiff.1 hv).2
  rw [e1, e2]
  simp; ring

lemma key_nonneg (X C : Finset W) (hC : IsVC G C) :
    0 ≤ ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v else 0) := by
  set S := ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v else 0) with hS
  have h1 : S = ∑ u, ∑ v, (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C u else 0) := by
    rw [hS, Finset.sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩, fun ⟨a, b, c⟩ => ⟨b, a, c.symm⟩⟩ rfl rfl
  have h2 : S + S = ∑ u, ∑ v,
      (if u ∉ X ∧ v ∉ X ∧ G.Adj u v then sgn C v + sgn C u else 0) := by
    nth_rewrite 2 [h1]
    rw [hS, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  have h3 : 0 ≤ S + S := by
    rw [h2]
    refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
    split_ifs with h
    · rcases hC u v h.2.2 with hu | hv
      · simp only [sgn, hu, if_true]; split_ifs <;> norm_num
      · simp only [sgn, hv, if_true]; split_ifs <;> norm_num
    · exact le_rfl
  linarith

lemma phi_step {s : PState W} (h : Inv G s) (C : Finset W) (u : W) :
    phi C (step G s u) =
      phi C s + ∑ v, (if u ∉ s.X ∧ v ∉ s.X ∧ G.Adj u v then sgn C v else 0) := by
  unfold step
  split_ifs with hu
  · simp [hu]
  · show ∑ v ∈ s.NI ∪ (nbr G u \ s.X), sgn C v = _
    rw [sum_union]
    · rw [phi, ← sum_filter]
      congr 2
      ext v; simp [nbr, hu, and_comm]
    · rw [disjoint_left]
      intro v hv hv'
      exact (mem_sdiff.1 hv').2 (h.1 ▸ mem_union_right _ hv)

lemma sum_phi_step {s : PState W} (h : Inv G s) {C : Finset W} (hC : IsVC G C) :
    (Fintype.card W : ℤ) * phi C s ≤ ∑ u, phi C (step G s u) := by
  rw [sum_congr rfl (fun u _ => phi_step G h C u), sum_add_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have := key_nonneg G s.X C hC
  linarith

omit [DecidableEq W] in
lemma sum_fin_succ {β : Type*} [AddCommMonoid β] (T : ℕ) (g : (Fin (T + 1) → W) → β) :
    ∑ f, g f = ∑ u, ∑ f' : Fin T → W, g (Fin.cons u f') := by
  rw [← Fintype.sum_prod_type' (f := fun u f' => g (Fin.cons u f'))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => W)) _ _ (fun _ => rfl)).symm

lemma sum_phi_runFrom {C : Finset W} (hC : IsVC G C) : ∀ (T : ℕ) (s : PState W), Inv G s →
    (Fintype.card W : ℤ) ^ T * phi C s ≤ ∑ f : Fin T → W, phi C (runFrom G T s f)
  | 0, s, _ => by simp [runFrom]
  | T + 1, s, h => by
    rw [sum_fin_succ]
    simp only [runFrom, Fin.cons_zero, Fin.tail_cons]
    calc (Fintype.card W : ℤ) ^ (T + 1) * phi C s
        = (Fintype.card W : ℤ) ^ T * ((Fintype.card W : ℤ) * phi C s) := by ring
      _ ≤ (Fintype.card W : ℤ) ^ T * ∑ u, phi C (step G s u) :=
          mul_le_mul_of_nonneg_left (sum_phi_step G h hC) (by positivity)
      _ = ∑ u, (Fintype.card W : ℤ) ^ T * phi C (step G s u) := by rw [mul_sum]
      _ ≤ _ := sum_le_sum fun u _ => sum_phi_runFrom hC T _ (inv_step G h u)

theorem part3 (T : ℕ) {C : Finset W} (hC : IsVC G C) :
    ∑ f : Fin T → W, ((run G T f).NI \ C).card ≤ ∑ f : Fin T → W, ((run G T f).NI ∩ C).card := by
  have h := sum_phi_runFrom G hC T init (inv_init G)
  have h0 : phi C (init : PState W) = 0 := by simp [phi, init]
  rw [h0, mul_zero] at h
  simp only [run, phi, sum_sgn, sum_sub_distrib] at h ⊢
  have h' : ((∑ f : Fin T → W, ((runFrom G T init f).NI \ C).card : ℕ) : ℤ) ≤
      ((∑ f : Fin T → W, ((runFrom G T init f).NI ∩ C).card : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast h'

omit [DecidableEq W] in
lemma card_tuples (T : ℕ) : Fintype.card (Fin T → W) = Fintype.card W ^ T := by
  simp

theorem part4_upper_vc (T : ℕ) {C : Finset W} (hC : IsVC G C) :
    ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)) ≤
      Fintype.card W ^ T * (2 * C.card) := by
  have hpt : ∀ f : Fin T → W,
      (run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)
        + ((run G T f).NI ∩ C).card ≤ 2 * C.card + ((run G T f).NI \ C).card := by
    intro f
    have h1 := matchingNumber_peel_add_le G (inv_run G T f) hC
    have h2 := card_inter_add_card_sdiff (run G T f).NI C
    omega
  have hsum := sum_le_sum (fun f (_ : f ∈ (univ : Finset (Fin T → W))) => hpt f)
  have e1 : ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X)
        + ((run G T f).NI ∩ C).card) =
      ∑ f : Fin T → W, ((run G T f).NI.card + 2 * matchingNumber (delVerts G (run G T f).X))
        + ∑ f : Fin T → W, ((run G T f).NI ∩ C).card := sum_add_distrib
  have e2 : ∑ f : Fin T → W, (2 * C.card + ((run G T f).NI \ C).card) =
      Fintype.card W ^ T * (2 * C.card) + ∑ f : Fin T → W, ((run G T f).NI \ C).card := by
    rw [sum_add_distrib, sum_const, card_univ, card_tuples, smul_eq_mul]
  have h3 := part3 G T hC
  omega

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

lemma ofWalk_edges {G : SimpleGraph (Fin n)} {u v : Fin n} (p : G.Walk u v) :
    (ofWalk p).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [ofWalk, Graph.Walk.edges, SimpleGraph.Walk.edges_cons, ih]

lemma ofWalk_support {G : SimpleGraph (Fin n)} {u v : Fin n} (p : G.Walk u v) :
    (ofWalk p).support = p.support := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [ofWalk, Graph.Walk.support, SimpleGraph.Walk.support_cons, ih]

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

lemma toWalk_edges (G : SimpleGraph (Fin n)) {u v : Fin n}
    (p : (DoublingMST.completeGraph n).Walk u v) (hp : ∀ e ∈ p.edges, e ∈ G.edgeSet) :
    (toWalk G p hp).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
    have h' : e = _ := h
    rw [toWalk, SimpleGraph.Walk.edges_cons, Graph.Walk.edges, ih, h']

lemma toWalk_support (G : SimpleGraph (Fin n)) {u v : Fin n}
    (p : (DoublingMST.completeGraph n).Walk u v) (hp : ∀ e ∈ p.edges, e ∈ G.edgeSet) :
    (toWalk G p hp).support = p.support := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
    rw [toWalk, SimpleGraph.Walk.support_cons, Graph.Walk.support, ih]

lemma tail_nodup_of_dropLast_nodup {α : Type*} (v : α) (t : List α) (ht : t ≠ [])
    (hlast : t.getLast ht = v) (h : (v :: t).dropLast.Nodup) : t.Nodup := by
  rw [List.dropLast_cons_of_ne_nil ht] at h
  have ht' : t = t.dropLast ++ [v] := by
    conv_lhs => rw [← List.dropLast_append_getLast ht]
    rw [hlast]
  rw [ht']
  exact (List.perm_append_singleton v t.dropLast).nodup_iff.mpr h

lemma mem_of_mem_edgeSet {F : Finset (Sym2 (Fin n))} {e : Sym2 (Fin n)}
    (h : e ∈ (gr F).edgeSet) : e ∈ F := by
  rw [SimpleGraph.edgeSet_fromEdgeSet] at h
  exact h.1

lemma reachIn_iff {F : Finset (Sym2 (Fin n))} {u v : Fin n} :
    reachIn F u v ↔ (gr F).Reachable u v := by
  constructor
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c e h p ih =>
      have h' : e = s(a, b) := h
      have heF : e ∈ F := hp e (by simp [Graph.Walk.edges])
      have hrest := ih (fun e' he' => hp e' (by simp [Graph.Walk.edges, he']))
      by_cases hab : a = b
      · subst hab; exact hrest
      · refine SimpleGraph.Reachable.trans ?_ hrest
        apply SimpleGraph.Adj.reachable
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨by rw [← h']; exact heF, hab⟩
  · rintro ⟨q⟩
    refine ⟨ofWalk q, fun e he => ?_⟩
    rw [ofWalk_edges] at he
    exact mem_of_mem_edgeSet (q.edges_subset_edgeSet he)

lemma gr_mono {F1 F2 : Finset (Sym2 (Fin n))} (h : F1 ⊆ F2) : gr F1 ≤ gr F2 :=
  SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h)

lemma gr_insert (F : Finset (Sym2 (Fin n))) (a b : Fin n) :
    gr (insert s(a, b) F) = gr F ⊔ SimpleGraph.edge a b := by
  ext x y
  simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Sym2.eq_iff]
  tauto

lemma not_isDiag_of_isForest {T : Finset (Sym2 (Fin n))}
    (hT : (DoublingMST.completeGraph n).IsForest T) {e : Sym2 (Fin n)} (he : e ∈ T) :
    ¬ e.IsDiag := by
  intro hdiag
  induction e with
  | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hdiag
    subst hdiag
    apply hT
    refine ⟨a, Graph.Walk.cons s(a, a) rfl (Graph.Walk.nil a), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [Graph.Walk.edges]
      · simp [Graph.Walk.support]
      · simp [Graph.Walk.edges]
    · intro e he
      simp [Graph.Walk.edges] at he
      rw [he]; exact he ▸ ‹s(a, a) ∈ T›

lemma isAcyclic_of_isForest {F : Finset (Sym2 (Fin n))}
    (hF : (DoublingMST.completeGraph n).IsForest F) : (gr F).IsAcyclic := by
  intro v c hc
  apply hF
  refine ⟨v, ofWalk c, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ofWalk_edges]; exact hc.edges_nodup
  · rw [ofWalk_support]; exact hc.nodup_dropLast_support
  · rw [ofWalk_edges, SimpleGraph.Walk.length_edges]
    have := hc.three_le_length
    omega
  · intro e he
    rw [ofWalk_edges] at he
    exact mem_of_mem_edgeSet (c.edges_subset_edgeSet he)

lemma isForest_of_isAcyclic {F : Finset (Sym2 (Fin n))} (hdiag : ∀ e ∈ F, ¬ e.IsDiag)
    (hac : (gr F).IsAcyclic) : (DoublingMST.completeGraph n).IsForest F := by
  rintro ⟨v, p, hcirc, hsub⟩
  have hp : ∀ e ∈ p.edges, e ∈ (gr F).edgeSet := fun e he => by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨hsub e he, hdiag e (hsub e he)⟩
  obtain ⟨q, hqe, hqs⟩ : ∃ q : (gr F).Walk v v, q.edges = p.edges ∧ q.support = p.support :=
    ⟨toWalk _ p hp, toWalk_edges _ p hp, toWalk_support _ p hp⟩
  apply hac q
  rw [SimpleGraph.Walk.isCycle_def]
  obtain ⟨hnd, hdl, hlen⟩ := hcirc
  have hlen' : 1 ≤ q.length := by rw [← SimpleGraph.Walk.length_edges, hqe]; exact hlen
  have hne : q ≠ SimpleGraph.Walk.nil := by
    intro h
    rw [h] at hlen'
    simp at hlen'
  refine ⟨?_, hne, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, hqe]; exact hnd
  · have hsupp : q.support = v :: q.support.tail := (q.cons_tail_support).symm
    have htne : q.support.tail ≠ [] := by
      intro h
      have hl := q.length_support
      rw [hsupp, h] at hl
      simp only [List.length_cons, List.length_nil] at hl
      omega
    have hgl : ∀ (L : List (Fin n)) (hL : L ≠ []) (ht : L.tail ≠ []),
        L.getLast hL = L.tail.getLast ht := by
      intro L hL ht
      cases L with
      | nil => exact absurd rfl hL
      | cons a t => exact List.getLast_cons ht
    apply tail_nodup_of_dropLast_nodup v q.support.tail htne
    · rw [← hgl q.support (by simp) htne]
      exact q.getLast_support
    · rw [← hsupp, hqs]; exact hdl

lemma not_reach_erase {F : Finset (Sym2 (Fin n))}
    (hF : (DoublingMST.completeGraph n).IsForest F) {a b : Fin n} (he : s(a, b) ∈ F) :
    ¬ (gr (F.erase s(a, b))).Reachable a b := by
  have hac := isAcyclic_of_isForest hF
  have hab : a ≠ b := fun h => not_isDiag_of_isForest hF he (by simp [h])
  have hadj : (gr F).Adj a b := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hab⟩
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hac hadj
  rw [SimpleGraph.isBridge_iff] at hbr
  have : gr (F.erase s(a, b)) = (gr F).deleteEdges {s(a, b)} := by
    ext x y
    simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.deleteEdges_adj, Finset.coe_erase,
      Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    tauto
  rw [this]; exact hbr

lemma reach_split {F1 F2 : Finset (Sym2 (Fin n))} {a b : Fin n}
    (hsub : ∀ e ∈ F2, e ∈ F1 ∨ e = s(a, b)) {x t : Fin n} (h : (gr F2).Reachable x t) :
    (gr F1).Reachable x t ∨ ((gr F1).Reachable x a ∧ (gr F1).Reachable b t) ∨
      ((gr F1).Reachable x b ∧ (gr F1).Reachable a t) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons x y t hxy p ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hsub _ hxy.1 with h1 | h1
    · have hr : (gr F1).Reachable x y :=
        SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨h1, hxy.2⟩)
      rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl (hr.trans h)
      · exact Or.inr (Or.inl ⟨hr.trans h2, h3⟩)
      · exact Or.inr (Or.inr ⟨hr.trans h2, h3⟩)
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h⟩)
        · exact Or.inl (h2.symm.trans h3)
        · exact Or.inl h3
      · rcases ih with h | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h⟩)
        · exact Or.inl h3
        · exact Or.inl (h2.symm.trans h3)

section Roots
variable {R : Finset (Fin n)} {F : Finset (Sym2 (Fin n))}

lemma exists_root (hF : IsRootedSpanningForest R F) (v : Fin n) :
    ∃ r ∈ R, (gr F).Reachable v r := by
  obtain ⟨r, ⟨hr, h⟩, _⟩ := hF.2 v
  exact ⟨r, hr, reachIn_iff.mp h⟩

lemma root_unique (hF : IsRootedSpanningForest R F) {v r1 r2 : Fin n} (h1 : r1 ∈ R)
    (h1' : (gr F).Reachable v r1) (h2 : r2 ∈ R) (h2' : (gr F).Reachable v r2) : r1 = r2 :=
  (hF.2 v).unique ⟨h1, reachIn_iff.mpr h1'⟩ ⟨h2, reachIn_iff.mpr h2'⟩

lemma split_erase (a b : Fin n) : ∀ e ∈ F, e ∈ F.erase s(a, b) ∨ e = s(a, b) := by
  intro e he
  by_cases h : e = s(a, b)
  · exact Or.inr h
  · exact Or.inl (Finset.mem_erase.mpr ⟨h, he⟩)

lemma rootless_or (hF : IsRootedSpanningForest R F) {a b : Fin n} (he : s(a, b) ∈ F) :
    (∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable a r) ∨
      (∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable b r) := by
  by_contra h
  push Not at h
  obtain ⟨⟨r1, hr1, h1⟩, ⟨r2, hr2, h2⟩⟩ := h
  have hsub := gr_mono (Finset.erase_subset s(a, b) F)
  have hab : a ≠ b := fun h => not_isDiag_of_isForest hF.1 he (by simp [h])
  have hadj : (gr F).Reachable a b :=
    SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hab⟩)
  have : r1 = r2 := root_unique hF hr1 (h1.mono hsub) hr2 (hadj.trans (h2.mono hsub))
  subst this
  exact not_reach_erase hF.1 he (h1.trans h2.symm)

lemma rootless_conn (hF : IsRootedSpanningForest R F) {a b : Fin n} (he : s(a, b) ∈ F)
    {v w : Fin n} (hv : ∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable v r)
    (hw : ∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable w r) :
    (gr (F.erase s(a, b))).Reachable v w := by
  have key : ∀ x, (∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable x r) →
      ((gr (F.erase s(a, b))).Reachable x a ∧ ∃ r ∈ R, (gr (F.erase s(a, b))).Reachable b r) ∨
      ((gr (F.erase s(a, b))).Reachable x b ∧ ∃ r ∈ R, (gr (F.erase s(a, b))).Reachable a r) := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := exists_root hF x
    rcases reach_split (split_erase a b) hxr with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h (hx r hr)
    · exact Or.inl ⟨h1, r, hr, h2⟩
    · exact Or.inr ⟨h1, r, hr, h2⟩
  have hboth : ¬ ((∃ r ∈ R, (gr (F.erase s(a, b))).Reachable b r) ∧
      ∃ r ∈ R, (gr (F.erase s(a, b))).Reachable a r) := by
    rintro ⟨⟨r1, hr1, h1⟩, ⟨r2, hr2, h2⟩⟩
    rcases rootless_or hF he with h | h
    · exact h r2 hr2 h2
    · exact h r1 hr1 h1
  rcases key v hv with ⟨hva, hb⟩ | ⟨hvb, ha⟩ <;>
    rcases key w hw with ⟨hwa, hb'⟩ | ⟨hwb, ha'⟩
  · exact hva.trans hwa.symm
  · exact absurd ⟨hb, ha'⟩ hboth
  · exact absurd ⟨hb', ha⟩ hboth
  · exact hvb.trans hwb.symm

lemma exchange (hF : IsRootedSpanningForest R F) {a b : Fin n} (he : s(a, b) ∈ F)
    {w y : Fin n} (hw : ∀ r ∈ R, ¬ (gr (F.erase s(a, b))).Reachable w r)
    (hwy : ¬ (gr (F.erase s(a, b))).Reachable w y) :
    IsRootedSpanningForest R (insert s(w, y) (F.erase s(a, b))) := by
  set H := gr (F.erase s(a, b)) with hH
  have hHF : H ≤ gr F := gr_mono (Finset.erase_subset _ _)
  have hHF' : H ≤ gr (insert s(w, y) (F.erase s(a, b))) := gr_mono (Finset.subset_insert _ _)
  have hwy' : w ≠ y := fun h => hwy (h ▸ SimpleGraph.Reachable.refl _)
  have hadj : (gr (insert s(w, y) (F.erase s(a, b)))).Adj w y := by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by simp, hwy'⟩

  have hy : ∃ r ∈ R, H.Reachable y r := by
    by_contra h
    push Not at h
    exact hwy (rootless_conn hF he hw h)
  obtain ⟨ry, hry, hyr⟩ := hy
  refine ⟨?_, fun v => ?_⟩
  · apply isForest_of_isAcyclic
    · intro e' he'
      rcases Finset.mem_insert.mp he' with h | h
      · rw [h, Sym2.mk_isDiag_iff]; exact hwy'
      · exact not_isDiag_of_isForest hF.1 (Finset.mem_of_mem_erase h)
    · rw [gr_insert]
      exact ((isAcyclic_of_isForest hF.1).anti hHF).sup_edge_of_not_reachable hwy
  · set F' := insert s(w, y) (F.erase s(a, b)) with hF'
    have hsplit : ∀ r ∈ R, reachIn F' v r →
        H.Reachable v r ∨ (H.Reachable v w ∧ H.Reachable y r) := by
      intro r hr h
      have hsub : ∀ e ∈ F', e ∈ F.erase s(a, b) ∨ e = s(w, y) := by
        intro e he'
        rcases Finset.mem_insert.mp he' with h | h
        · exact Or.inr h
        · exact Or.inl h
      rcases reach_split hsub (reachIn_iff.mp h) with h | h | ⟨_, h2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h2 (hw r hr)
    have huniq : ∀ r1 r2, r1 ∈ R → reachIn F' v r1 → r2 ∈ R → reachIn F' v r2 → r1 = r2 := by
      intro r1 r2 hr1 h1 hr2 h2
      rcases hsplit r1 hr1 h1 with h1 | ⟨h1w, h1y⟩ <;>
        rcases hsplit r2 hr2 h2 with h2 | ⟨h2w, h2y⟩
      · exact root_unique hF hr1 (h1.mono hHF) hr2 (h2.mono hHF)
      · exact absurd (h2w.symm.trans h1) (hw r1 hr1)
      · exact absurd (h1w.symm.trans h2) (hw r2 hr2)
      · exact root_unique hF hr1 (h1y.mono hHF) hr2 (h2y.mono hHF)
    have hex : ∃ r, r ∈ R ∧ reachIn F' v r := by
      obtain ⟨rv, hrv, hvr⟩ := exists_root hF v
      by_cases hH' : H.Reachable v rv
      · exact ⟨rv, hrv, reachIn_iff.mpr (hH'.mono hHF')⟩
      · have hvroot : ∀ r ∈ R, ¬ H.Reachable v r := by
          intro r hr hvr'
          have := root_unique hF hr (hvr'.mono hHF) hrv hvr
          subst this; exact hH' hvr'
        exact ⟨ry, hry, reachIn_iff.mpr (((rootless_conn hF he hvroot hw).mono hHF').trans
          (hadj.reachable.trans (hyr.mono hHF')))⟩
    obtain ⟨r, hr, hvr⟩ := hex
    exact ⟨r, ⟨hr, hvr⟩, fun r' ⟨hr', h'⟩ => huniq _ _ hr' h' hr hvr⟩

end Roots

lemma merge {Q : Finset (Fin n)} {F : Finset (Sym2 (Fin n))} (hF : IsRootedSpanningForest Q F)
    {v r0 : Fin n} (hv : v ∈ Q) (hr : r0 ∈ Q) (hne : v ≠ r0) :
    IsRootedSpanningForest (Q.erase v) (insert s(r0, v) F) := by
  have hsub : F ⊆ insert s(r0, v) F := Finset.subset_insert _ _
  have hnr : ¬ (gr F).Reachable r0 v := fun h =>
    hne (root_unique hF hr (SimpleGraph.Reachable.refl _) hv h).symm
  have hadj : (gr (insert s(r0, v) F)).Adj v r0 := by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by simp [Sym2.eq_swap], hne⟩
  refine ⟨?_, fun x => ?_⟩
  · apply isForest_of_isAcyclic
    · intro e he
      rcases Finset.mem_insert.mp he with h | h
      · rw [h, Sym2.mk_isDiag_iff]; exact fun h' => hne h'.symm
      · exact not_isDiag_of_isForest hF.1 h
    · rw [gr_insert]
      exact (isAcyclic_of_isForest hF.1).sup_edge_of_not_reachable hnr
  · have hsplit : ∀ t ∈ Q.erase v, reachIn (insert s(r0, v) F) x t →
        (gr F).Reachable x t ∨ ((gr F).Reachable x v ∧ t = r0) := by
      intro t ht h
      have hsub' : ∀ e ∈ insert s(r0, v) F, e ∈ F ∨ e = s(r0, v) := by
        intro e he
        rcases Finset.mem_insert.mp he with h | h
        · exact Or.inr h
        · exact Or.inl h
      obtain ⟨htv, htQ⟩ := Finset.mem_erase.mp ht
      rcases reach_split hsub' (reachIn_iff.mp h) with h | ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h
      · exact absurd (root_unique hF hv (SimpleGraph.Reachable.refl _) htQ h2).symm htv
      · exact Or.inr ⟨h1, (root_unique hF hr (SimpleGraph.Reachable.refl _) htQ h2).symm⟩
    have huniq : ∀ t1 t2, t1 ∈ Q.erase v → reachIn (insert s(r0, v) F) x t1 →
        t2 ∈ Q.erase v → reachIn (insert s(r0, v) F) x t2 → t1 = t2 := by
      intro t1 t2 ht1 h1 ht2 h2
      have ht1' := Finset.mem_erase.mp ht1
      have ht2' := Finset.mem_erase.mp ht2
      rcases hsplit t1 ht1 h1 with g1 | ⟨g1v, e1⟩ <;>
        rcases hsplit t2 ht2 h2 with g2 | ⟨g2v, e2⟩
      · exact root_unique hF ht1'.2 g1 ht2'.2 g2
      · exact absurd (root_unique hF ht1'.2 g1 hv g2v) ht1'.1
      · exact absurd (root_unique hF ht2'.2 g2 hv g1v) ht2'.1
      · rw [e1, e2]
    have hex : ∃ t, t ∈ Q.erase v ∧ reachIn (insert s(r0, v) F) x t := by
      obtain ⟨t, ht, hxt⟩ := exists_root hF x
      by_cases htv : t = v
      · subst htv
        exact ⟨r0, Finset.mem_erase.mpr ⟨hne.symm, hr⟩,
          reachIn_iff.mpr ((hxt.mono (gr_mono hsub)).trans hadj.reachable)⟩
      · exact ⟨t, Finset.mem_erase.mpr ⟨htv, ht⟩, reachIn_iff.mpr (hxt.mono (gr_mono hsub))⟩
    obtain ⟨t, ht, hxt⟩ := hex
    exact ⟨t, ⟨ht, hxt⟩, fun t' ⟨ht', h'⟩ => huniq _ _ ht' h' ht hxt⟩

lemma isRootedSpanningForest_empty : IsRootedSpanningForest (univ : Finset (Fin n)) ∅ := by
  refine ⟨?_, fun v => ⟨v, ⟨mem_univ _, reachIn_iff.mpr (SimpleGraph.Reachable.refl _)⟩, ?_⟩⟩
  · rintro ⟨v, p, ⟨_, _, hlen⟩, hsub⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hlen
    simpa using hsub e he
  · rintro r ⟨_, h⟩
    rw [reachIn_iff, gr, Finset.coe_empty, SimpleGraph.fromEdgeSet_empty,
      SimpleGraph.reachable_bot] at h
    exact h.symm

lemma exists_rootedSpanningForest {R : Finset (Fin n)} (hR : R.Nonempty) :
    ∃ F, IsRootedSpanningForest R F := by
  classical
  obtain ⟨r0, hr0⟩ := hR
  have key : ∀ S : Finset (Fin n), S ⊆ Rᶜ → ∃ F, IsRootedSpanningForest Sᶜ F := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨∅, by simpa using isRootedSpanningForest_empty⟩
    | @insert v S hvS ih =>
      intro hsub
      obtain ⟨F, hF⟩ := ih (subset_trans (subset_insert _ _) hsub)
      have hvR : v ∉ R := by simpa using hsub (mem_insert_self v S)
      have hr0S : r0 ∈ Sᶜ := by
        rw [mem_compl]; intro h
        exact (mem_compl.mp (hsub (mem_insert_of_mem h))) hr0
      have hne : v ≠ r0 := fun h => hvR (h ▸ hr0)
      have := merge hF (v := v) (r0 := r0) (by simpa using hvS) hr0S hne
      rw [show Sᶜ.erase v = (insert v S)ᶜ by ext x; simp] at this
      exact ⟨_, this⟩
  simpa using key Rᶜ subset_rfl

theorem exists_rootedMSF (d : Fin n → Fin n → ℝ) {R : Finset (Fin n)} (hR : R.Nonempty) :
    ∃ F, IsRootedMSF d R F := by
  classical
  set S := (univ : Finset (Finset (Sym2 (Fin n)))).filter (fun F => IsRootedSpanningForest R F)
  obtain ⟨F0, hF0⟩ := exists_rootedSpanningForest hR
  obtain ⟨F, hF, hmin⟩ :=
    Finset.exists_min_image S (DoublingMST.treeWeight d) ⟨F0, by simp [S, hF0]⟩
  exact ⟨F, by simpa [S] using hF, fun F' hF' => hmin F' (by simp [S, hF'])⟩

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

lemma key_injective (hc : Function.Injective c) (d : Fin n → Fin n → ℝ) :
    Function.Injective (key c d) := by
  intro a b h
  have := congrArg (fun p => (ofLex p).2) h
  exact hc this

lemma key_lt_of_le_of_ne (hc : Function.Injective c) {d : Fin n → Fin n → ℝ} {e f : Sym2 (Fin n)}
    (h : key c d e ≤ key c d f) (hne : e ≠ f) : key c d e < key c d f :=
  lt_of_le_of_ne h (fun h' => hne (key_injective hc d h'))

lemma edgeCost_le_of_key_lt {d : Fin n → Fin n → ℝ} {e f : Sym2 (Fin n)}
    (h : key c d e < key c d f) : DoublingMST.edgeCost d e ≤ DoublingMST.edgeCost d f := by
  unfold key at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le
end

noncomputable def below (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (e : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  by classical exact univ.filter fun f => key c d f < key c d e

lemma mem_below {c : Sym2 (Fin n) → ℕ} {d : Fin n → Fin n → ℝ} {e f : Sym2 (Fin n)} :
    f ∈ below c d e ↔ key c d f < key c d e := by
  unfold below; simp

def conn (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x y : Fin n) : Prop :=
  (gr (S ∪ R.sym2)).Reachable x y

def rooted (R : Finset (Fin n)) (S : Finset (Sym2 (Fin n))) (x : Fin n) : Prop :=
  ∃ r ∈ R, (gr S).Reachable x r

lemma conn_symm {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : conn R S x y) : conn R S y x := SimpleGraph.Reachable.symm h

lemma conn_mono {R : Finset (Fin n)} {S T : Finset (Sym2 (Fin n))} (hST : S ⊆ T) {x y : Fin n}
    (h : conn R S x y) : conn R T x y :=
  h.mono (gr_mono (Finset.union_subset_union hST subset_rfl))

lemma conn_of_mem {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : s(x, y) ∈ S) : conn R S x y := by
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by simp [h], hxy⟩)

lemma conn_of_mem_R {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (hx : x ∈ R) (hy : y ∈ R) : conn R S x y := by
  by_cases hxy : x = y
  · subst hxy; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (by
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, hxy⟩
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_sym2_iff]
      right; intro a ha
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption)

lemma conn_split {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : conn R S x y) : (gr S).Reachable x y ∨ (rooted R S x ∧ rooted R S y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons x z y hxz p ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hxz
    obtain ⟨hmem, hne⟩ := hxz
    rw [Finset.coe_union, Set.mem_union] at hmem
    rcases hmem with hS | hR
    · have hr : (gr S).Reachable x z :=
        SimpleGraph.Adj.reachable (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hS, hne⟩)
      rcases ih with h | ⟨⟨r, hr', h1⟩, h2⟩
      · exact Or.inl (hr.trans h)
      · exact Or.inr ⟨⟨r, hr', hr.trans h1⟩, h2⟩
    · rw [Finset.mem_coe, Finset.mem_sym2_iff] at hR
      have hx : x ∈ R := hR x (Sym2.mem_mk_left _ _)
      have hz : z ∈ R := hR z (Sym2.mem_mk_right _ _)
      refine Or.inr ⟨⟨x, hx, SimpleGraph.Reachable.refl _⟩, ?_⟩
      rcases ih with h | ⟨_, h2⟩
      · exact ⟨z, hz, h.symm⟩
      · exact h2

lemma conn_of_reach {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (h : (gr S).Reachable x y) : conn R S x y :=
  h.mono (gr_mono Finset.subset_union_left)

lemma conn_of_rooted {R : Finset (Fin n)} {S : Finset (Sym2 (Fin n))} {x y : Fin n}
    (hx : rooted R S x) (hy : rooted R S y) : conn R S x y := by
  obtain ⟨r1, hr1, h1⟩ := hx
  obtain ⟨r2, hr2, h2⟩ := hy
  exact ((conn_of_reach h1).trans (conn_of_mem_R hr1 hr2)).trans (conn_of_reach h2.symm)

lemma reach_of_adj_reach {G H : SimpleGraph (Fin n)} (hGH : ∀ u v, G.Adj u v → H.Reachable u v)
    {x y : Fin n} (h : G.Reachable x y) : H.Reachable x y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hGH _ _ hadj).trans ih

noncomputable def kruskalRooted (c : Sym2 (Fin n) → ℕ) (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) :
    Finset (Sym2 (Fin n)) :=
  by classical exact
    univ.filter fun e => ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ conn R (below c d e) a b

section Kruskal
variable {c : Sym2 (Fin n) → ℕ} {d : Fin n → Fin n → ℝ} {R : Finset (Fin n)}

lemma mem_kruskalRooted {e : Sym2 (Fin n)} :
    e ∈ kruskalRooted c d R ↔ ¬ e.IsDiag ∧ ∀ a b, e = s(a, b) → ¬ conn R (below c d e) a b := by
  unfold kruskalRooted; simp

lemma not_conn_of_mem {a b : Fin n} (h : s(a, b) ∈ kruskalRooted c d R) :
    a ≠ b ∧ ¬ conn R (below c d s(a, b)) a b := by
  rw [mem_kruskalRooted] at h
  exact ⟨fun hab => h.1 (by simp [hab]), h.2 a b rfl⟩

lemma conn_of_not_mem {a b : Fin n} (hab : a ≠ b) (h : s(a, b) ∉ kruskalRooted c d R) :
    conn R (below c d s(a, b)) a b := by
  rw [mem_kruskalRooted] at h
  push Not at h
  obtain ⟨a', b', he, hc⟩ := h (by simpa using hab)
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hc
  · exact conn_symm hc

lemma below_ssubset {e f : Sym2 (Fin n)} (h : key c d f < key c d e) : below c d f ⊂ below c d e := by
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨f, mem_below.mpr h, fun h' => lt_irrefl _ (mem_below.mp h')⟩
  · intro g hg; exact mem_below.mpr ((mem_below.mp hg).trans h)

theorem conn_below_inter (e : Sym2 (Fin n)) {x y : Fin n} (h : conn R (below c d e) x y) :
    conn R (kruskalRooted c d R ∩ below c d e) x y := by
  induction hc : (below c d e).card using Nat.strong_induction_on generalizing e x y with
  | _ m ih =>
  subst hc
  refine reach_of_adj_reach (fun u v huv => ?_) h
  rw [SimpleGraph.fromEdgeSet_adj, Finset.coe_union, Set.mem_union] at huv
  obtain ⟨hmem, hne⟩ := huv
  rcases hmem with hb | hR
  · rw [Finset.mem_coe] at hb
    by_cases hK : s(u, v) ∈ kruskalRooted c d R
    · exact conn_of_mem (Finset.mem_inter.mpr ⟨hK, hb⟩)
    · have hlt := mem_below.mp hb
      have h1 := ih _ (Finset.card_lt_card (below_ssubset hlt)) s(u, v) (conn_of_not_mem hne hK) rfl
      exact conn_mono (Finset.inter_subset_inter subset_rfl (below_ssubset hlt).subset) h1
  · rw [Finset.mem_coe, Finset.mem_sym2_iff] at hR
    exact conn_of_mem_R (hR u (Sym2.mem_mk_left _ _)) (hR v (Sym2.mem_mk_right _ _))

lemma invariant (hc : Function.Injective c) (S : Finset (Sym2 (Fin n))) (hS : S ⊆ kruskalRooted c d R) :
    (gr S).IsAcyclic ∧ ∀ r1 ∈ R, ∀ r2 ∈ R, (gr S).Reachable r1 r2 → r1 = r2 := by
  classical
  induction S using Finset.induction_on_max_value (key c d) with
  | empty =>
    refine ⟨?_, fun r1 _ r2 _ h => ?_⟩
    · simp only [gr, Finset.coe_empty, SimpleGraph.fromEdgeSet_empty]
      exact SimpleGraph.isAcyclic_bot
    · simp only [gr, Finset.coe_empty, SimpleGraph.fromEdgeSet_empty,
        SimpleGraph.reachable_bot] at h
      exact h
  | insert e S heS hmax ih =>
    obtain ⟨hac, hroot⟩ := ih (subset_trans (Finset.subset_insert _ _) hS)
    have heK := hS (Finset.mem_insert_self e S)
    induction e with
    | _ a b =>
    obtain ⟨hab, hnc⟩ := not_conn_of_mem heK
    have hSb : S ⊆ below c d s(a, b) := fun x hx =>
      mem_below.mpr (key_lt_of_le_of_ne hc (hmax x hx) (fun h => heS (h ▸ hx)))
    have hnc' : ¬ conn R S a b := fun h => hnc (conn_mono hSb h)
    have hnr : ¬ (gr S).Reachable a b := fun h => hnc' (conn_of_reach h)
    have hsub : ∀ f ∈ insert s(a, b) S, f ∈ S ∨ f = s(a, b) := by
      intro f hf
      rcases Finset.mem_insert.mp hf with h | h
      · exact Or.inr h
      · exact Or.inl h
    refine ⟨?_, fun r1 hr1 r2 hr2 h => ?_⟩
    · rw [gr_insert]; exact hac.sup_edge_of_not_reachable hnr
    · rcases reach_split hsub h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hroot r1 hr1 r2 hr2 h
      · exact absurd (conn_of_rooted ⟨r1, hr1, h1.symm⟩ ⟨r2, hr2, h2⟩) hnc'
      · exact absurd (conn_of_rooted ⟨r2, hr2, h2⟩ ⟨r1, hr1, h1.symm⟩) hnc'

theorem kruskal_isRootedSpanningForest (hc : Function.Injective c) (hR : R.Nonempty) :
    IsRootedSpanningForest R (kruskalRooted c d R) := by
  obtain ⟨hac, hroot⟩ := invariant (d := d) (R := R) hc _ subset_rfl
  refine ⟨isForest_of_isAcyclic (fun e he => (mem_kruskalRooted.mp he).1) hac, fun v => ?_⟩
  obtain ⟨r0, hr0⟩ := hR
  have hex : rooted R (kruskalRooted c d R) v := by
    by_cases hv : v = r0
    · exact ⟨r0, hr0, hv ▸ SimpleGraph.Reachable.refl _⟩
    · by_cases hK : s(v, r0) ∈ kruskalRooted c d R
      · exact ⟨r0, hr0, SimpleGraph.Adj.reachable (by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hK, hv⟩)⟩
      · have h := conn_mono Finset.inter_subset_left
          (conn_below_inter _ (conn_of_not_mem hv hK))
        rcases conn_split h with h | ⟨h, _⟩
        · exact ⟨r0, hr0, h⟩
        · exact h
  obtain ⟨r, hr, hvr⟩ := hex
  refine ⟨r, ⟨hr, reachIn_iff.mpr hvr⟩, fun r' ⟨hr', h'⟩ => ?_⟩
  exact hroot r' hr' r hr ((reachIn_iff.mp h').symm.trans hvr)

lemma eq_of_subset {F1 F2 : Finset (Sym2 (Fin n))} (h1 : IsRootedSpanningForest R F1)
    (h2 : IsRootedSpanningForest R F2) (hsub : F1 ⊆ F2) : F1 = F2 := by
  refine Finset.Subset.antisymm hsub fun e he => ?_
  by_contra heF
  induction e with
  | _ a b =>
  have hs : F1 ⊆ F2.erase s(a, b) := fun f hf =>
    Finset.mem_erase.mpr ⟨fun h => heF (h ▸ hf), hsub hf⟩
  rcases rootless_or h2 he with h | h
  · obtain ⟨r, hr, har⟩ := exists_root h1 a
    exact h r hr (har.mono (gr_mono hs))
  · obtain ⟨r, hr, hbr⟩ := exists_root h1 b
    exact h r hr (hbr.mono (gr_mono hs))

lemma exchange_step {M : Finset (Sym2 (Fin n))} (hM : IsRootedMSF d R M) {a b : Fin n}
    (hf : s(a, b) ∈ M) (hfK : s(a, b) ∉ kruskalRooted c d R)
    (ha : ∀ r ∈ R, ¬ (gr (M.erase s(a, b))).Reachable a r) :
    ∃ M', IsRootedMSF d R M' ∧ (M' \ kruskalRooted c d R).card < (M \ kruskalRooted c d R).card := by
  classical
  set K := kruskalRooted c d R
  set f := s(a, b) with hfdef
  have hab : a ≠ b := fun h => not_isDiag_of_isForest hM.1.1 hf (by simp [f, h])
  have hb : ∃ r ∈ R, (gr (M.erase f)).Reachable b r := by
    by_contra hb
    push Not at hb
    exact not_reach_erase hM.1.1 hf (rootless_conn hM.1 hf ha hb)
  obtain ⟨p⟩ := conn_below_inter (d := d) (R := R) f (conn_of_not_mem hab hfK)
  obtain ⟨dt, -, hfst, hsnd⟩ := p.exists_boundary_dart
    {x | ∀ r ∈ R, ¬ (gr (M.erase f)).Reachable x r} ha (by simpa using hb)
  set w := dt.fst
  set y := dt.snd
  have hadj := dt.adj
  rw [SimpleGraph.fromEdgeSet_adj, Finset.coe_union, Set.mem_union] at hadj
  obtain ⟨hmem, hwy⟩ := hadj
  have hw : ∀ r ∈ R, ¬ (gr (M.erase f)).Reachable w r := hfst
  have hgK : s(w, y) ∈ K ∩ below c d f := by
    rcases hmem with h | h
    · exact h
    · rw [Finset.mem_coe, Finset.mem_sym2_iff] at h
      exact absurd (SimpleGraph.Reachable.refl _) (hw w (h w (Sym2.mem_mk_left _ _)))
  rw [Finset.mem_inter, mem_below] at hgK
  have hy : ∃ r ∈ R, (gr (M.erase f)).Reachable y r := by simpa using hsnd
  obtain ⟨ry, hry, hyr⟩ := hy
  have hnr : ¬ (gr (M.erase f)).Reachable w y := fun h => hw ry hry (h.trans hyr)
  have hF' := exchange hM.1 hf hw hnr
  have hnot : s(w, y) ∉ M.erase f := fun h => hnr (SimpleGraph.Adj.reachable (by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨h, hwy⟩))
  have hcost := edgeCost_le_of_key_lt hgK.2
  have hwt : DoublingMST.treeWeight d (insert s(w, y) (M.erase f)) ≤
      DoublingMST.treeWeight d M := by
    unfold DoublingMST.treeWeight
    rw [Finset.sum_insert hnot, ← Finset.add_sum_erase M _ hf]
    linarith
  refine ⟨insert s(w, y) (M.erase f), ⟨hF', fun F' hF'' => hwt.trans (hM.2 F' hF'')⟩, ?_⟩
  have hsub : insert s(w, y) (M.erase f) \ K ⊆ (M \ K).erase f := by
    intro g hg
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hg ⊢
    rcases hg with ⟨h | ⟨h1, h2⟩, h3⟩
    · exact absurd (h ▸ hgK.1) h3
    · exact ⟨h1, h2, h3⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub)
    (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hf, hfK⟩))

theorem kruskal_isRootedMSF (hc : Function.Injective c) (hR : R.Nonempty) : IsRootedMSF d R (kruskalRooted c d R) := by
  classical
  have hK := kruskal_isRootedSpanningForest (d := d) hc hR
  suffices h : ∀ m, ∀ M, IsRootedMSF d R M → (M \ kruskalRooted c d R).card = m →
      ∃ M', IsRootedMSF d R M' ∧ M' ⊆ kruskalRooted c d R by
    obtain ⟨M0, hM0⟩ := exists_rootedMSF d hR
    obtain ⟨M, hM, hsub⟩ := h _ M0 hM0 rfl
    rw [← eq_of_subset hM.1 hK hsub]; exact hM
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro M hM hm
  by_cases hsub : M ⊆ kruskalRooted c d R
  · exact ⟨M, hM, hsub⟩
  obtain ⟨f, hfM, hfK⟩ := Finset.not_subset.mp hsub
  induction f with
  | _ a b =>
  rcases rootless_or hM.1 hfM with h | h
  · obtain ⟨M', hM', hlt⟩ := exchange_step hM hfM hfK h
    exact ih _ (hm ▸ hlt) M' hM' rfl
  · rw [Sym2.eq_swap] at hfM hfK h
    obtain ⟨M', hM', hlt⟩ := exchange_step hM hfM hfK h
    exact ih _ (hm ▸ hlt) M' hM' rfl

end Kruskal

section Published
variable (d : Fin n → Fin n → ℝ) (R : Finset (Fin n)) (v : Fin n)

lemma code_published_injective : Function.Injective (RootedKruskalE.code (n := n)) := by
  intro e f h
  induction e using Sym2.ind with | _ x y => ?_
  induction f using Sym2.ind with | _ z w => ?_
  simp only [RootedKruskalE.code, Sym2.lift_mk] at h
  have hn : 0 < n := x.pos
  have hdiv : ∀ p q : Fin n, (min (p : ℕ) q * n + max (p : ℕ) q) / n = min (p : ℕ) q ∧
      (min (p : ℕ) q * n + max (p : ℕ) q) % n = max (p : ℕ) q := by
    intro p q
    have hm : max (p : ℕ) q < n := max_lt p.2 q.2
    constructor
    · rw [add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hm, zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  have hmin : min (x : ℕ) y = min (z : ℕ) w := by rw [← (hdiv x y).1, ← (hdiv z w).1, h]
  have hmax : max (x : ℕ) y = max (z : ℕ) w := by rw [← (hdiv x y).2, ← (hdiv z w).2, h]
  rcases le_total (x : ℕ) y with h1 | h1 <;> rcases le_total (z : ℕ) w with h2 | h2 <;>
    simp only [min_eq_left h1, min_eq_right h1, max_eq_right h1, max_eq_left h1, min_eq_left h2,
      min_eq_right h2, max_eq_right h2, max_eq_left h2] at hmin hmax <;>
    (rw [Fin.ext hmin, Fin.ext hmax]; try exact Sym2.eq_swap)

lemma below_published (e : Sym2 (Fin n)) : RootedKruskalE.below d e = below RootedKruskalE.code d e := by
  ext f
  unfold RootedKruskalE.below below
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

theorem kruskalRooted_published :
    RootedKruskalE.kruskalRooted d R = kruskalRooted RootedKruskalE.code d R := by
  ext e
  simp only [RootedKruskalE.kruskalRooted, kruskalRooted, Finset.mem_filter, Finset.mem_univ,
    true_and, below_published]
  rfl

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

lemma I_d_nonneg (hd : DoublingMST.IsMetric d) (x y : Fin n) : 0 ≤ d x y := by
  have h1 := hd.2.2 x y x
  have h2 := (hd.1 x x).2 rfl
  rw [hd.2.1 y x] at h1; linarith

lemma I_edgeCost_nonneg (hd : DoublingMST.IsMetric d) (e : Sym2 (Fin n)) :
    0 ≤ DoublingMST.edgeCost d e := by
  induction e using Sym2.ind with
  | h x y =>
    simp only [DoublingMST.edgeCost, Sym2.lift_mk]
    exact le_min (I_d_nonneg hd x y) (I_d_nonneg hd y x)

lemma I_edgeCost_mk (hd : DoublingMST.IsMetric d) (x y : Fin n) :
    DoublingMST.edgeCost d s(x, y) = d x y := by
  simp only [DoublingMST.edgeCost, Sym2.lift_mk, hd.2.1 y x, min_self]

theorem I_mst_nonneg (hd : DoublingMST.IsMetric d) : 0 ≤ DoublingMST.mstWeight d := by
  unfold DoublingMST.mstWeight
  apply Real.sInf_nonneg
  rintro w ⟨T, -, rfl⟩
  exact Finset.sum_nonneg fun e _ => I_edgeCost_nonneg hd e

lemma I_reach {R : Finset (Fin n)} (hR : R.Nonempty) (v : Fin n) :
    ∃ r ∈ R, (RootedKruskalE.gr (RootedKruskalE.kruskalRooted d R)).Reachable v r := by
  obtain ⟨r, ⟨hr, hreach⟩, -⟩ :=
    (MTSPPW.kruskal_isRootedSpanningForest (d := d) MTSPPW.code_published_injective hR).2 v
  rw [← MTSPPW.kruskalRooted_published] at hreach
  exact ⟨r, hr, MTSPPK.reachIn_iff.mp hreach⟩

lemma I_rdepth_mem {F : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} {v : Fin n}
    (h : ∃ r ∈ R, (RootedKruskalE.gr F).Reachable v r) :
    ∃ r ∈ R, ∃ p : (RootedKruskalE.gr F).Walk v r, p.length = rdepth F R v := by
  obtain ⟨r, hr, ⟨p⟩⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ r ∈ R, ∃ p : (RootedKruskalE.gr F).Walk v r, p.length = k})
    ⟨_, r, hr, p, rfl⟩

lemma I_rdepth_le {F : Finset (Sym2 (Fin n))} {R : Finset (Fin n)} {v r : Fin n} (hr : r ∈ R)
    (p : (RootedKruskalE.gr F).Walk v r) : rdepth F R v ≤ p.length :=
  Nat.sInf_le ⟨r, hr, p, rfl⟩

lemma I_rdepth_step (F : Finset (Sym2 (Fin n))) (R : Finset (Fin n))
    (hreach : ∀ v, ∃ r ∈ R, (RootedKruskalE.gr F).Reachable v r) (v : Fin n) (hv : v ∉ R) :
    ∃ u, s(v, u) ∈ F ∧ rdepth F R u + 1 = rdepth F R v := by
  obtain ⟨r, hr, p, hp⟩ := I_rdepth_mem (hreach v)
  cases p with
  | nil => exact absurd hr hv
  | @cons _ u _ hadj q =>
    refine ⟨u, ?_, ?_⟩
    · rw [RootedKruskalE.gr, SimpleGraph.fromEdgeSet_adj] at hadj; exact hadj.1
    · have h1 := I_rdepth_le hr q
      obtain ⟨r', hr', p', hp'⟩ := I_rdepth_mem (hreach u)
      have h2 := I_rdepth_le hr' (Walk.cons hadj p')
      simp only [Walk.length_cons] at hp h2
      omega

theorem I_parR_spec (R : Finset (Fin n)) (hR : R.Nonempty) :
    (∀ r ∈ R, parR d R r = r) ∧
    (∀ v, v ∉ R → s(v, parR d R v) ∈ RootedKruskalE.kruskalRooted d R ∧
      rdepth (RootedKruskalE.kruskalRooted d R) R (parR d R v) <
        rdepth (RootedKruskalE.kruskalRooted d R) R v) := by
  refine ⟨fun r hr => by simp [parR, fpar, hr], fun v hv => ?_⟩
  have hex := I_rdepth_step _ R (I_reach (d := d) hR) v hv
  have hp : parR d R v = hex.choose := by
    simp only [parR, fpar, if_neg hv]; rw [dif_pos hex]
  rw [hp]
  have := hex.choose_spec
  exact ⟨this.1, by omega⟩

theorem I_ftree_spec (R : Finset (Fin n)) (z : Fin n) (hz : z ∈ R) :
    (ftree R (parR d R) z).root = z ∧ (∀ v, v ∉ R → (ftree R (parR d R) z).par v = parR d R v) ∧
      (∀ r ∈ R, r ≠ z → (ftree R (parR d R) z).par r = z) := by
  have hR : R.Nonempty := ⟨z, hz⟩
  have hspec := I_parR_spec (d := d) R hR
  let par' : Fin n → Fin n := fun v => if v ∈ R then z else parR d R v
  have hreach : ∀ v, ∃ j, par'^[j] v = z := by
    intro v
    induction hk : rdepth (RootedKruskalE.kruskalRooted d R) R v using Nat.strong_induction_on
      generalizing v with
    | _ k ih =>
      by_cases hvR : v ∈ R
      · by_cases hvz : v = z
        · exact ⟨0, hvz⟩
        · exact ⟨1, by simp [par', hvR]⟩
      · obtain ⟨-, hlt⟩ := hspec.2 v hvR
        obtain ⟨j, hj⟩ := ih _ (hk ▸ hlt) (parR d R v) rfl
        exact ⟨j + 1, by rw [Function.iterate_succ_apply]; simpa [par', hvR] using hj⟩
  let T : MTSP814E.RTree (Fin n) := ⟨par', z, by simp [par', hz], hreach⟩
  have hex : ∃ T : MTSP814E.RTree (Fin n), T.root = z ∧ (∀ v, v ∉ R → T.par v = parR d R v) ∧
      (∀ r ∈ R, r ≠ z → T.par r = z) :=
    ⟨T, rfl, fun v hv => by simp [T, par', hv], fun r hr _ => by simp [T, par', hr]⟩
  unfold ftree
  rw [dif_pos hex]
  exact hex.choose_spec

lemma I_reach_of_edges {F E0 : Finset (Sym2 (Fin n))} :
    ∀ {y r : Fin n} (P : (fromEdgeSet (F : Set (Sym2 (Fin n)))).Walk y r),
      (∀ g ∈ P.edges, g ∈ E0) → (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Reachable y r := by
  intro y r P
  induction P with
  | nil => intro _; exact Reachable.refl _
  | @cons a b c h p ih =>
    intro hE
    have hab : (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Adj a b := by
      rw [fromEdgeSet_adj] at h ⊢
      exact ⟨hE _ (by simp), h.2⟩
    exact hab.reachable.trans (ih fun g hg => hE g (by simp [hg]))

lemma I_trail_split {F E0 : Finset (Sym2 (Fin n))} {f : Sym2 (Fin n)} :
    ∀ {y r : Fin n} (P : (fromEdgeSet (F : Set (Sym2 (Fin n)))).Walk y r), P.IsTrail → f ∈ P.edges →
      (∀ g ∈ P.edges, g ≠ f → g ∈ E0) →
      ∃ a b, f = s(a, b) ∧ (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Reachable y a ∧
        (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Reachable b r := by
  intro y r P
  induction P with
  | nil => intro _ hf; simp at hf
  | @cons a b c h p ih =>
    intro hT hf hE
    rw [Walk.isTrail_cons] at hT
    by_cases hab : s(a, b) = f
    · refine ⟨a, b, hab.symm, Reachable.refl _, I_reach_of_edges p fun g hg => hE g (by simp [hg]) ?_⟩
      rintro rfl; exact hT.2 (hab ▸ hg)
    · have hf' : f ∈ p.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at hf
        rcases hf with hf | hf
        · exact absurd hf.symm hab
        · exact hf
      obtain ⟨x, z, hxz, h1, h2⟩ := ih hT.1 hf' fun g hg hgf => hE g (by simp [hg]) hgf
      have hadj : (fromEdgeSet (E0 : Set (Sym2 (Fin n)))).Adj a b := by
        rw [fromEdgeSet_adj] at h ⊢
        exact ⟨hE _ (by simp) hab, h.2⟩
      exact ⟨x, z, hxz, hadj.reachable.trans h1, h2⟩

lemma I_trail_bound (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} {v r x : Fin n}
    (P : (RootedKruskalE.gr (RootedKruskalE.kruskalRooted d R)).Walk v r) (hP : P.IsTrail)
    (hr : r ∈ R) (hx : x ∈ R) :
    ∀ f ∈ P.edges, DoublingMST.edgeCost d f ≤ d v x := by
  set c := RootedKruskalE.code (n := n)
  have hc : Function.Injective c := MTSPPW.code_published_injective
  intro f0 hf0
  by_contra hlt
  push Not at hlt
  have hne : P.edges.toFinset.Nonempty := ⟨f0, List.mem_toFinset.mpr hf0⟩
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image P.edges.toFinset (MTSPPW.key c d) hne
  rw [List.mem_toFinset] at hf
  have hvx_lt : MTSPPW.key c d s(v, x) < MTSPPW.key c d f := by
    have h1 : MTSPPW.key c d f0 ≤ MTSPPW.key c d f := hmax f0 (List.mem_toFinset.mpr hf0)
    have h2 : MTSPPW.key c d s(v, x) < MTSPPW.key c d f0 := by
      unfold MTSPPW.key
      rw [Prod.Lex.toLex_lt_toLex]
      left
      rw [I_edgeCost_mk hd]; exact hlt
    exact h2.trans_le h1
  have hFmem : f ∈ MTSPPW.kruskalRooted c d R := by
    rw [← MTSPPW.kruskalRooted_published]
    have := P.edges_subset_edgeSet hf
    rw [RootedKruskalE.gr, edgeSet_fromEdgeSet] at this
    exact this.1
  obtain ⟨a, b, hfab, h1, h2⟩ := I_trail_split (E0 := MTSPPW.below c d f) P hP hf
    (fun g hg hgf => MTSPPW.mem_below.mpr
      (MTSPPW.key_lt_of_le_of_ne hc (hmax g (List.mem_toFinset.mpr hg)) hgf))
  rw [hfab] at hFmem
  apply (MTSPPW.not_conn_of_mem hFmem).2
  rw [← hfab]
  have hS : ∀ {p q : Fin n}, (fromEdgeSet ((MTSPPW.below c d f : Finset _) : Set (Sym2 (Fin n)))).Reachable p q →
      MTSPPW.conn R (MTSPPW.below c d f) p q := fun h =>
    h.mono (MTSPPK.gr_mono Finset.subset_union_left)
  have hvx : MTSPPW.conn R (MTSPPW.below c d f) v x :=
    MTSPPW.conn_of_mem (MTSPPW.mem_below.mpr hvx_lt)
  have hxr : MTSPPW.conn R (MTSPPW.below c d f) x r := MTSPPW.conn_of_mem_R hx hr
  exact (MTSPPW.conn_symm (hS h1)).trans (hvx.trans (hxr.trans (MTSPPW.conn_symm (hS h2))))

theorem I_parR_le (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} (hR : R.Nonempty) {v x : Fin n}
    (hv : v ∉ R) (hx : x ∈ R) : d v (parR d R v) ≤ d v x := by
  obtain ⟨hmem, hlt⟩ := (I_parR_spec (d := d) R hR).2 v hv
  set u := parR d R v
  have hvu : v ≠ u := by rintro h; rw [← h] at hlt; exact lt_irrefl _ hlt
  have hadj : (RootedKruskalE.gr (RootedKruskalE.kruskalRooted d R)).Adj v u := by
    rw [RootedKruskalE.gr, fromEdgeSet_adj]; exact ⟨hmem, hvu⟩
  obtain ⟨r, hr, W, hW⟩ := I_rdepth_mem (I_reach (d := d) hR u)
  have hvW : v ∉ W.bypass.support := by
    intro hvs
    have h1 := I_rdepth_le (F := RootedKruskalE.kruskalRooted d R) hr (W.bypass.dropUntil v hvs)
    have h2 := W.bypass.length_dropUntil_le_length hvs
    have h3 := W.length_bypass_le_length
    omega
  have hpath : (Walk.cons hadj W.bypass).IsPath := W.bypass_isPath.cons hvW
  have := I_trail_bound hd (Walk.cons hadj W.bypass) hpath.isTrail hr hx
    s(v, u) (by simp)
  rwa [I_edgeCost_mk hd] at this

theorem I_parR_le_dS (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} (hR : R.Nonempty) {v : Fin n}
    (hv : v ∉ R) : d v (parR d R v) ≤ dS d R v := by
  unfold dS; rw [dif_pos hR]
  exact Finset.le_inf' _ _ fun x hx => I_parR_le hd hR hv hx

lemma I_split {Q : Finset (Fin n)} {F : Finset (Sym2 (Fin n))} (hF : IsRootedSpanningForest Q F)
    {v : Fin n} (hv : v ∉ Q) : ∃ F' ⊆ F, IsRootedSpanningForest (insert v Q) F' := by
  obtain ⟨r, hr, hvr⟩ := MTSPPK.exists_root hF v
  obtain ⟨W⟩ := hvr
  set P := W.bypass
  have hP : P.IsPath := W.bypass_isPath
  cases hPc : P with
  | nil => exact absurd hr hv
  | @cons _ w _ hadj P' =>
    have hT : (Walk.cons hadj P').IsTrail := hPc ▸ hP.isTrail
    rw [Walk.isTrail_cons] at hT
    have he : s(v, w) ∈ F := by
      rw [MTSPPK.gr, fromEdgeSet_adj] at hadj; exact hadj.1
    refine ⟨F.erase s(v, w), Finset.erase_subset _ _, ?_, fun x => ?_⟩
    · rintro ⟨y, p, hc, hsub⟩
      exact hF.1 ⟨y, p, hc, fun e he' => Finset.mem_of_mem_erase (hsub e he')⟩
    have hsub' := MTSPPK.split_erase (F := F) v w
    have hnvw := MTSPPK.not_reach_erase hF.1 he
    have hwr : (MTSPPK.gr (F.erase s(v, w))).Reachable w r := by
      refine I_reach_of_edges (F := F) P' fun g hg => Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; exact hT.2 hg
      · have := P'.edges_subset_edgeSet hg
        rw [edgeSet_fromEdgeSet] at this; exact this.1
    have hFsub : F.erase s(v, w) ⊆ F := Finset.erase_subset _ _

    have hvnot : ∀ t ∈ Q, ¬ (MTSPPK.gr (F.erase s(v, w))).Reachable v t := by
      intro t ht h
      have : t = r := MTSPPK.root_unique hF ht (h.mono (MTSPPK.gr_mono hFsub)) hr
        (Walk.reachable W)
      exact hnvw (h.trans (this ▸ hwr.symm))
    have hroot : ∃ t, t ∈ insert v Q ∧ reachIn (F.erase s(v, w)) x t := by
      obtain ⟨t, ht, hxt⟩ := MTSPPK.exists_root hF x
      rcases MTSPPK.reach_split hsub' hxt with h | ⟨h1, -⟩ | ⟨-, h2⟩
      · exact ⟨t, Finset.mem_insert_of_mem ht, MTSPPK.reachIn_iff.mpr h⟩
      · exact ⟨v, Finset.mem_insert_self _ _, MTSPPK.reachIn_iff.mpr h1⟩
      · exact absurd h2 (hvnot t ht)
    obtain ⟨t, ht, hxt⟩ := hroot
    refine ⟨t, ⟨ht, hxt⟩, fun t' ⟨ht', hxt'⟩ => ?_⟩
    rw [MTSPPK.reachIn_iff] at hxt hxt'
    have key : ∀ s1 s2, s1 ∈ insert v Q → s2 ∈ insert v Q →
        (MTSPPK.gr (F.erase s(v, w))).Reachable x s1 → (MTSPPK.gr (F.erase s(v, w))).Reachable x s2 →
        s1 = v → s2 = v := by
      intro s1 s2 _ hs2 h1 h2 hs1
      subst hs1
      rcases Finset.mem_insert.mp hs2 with h | h
      · exact h
      · exact absurd (h1.symm.trans h2) (hvnot s2 h)
    rcases Finset.mem_insert.mp ht with h | h
    · exact (key t t' ht ht' hxt hxt' h).trans h.symm
    · rcases Finset.mem_insert.mp ht' with h' | h'
      · exact h'.trans (key t' t ht' ht hxt' hxt h').symm
      · exact MTSPPK.root_unique hF h' (hxt'.mono (MTSPPK.gr_mono hFsub)) h
          (hxt.mono (MTSPPK.gr_mono hFsub))

lemma I_rooted_sub {T : Finset (Sym2 (Fin n))} {z : Fin n} (hT : IsRootedSpanningForest {z} T) :
    ∀ S : Finset (Fin n), ∃ F' ⊆ T, IsRootedSpanningForest (insert z S) F' := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨T, subset_rfl, by simpa using hT⟩
  | @insert v S _ ih =>
    obtain ⟨F, hFT, hF⟩ := ih
    by_cases hv : v ∈ insert z S
    · refine ⟨F, hFT, ?_⟩
      rw [Finset.insert_comm, Finset.insert_eq_of_mem hv]; exact hF
    · obtain ⟨F', hF'F, hF'⟩ := I_split hF hv
      refine ⟨F', hF'F.trans hFT, ?_⟩
      rw [Finset.insert_comm]; exact hF'

lemma I_spanning_rooted {T : Finset (Sym2 (Fin n))}
    (hT : (DoublingMST.completeGraph n).IsSpanningTree T) (z : Fin n) :
    IsRootedSpanningForest {z} T :=
  ⟨hT.2, fun v => ⟨z, ⟨Finset.mem_singleton_self _, hT.1 v z⟩, fun r ⟨hr, _⟩ =>
    Finset.mem_singleton.mp hr⟩⟩

lemma I_KR_published_MSF {R : Finset (Fin n)} (hR : R.Nonempty) :
    IsRootedMSF d R (RootedKruskalE.kruskalRooted d R) := by
  rw [MTSPPW.kruskalRooted_published]
  exact MTSPPW.kruskal_isRootedMSF MTSPPW.code_published_injective hR

theorem I_KR_le_mst (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} (hR : R.Nonempty) :
    DoublingMST.treeWeight d (RootedKruskalE.kruskalRooted d R) ≤ DoublingMST.mstWeight d := by
  obtain ⟨z, hz⟩ := hR
  unfold DoublingMST.mstWeight
  apply le_csInf
  ·
    have hK := (I_KR_published_MSF (d := d) (R := {z}) (Finset.singleton_nonempty z)).1
    refine ⟨_, RootedKruskalE.kruskalRooted d {z}, ⟨fun u v => ?_, hK.1⟩, rfl⟩
    obtain ⟨r1, ⟨hr1, hu⟩, -⟩ := hK.2 u
    obtain ⟨r2, ⟨hr2, hv⟩, -⟩ := hK.2 v
    rw [Finset.mem_singleton] at hr1 hr2
    subst hr1 hr2
    have := (MTSPPK.reachIn_iff.mp hu).trans (MTSPPK.reachIn_iff.mp hv).symm
    exact MTSPPK.reachIn_iff.mpr this
  · rintro w ⟨T, hT, rfl⟩
    obtain ⟨F', hF'T, hF'⟩ := I_rooted_sub (I_spanning_rooted hT z) (R.erase z)
    rw [Finset.insert_erase hz] at hF'
    calc DoublingMST.treeWeight d (RootedKruskalE.kruskalRooted d R)
        ≤ DoublingMST.treeWeight d F' := (I_KR_published_MSF ⟨z, hz⟩).2 F' hF'
      _ ≤ DoublingMST.treeWeight d T :=
        Finset.sum_le_sum_of_subset_of_nonneg hF'T fun e _ _ => I_edgeCost_nonneg hd e

theorem I_sum_parR_le_mst (hd : DoublingMST.IsMetric d) {R : Finset (Fin n)} (hR : R.Nonempty) :
    ∑ v ∈ univ.filter (fun v => v ∉ R), d v (parR d R v) ≤ DoublingMST.mstWeight d := by
  have hspec := (I_parR_spec (d := d) R hR).2
  have hinj : Set.InjOn (fun v => s(v, parR d R v)) ((univ.filter (fun v => v ∉ R) : Finset (Fin n)) :
      Set (Fin n)) := by
    intro u hu v hv huv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    rcases Sym2.eq_iff.mp huv with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    · have a := (hspec u hu).2
      have b := (hspec v hv).2
      rw [h2] at a; rw [← h1] at b
      exact absurd (b.trans a) (lt_irrefl _)
  calc ∑ v ∈ univ.filter (fun v => v ∉ R), d v (parR d R v)
      = ∑ v ∈ univ.filter (fun v => v ∉ R), DoublingMST.edgeCost d s(v, parR d R v) := by
        refine Finset.sum_congr rfl fun v _ => (I_edgeCost_mk hd _ _).symm
    _ = ∑ e ∈ (univ.filter (fun v => v ∉ R)).image (fun v => s(v, parR d R v)),
          DoublingMST.edgeCost d e := (Finset.sum_image hinj).symm
    _ ≤ DoublingMST.treeWeight d (RootedKruskalE.kruskalRooted d R) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => I_edgeCost_nonneg hd e
        intro e he
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
        exact (hspec v (Finset.mem_filter.mp hv).2).1
    _ ≤ _ := I_KR_le_mst hd hR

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

lemma sum_pi_prod {r K : ℕ} (h : Fin r → Fin K → ℝ) :
    ∑ u : Fin r → Fin K, ∏ k, h k (u k) = ∏ k, ∑ x, h k x := (Fintype.prod_sum h).symm

lemma sum_coord {r K : ℕ} (h : Fin K → ℝ) (i : Fin r) :
    ∑ u : Fin r → Fin K, h (u i) = (K : ℝ) ^ (r - 1) * ∑ x, h x := by
  have e : ∀ u : Fin r → Fin K, h (u i) = ∏ k, (if k = i then h (u k) else 1) := by
    intro u; rw [prod_ite_eq' univ i]; simp
  simp_rw [e]
  rw [sum_pi_prod (fun k x => if k = i then h x else 1)]
  have : ∀ k, (∑ x : Fin K, if k = i then h x else 1) = if k = i then ∑ x, h x else (K : ℝ) := by
    intro k; split_ifs <;> simp
  simp_rw [this]
  rw [prod_ite, filter_eq' univ i, prod_const, prod_const]
  simp only [mem_univ, if_true, card_singleton, pow_one]
  have hc : (univ.filter (fun x : Fin r => ¬x = i)).card = r - 1 := by
    rw [filter_ne' univ i, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [hc, mul_comm]

lemma cross_zero {r K : ℕ} (Y : Fin K → ℝ) (hY : ∑ x, Y x = 0) (i j : Fin r) (hij : i ≠ j) :
    ∑ u : Fin r → Fin K, Y (u i) * Y (u j) = 0 := by
  have e : ∀ u : Fin r → Fin K, Y (u i) * Y (u j) =
      ∏ k, ((if k = i then Y (u k) else 1) * (if k = j then Y (u k) else 1)) := by
    intro u
    rw [prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
    simp
  simp_rw [e]
  rw [sum_pi_prod (fun k x => (if k = i then Y x else 1) * (if k = j then Y x else 1))]
  apply prod_eq_zero (mem_univ i)
  simp [hij, hY]

lemma second_moment {r K : ℕ} (Y : Fin K → ℝ) (hY : ∑ x, Y x = 0) :
    ∑ u : Fin r → Fin K, (∑ i, Y (u i)) ^ 2 = r * ((K : ℝ) ^ (r - 1) * ∑ x, Y x ^ 2) := by
  have e : ∀ u : Fin r → Fin K, (∑ i, Y (u i)) ^ 2 = ∑ i, ∑ j, Y (u i) * Y (u j) := by
    intro u; rw [sq, sum_mul_sum]
  simp_rw [e]
  rw [sum_comm]
  have h2 : ∀ i : Fin r, ∑ u : Fin r → Fin K, ∑ j, Y (u i) * Y (u j) =
      ∑ u : Fin r → Fin K, Y (u i) ^ 2 := by
    intro i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    rw [sum_eq_zero (fun j hj => cross_zero Y hY i j (ne_of_mem_erase hj).symm), add_zero]
    simp [sq]
  simp_rw [h2, sum_coord (fun x => Y x ^ 2)]
  simp

theorem cheb_mean (K r : ℕ) (hK : 0 < K) (hr : 0 < r) (X : Fin K → ℝ) (a : ℝ) (ha : 0 < a) :
    ((univ.filter (fun u : Fin r → Fin K =>
        a ≤ |(∑ i, X (u i)) / r - tmean X|)).card : ℝ) ≤ (K : ℝ) ^ r * tvar X / (r * a ^ 2) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set μ := tmean X
  set Y : Fin K → ℝ := fun x => X x - μ with hYdef
  have hYsum : ∑ x, Y x = 0 := by
    simp only [hYdef, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ,
      tmean]
    field_simp; ring
  have hZ : ∀ u : Fin r → Fin K, (∑ i, X (u i)) / r - μ = (∑ i, Y (u i)) / r := by
    intro u
    simp only [hYdef, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsm := second_moment (r := r) Y hYsum
  set S := univ.filter (fun u : Fin r → Fin K => a ≤ |(∑ i, X (u i)) / r - μ|)
  have hmark : (S.card : ℝ) * (r * a) ^ 2 ≤ ∑ u : Fin r → Fin K, (∑ i, Y (u i)) ^ 2 := by
    calc (S.card : ℝ) * (r * a) ^ 2 = ∑ _u ∈ S, (r * a) ^ 2 := by simp
      _ ≤ ∑ u ∈ S, (∑ i, Y (u i)) ^ 2 := by
          apply sum_le_sum
          intro u hu
          have hu' := (mem_filter.mp hu).2
          rw [hZ u, abs_div, abs_of_pos hr', le_div_iff₀ hr'] at hu'
          rw [← sq_abs (∑ i, Y (u i))]
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hvar : (∑ x, Y x ^ 2) = K * tvar X := by
    simp only [tvar, hYdef, μ]; field_simp
  rw [hsm, hvar] at hmark
  have hKr : (K : ℝ) ^ (r - 1) * K = (K : ℝ) ^ r := by
    rw [← pow_succ]; congr 1; omega
  rw [le_div_iff₀ (by positivity)]
  calc (S.card : ℝ) * (r * a ^ 2) = (S.card : ℝ) * (r * a) ^ 2 / r := by field_simp
    _ ≤ r * ((K : ℝ) ^ (r - 1) * (K * tvar X)) / r := by gcongr
    _ = (K : ℝ) ^ r * tvar X := by rw [← hKr]; field_simp

theorem tvar_le (K : ℕ) (hK : 0 < K) (X : Fin K → ℝ) (c : ℝ) (hX0 : ∀ x, 0 ≤ X x)
    (hXc : ∀ x, X x ≤ c) : tvar X ≤ c * tmean X - tmean X ^ 2 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have e : tvar X = (∑ x, X x ^ 2) / K - tmean X ^ 2 := by
    simp only [tvar, tmean]
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  rw [e]
  have : (∑ x, X x ^ 2) ≤ c * ∑ x, X x := by
    rw [mul_sum]; exact sum_le_sum fun x _ => by nlinarith [hX0 x, hXc x]
  have h2 : (∑ x, X x ^ 2) / K ≤ c * tmean X := by
    rw [tmean, mul_div_assoc']; exact div_le_div_of_nonneg_right this hK'.le
  linarith

theorem tvar_le_mul_mean (K : ℕ) (hK : 0 < K) (X : Fin K → ℝ) (c : ℝ) (hX0 : ∀ x, 0 ≤ X x)
    (hXc : ∀ x, X x ≤ c) : tvar X ≤ c * tmean X := by
  have := tvar_le K hK X c hX0 hXc
  nlinarith [sq_nonneg (tmean X)]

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

lemma I_outcome_run {P : Par} {Mhat : ℝ} {ωb : ΩB P n} {St : Stage n}
    (hSt : outcome P d Mhat ωb = .run St) :
    St.Sroot = Sroot d (ptsOf ωb.1) (ptsOf ωb.2.1) ∧ St.Sroot.Nonempty ∧
      St.parR = parR d St.Sroot ∧ St.σ = P.ε * Mhat / (100 * n) ∧
      ∃ z ∈ St.Sroot, St.tree = ftree St.Sroot (parR d St.Sroot) z := by
  simp only [outcome] at hSt
  split_ifs at hSt with hR
  generalize hl : loop P d Mhat P.fuel _ 0 = l at hSt
  cases l with
  | early w => cases hSt
  | fail => cases hSt
  | fin S N k => cases hSt; exact ⟨rfl, hR.1, rfl, rfl, _, Finset.min'_mem _ hR.1, rfl⟩

section Frag
variable {Co : ACore n} (Δ : ACells Co) (St : Stage n)

lemma I_eqv_Vo {x y : Fin n} (h : Relation.EqvGen (Δ.CFRel d St) x y) :
    x = y ∨ (x ∈ Δ.Vo d St ∧ y ∈ Δ.Vo d St) := by
  induction h with
  | rel a b hab => exact Or.inr ⟨hab.1, hab.2.1⟩
  | refl => exact Or.inl rfl
  | symm a b _ ih => rcases ih with h | h; exact Or.inl h.symm; exact Or.inr ⟨h.2, h.1⟩
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1 ▸ h2)
    · exact Or.inr (h2 ▸ h1)
    · exact Or.inr ⟨h1.1, h2.2⟩

lemma I_frag_eq (j : Δ.FIdx d St) : ∃ u ∈ Δ.Vo d St, j.1 = Δ.cfragOf d St u := by
  obtain ⟨u, hu, hj⟩ := Finset.mem_image.mp j.2
  exact ⟨u, hu, hj.symm⟩

lemma I_frag_Vo (j : Δ.FIdx d St) {v : Fin n} (hv : v ∈ j.1) : v ∈ Δ.Vo d St := by
  obtain ⟨u, hu, hj⟩ := I_frag_eq Δ St j
  rw [hj, ACells.cfragOf, Finset.mem_filter] at hv
  rcases I_eqv_Vo Δ St hv.2 with h | h
  · exact h ▸ hu
  · exact h.2

lemma I_frag_nonempty (j : Δ.FIdx d St) : j.1.Nonempty := by
  obtain ⟨u, _, hj⟩ := I_frag_eq Δ St j
  refine ⟨u, ?_⟩
  rw [hj, ACells.cfragOf, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Relation.EqvGen.refl _⟩

lemma I_frag_notR (j : Δ.FIdx d St) {v : Fin n} (hv : v ∈ j.1) : v ∉ St.Sroot := by
  have h := (Finset.mem_filter.mp (I_frag_Vo Δ St j hv)).2.1
  intro hR
  exact h (by unfold Stage.Fsp MTSPFRE.Fsplit; exact Finset.mem_union_left _ hR)

lemma I_frag_unique {j1 j2 : Δ.FIdx d St} {v : Fin n} (h1 : v ∈ j1.1) (h2 : v ∈ j2.1) : j1 = j2 := by
  have key : ∀ j : Δ.FIdx d St, v ∈ j.1 → j.1 = Δ.cfragOf d St v := by
    intro j hj
    obtain ⟨u, _, hu⟩ := I_frag_eq Δ St j
    rw [hu, ACells.cfragOf, Finset.mem_filter] at hj
    rw [hu]
    ext w
    simp only [ACells.cfragOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hj.2) h,
      fun h => Relation.EqvGen.trans _ _ _ hj.2 h⟩
  exact Subtype.ext ((key j1 h1).trans (key j2 h2).symm)

lemma I_fcell_contracted (hR : St.Sroot.Nonempty) (hpar : St.parR = parR d St.Sroot)
    (j : Δ.FIdx d St) : Δ.Contracted d St (Δ.fcell d St j) := by
  have hspec := (I_parR_spec (d := d) St.Sroot hR).2
  obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image j.1
    (rdepth (RootedKruskalE.kruskalRooted d St.Sroot) St.Sroot) (I_frag_nonempty Δ St j)
  have hex : ∃ v ∈ j.1, St.parR v ∉ j.1 := by
    refine ⟨v0, hv0, fun h => ?_⟩
    rw [hpar] at h
    have := hmin _ h
    have := (hspec v0 (I_frag_notR Δ St j hv0)).2
    omega
  have htop : St.ftop j.1 ∈ j.1 := by
    unfold Stage.ftop; rw [dif_pos hex]; exact hex.choose_spec.1
  exact (Finset.mem_filter.mp (I_frag_Vo Δ St j htop)).2.2.1

noncomputable def I_W (j : Δ.FIdx d St) : ℝ := ∑ u ∈ j.1, d u (St.parR u)

lemma I_W_pos (hd : DoublingMST.IsMetric d) (hR : St.Sroot.Nonempty) (hpar : St.parR = parR d St.Sroot)
    (j : Δ.FIdx d St) : 0 < I_W Δ St j := by
  obtain ⟨v, hv⟩ := I_frag_nonempty Δ St j
  have hv' : d v (St.parR v) ≠ 0 := by
    rw [Ne, hd.1, hpar]
    intro h
    have := ((I_parR_spec (d := d) St.Sroot hR).2 v (I_frag_notR Δ St j hv)).2
    rw [← h] at this; exact lt_irrefl _ this
  unfold I_W
  exact lt_of_lt_of_le (lt_of_le_of_ne (I_d_nonneg hd _ _) (Ne.symm hv'))
    (Finset.single_le_sum (fun u _ => I_d_nonneg hd u _) hv)

lemma I_disc_term {σ t : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) :
    0 ≤ σ * (⌊t / σ⌋₊ : ℝ) ∧ σ * (⌊t / σ⌋₊ : ℝ) ≤ t := by
  refine ⟨mul_nonneg hσ (Nat.cast_nonneg _), ?_⟩
  rcases hσ.lt_or_eq with hσ | hσ
  · calc σ * (⌊t / σ⌋₊ : ℝ) ≤ σ * (t / σ) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg ht hσ.le)) hσ.le
      _ = t := by field_simp
  · rw [← hσ]; simp [ht]

lemma I_aF_bounds (hR : St.Sroot.Nonempty) (hpar : St.parR = parR d St.Sroot)
    (hroot : St.tree.root ∈ St.Sroot) (htree : ∀ v, v ∉ St.Sroot → St.tree.par v = St.parR v)
    (hσ : 0 ≤ St.σ) (j : Δ.FIdx d St) {lam r : ℝ} {t : Fin n → ℝ}
    (hadm : MTSP811E.AdmissibleR St.tree d (Δ.FF d St j) (Δ.Fo d St j) lam r t) :
    0 ≤ St.aF t ∧ St.aF t ≤ I_W Δ St j := by
  have hzero : ∀ x, x ∉ j.1 → t x = 0 := by
    intro x hx
    apply hadm.1 x
    intro h
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact hne h'
    · exact hx h'
  have hin : ∀ x, x ∈ j.1 → 0 ≤ t x ∧ t x ≤ d x (St.parR x) := by
    intro x hx
    have hxR := I_frag_notR Δ St j hx
    have hxr : x ≠ St.tree.root := fun h => hxR (h ▸ hroot)
    have := hadm.2.1 x hxr
    rw [htree x hxR] at this
    exact this
  have ht0 : ∀ x, 0 ≤ t x := by
    intro x
    by_cases hx : x ∈ j.1
    · exact (hin x hx).1
    · rw [hzero x hx]
  unfold Stage.aF MTSP811E.discretize
  refine ⟨Finset.sum_nonneg fun x _ => (I_disc_term (ht0 x) hσ).1, ?_⟩
  calc ∑ x, St.σ * (⌊t x / St.σ⌋₊ : ℝ) ≤ ∑ x, (if x ∈ j.1 then d x (St.parR x) else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h := (I_disc_term (ht0 x) hσ).2
        split_ifs with hx
        · exact h.trans (hin x hx).2
        · rw [hzero x hx] at h ⊢; simpa using h
    _ = I_W Δ St j := by
        rw [← Finset.sum_filter]; unfold I_W; congr 1; ext x; simp

variable {Ω' : Type*}

lemma I_fA_sum (hd : DoublingMST.IsMetric d) (hR : St.Sroot.Nonempty)
    (hpar : St.parR = parR d St.Sroot) (t : Δ.FIdx d St → Fin n → ℝ) :
    ∑ v, Δ.fA d St t v = Δ.Atot d St t := by
  have hW := I_W_pos Δ St hd hR hpar
  unfold ACells.fA ACells.Atot ACells.AP
  rw [Finset.sum_fiberwise_of_maps_to (g := Δ.fcell d St) (t := univ.filter (fun P => Δ.Contracted d St P))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, I_fcell_contracted Δ St hR hpar j⟩)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  have hfil : univ.filter (fun v => v ∈ j.1) = j.1 := by ext; simp
  rw [hfil, ← Finset.sum_mul, ← Finset.sum_div]
  have := (hW j).ne'
  unfold I_W at this
  field_simp

lemma I_fA_le (hd : DoublingMST.IsMetric d) (hR : St.Sroot.Nonempty)
    (hpar : St.parR = parR d St.Sroot) (t : Δ.FIdx d St → Fin n → ℝ)
    (haF : ∀ j, 0 ≤ St.aF (t j) ∧ St.aF (t j) ≤ I_W Δ St j) (v : Fin n) :
    0 ≤ Δ.fA d St t v ∧ Δ.fA d St t v ≤ if v ∉ St.Sroot then d v (St.parR v) else 0 := by
  have hW := I_W_pos Δ St hd hR hpar
  have hterm : ∀ j : Δ.FIdx d St, v ∈ j.1 →
      0 ≤ d v (St.parR v) / (∑ u ∈ j.1, d u (St.parR u)) * St.aF (t j) ∧
      d v (St.parR v) / (∑ u ∈ j.1, d u (St.parR u)) * St.aF (t j) ≤ d v (St.parR v) := by
    intro j _
    have h1 := hW j
    unfold I_W at h1
    have h2 := haF j
    unfold I_W at h2
    have hdv := I_d_nonneg hd v (St.parR v)
    refine ⟨mul_nonneg (div_nonneg hdv h1.le) h2.1, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ h1]
    exact mul_le_mul_of_nonneg_left h2.2 hdv
  unfold ACells.fA
  by_cases hex : ∃ j : Δ.FIdx d St, v ∈ j.1
  · obtain ⟨j0, hj0⟩ := hex
    rw [Finset.sum_eq_single j0 (fun j _ hj => by
      rw [if_neg]; exact fun h => hj (I_frag_unique Δ St h hj0)) (by simp), if_pos hj0,
      if_pos (I_frag_notR Δ St j0 hj0)]
    exact hterm j0 hj0
  · push Not at hex
    have : ∀ j : Δ.FIdx d St, (if v ∈ j.1 then
        d v (St.parR v) / (∑ u ∈ j.1, d u (St.parR u)) * St.aF (t j) else 0) = 0 :=
      fun j => if_neg (hex j)
    simp only [this, Finset.sum_const_zero, le_refl, true_and]
    split_ifs <;> first | exact le_refl _ | exact I_d_nonneg hd _ _

end Frag

section IS
variable (m : ℕ) (b f : Fin n → ℝ)

noncomputable def I_prefLt (v : Fin n) : ℝ := ∑ u ∈ univ.filter (fun u : Fin n => u < v), b u

lemma I_prefix_eq (v : Fin n) : prefixB b v = I_prefLt b v + b v := by
  unfold prefixB I_prefLt
  have : univ.filter (fun u : Fin n => u ≤ v) = insert v (univ.filter (fun u : Fin n => u < v)) := by
    ext u; simp [le_iff_lt_or_eq, or_comm]
  rw [this, Finset.sum_insert (by simp), add_comm]

lemma I_prefix_le_prefLt (hb : ∀ w, 0 ≤ b w) {u v : Fin n} (huv : u < v) :
    prefixB b u ≤ I_prefLt b v :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun w hw => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact lt_of_le_of_lt hw huv)
    (fun w _ _ => hb w)

lemma I_prefix_le_total (hb : ∀ w, 0 ≤ b w) (v : Fin n) : prefixB b v ≤ ∑ u, b u :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hb w)

lemma I_prefLt_nonneg (hb : ∀ w, 0 ≤ b w) (v : Fin n) : 0 ≤ I_prefLt b v :=
  Finset.sum_nonneg fun w _ => hb w

lemma I_ipt_eq (hb : ∀ w, 0 ≤ b w) (k : Fin (2 ^ m)) (v : Fin n)
    (h1 : ((k : ℝ) + 1) * (∑ u, b u) / 2 ^ m ≤ prefixB b v)
    (h2 : I_prefLt b v < ((k : ℝ) + 1) * (∑ u, b u) / 2 ^ m) : ipt m b k = some v := by
  unfold ipt
  simp only
  have hv : v ∈ univ.filter (fun w : Fin n => ((k : ℝ) + 1) * (∑ u, b u) / 2 ^ m ≤ prefixB b w) := by
    simp [h1]
  rw [dif_pos ⟨v, hv⟩]
  congr 1
  refine le_antisymm (Finset.min'_le _ _ hv) (Finset.le_min' _ _ _ fun w hw => ?_)
  by_contra hwv
  push Not at hwv
  have := I_prefix_le_prefLt b hb hwv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  linarith

lemma I_count (hb : ∀ w, 0 ≤ b w) (hB : 0 < ∑ u, b u) (v : Fin n) :
    b v * 2 ^ m / (∑ u, b u) - 1 ≤
      ((univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card : ℝ) := by
  set B := ∑ u, b u
  set x1 := I_prefLt b v * 2 ^ m / B
  set x2 := prefixB b v * 2 ^ m / B
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hx1 : 0 ≤ x1 := div_nonneg (mul_nonneg (I_prefLt_nonneg b hb v) h2m.le) hB.le
  have hx2 : x2 ≤ 2 ^ m := by
    rw [div_le_iff₀ hB, mul_comm]
    exact mul_le_mul_of_nonneg_left (I_prefix_le_total b hb v) h2m.le
  have hx2' : x2 = x1 + b v * 2 ^ m / B := by
    simp only [x1, x2]; rw [I_prefix_eq]; ring
  have hsub : Finset.Ico ⌊x1⌋₊ ⌊x2⌋₊ ⊆
      (univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).map Fin.valEmbedding := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hk2m : k < 2 ^ m := by
      have := Nat.floor_le_of_le (n := 2 ^ m) (by exact_mod_cast hx2 : x2 ≤ ((2 ^ m : ℕ) : ℝ))
      omega
    refine Finset.mem_map.mpr ⟨⟨k, hk2m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have hka : (k : ℝ) + 1 ≤ x2 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ⌊x2⌋₊ := by exact_mod_cast hk2
      push_cast at this
      have hbv : 0 ≤ b v * 2 ^ m / B := div_nonneg (mul_nonneg (hb v) h2m.le) hB.le
      have hx2nn : 0 ≤ x2 := by rw [hx2']; linarith
      exact this.trans (Nat.floor_le hx2nn)
    have hkb : x1 < (k : ℝ) + 1 := by
      have := Nat.lt_floor_add_one x1
      have h' : (⌊x1⌋₊ : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    apply I_ipt_eq m b hb
    · simp only [Fin.val_mk]
      rw [div_le_iff₀ h2m]
      have := (le_div_iff₀ hB).mp hka
      linarith
    · simp only [Fin.val_mk]
      rw [lt_div_iff₀ h2m]
      have := (div_lt_iff₀ hB).mp hkb
      linarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Nat.card_Ico] at hcard
  have hc : (⌊x2⌋₊ : ℝ) - ⌊x1⌋₊ ≤
      ((univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card : ℝ) := by
    rcases le_total ⌊x1⌋₊ ⌊x2⌋₊ with h | h
    · have := (Nat.cast_le (α := ℝ)).mpr hcard
      rw [Nat.cast_sub h] at this; exact this
    · have : (⌊x2⌋₊ : ℝ) ≤ ⌊x1⌋₊ := by exact_mod_cast h
      linarith [(Nat.cast_nonneg (α := ℝ) (univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card)]
  have := Nat.sub_one_lt_floor x2
  have := Nat.floor_le hx1
  linarith

lemma I_pmass_ge (hb : ∀ w, 0 ≤ b w) (hB : 0 < ∑ u, b u) (v : Fin n) :
    b v / (∑ u, b u) - 1 / 2 ^ m ≤ pmass m b v := by
  unfold pmass
  have h := I_count m b hb hB v
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  rw [le_div_iff₀ h2m]
  have : (b v / (∑ u, b u) - 1 / 2 ^ m) * 2 ^ m = b v * 2 ^ m / (∑ u, b u) - 1 := by
    field_simp
  rw [this]; exact h

lemma I_ival_eq (k : Fin (2 ^ m)) :
    ival m b f k = ∑ v, if ipt m b k = some v then f v / pmass m b v else 0 := by
  unfold ival
  rcases h : ipt m b k with _ | w
  · simp
  · simp

lemma I_ival_mean (hpos : ∀ v, pmass m b v ≠ 0) :
    MTSPSMP.tmean (ival m b f) = ∑ v, f v := by
  unfold MTSPSMP.tmean
  simp_rw [I_ival_eq]
  rw [Finset.sum_comm]
  have : ∀ v, (∑ k : Fin (2 ^ m), if ipt m b k = some v then f v / pmass m b v else 0) =
      f v * 2 ^ m := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hp := hpos v
    unfold pmass at hp ⊢
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hc : ((univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card : ℝ) ≠ 0 := by
      intro h; apply hp; rw [h, zero_div]
    field_simp
  simp_rw [this]
  rw [← Finset.sum_mul]
  push_cast
  field_simp

lemma I_ival_nonneg (hf : ∀ v, 0 ≤ f v) (k : Fin (2 ^ m)) : 0 ≤ ival m b f k := by
  unfold ival
  rcases ipt m b k with _ | w
  · exact le_refl _
  · exact div_nonneg (hf w) (by unfold pmass; positivity)

lemma I_ival_le {C : ℝ} (hC : 0 ≤ C) (hf : ∀ v, f v ≤ C * pmass m b v) (k : Fin (2 ^ m)) :
    ival m b f k ≤ C := by
  unfold ival
  split
  · rename_i w _
    have hp : 0 ≤ pmass m b w := by unfold pmass; positivity
    rcases hp.lt_or_eq with hp | hp
    · rw [div_le_iff₀ hp]; exact hf w
    · rw [← hp, div_zero]; exact hC
  · exact hC

end IS

lemma I_lg_pos (n : ℕ) : 1 ≤ lg n := by
  unfold lg
  exact Nat.succ_le_of_lt (Nat.clog_pos one_lt_two (by omega))

lemma I_npow_ge_one {x : ℝ} (hx : 0 ≤ x) : 1 ≤ npow n x := by
  unfold npow
  exact one_le_zpow₀ (by norm_num) (Int.ceil_nonneg (mul_nonneg hx (Nat.cast_nonneg _)))

lemma I_npow_pos (x : ℝ) : 0 < npow n x := by
  unfold npow; exact zpow_pos (by norm_num) _

lemma I_npow_mono {x y : ℝ} (hxy : x ≤ y) : npow n x ≤ npow n y := by
  unfold npow
  exact zpow_le_zpow_right₀ (by norm_num)
    (Int.ceil_mono (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)))

lemma I_npow_sq {x : ℝ} (hx : x ≤ 1 / 2) : npow n x ^ 2 ≤ (2 : ℝ) ^ (lg n + 1) := by
  unfold npow
  set k := ⌈x * (Nat.clog 2 n : ℝ)⌉
  have hcl : (Nat.clog 2 n : ℝ) ≤ lg n := by
    unfold lg; exact_mod_cast Nat.clog_mono_right 2 (by omega : n ≤ n + 2)
  have hcl0 : (0 : ℝ) ≤ Nat.clog 2 n := Nat.cast_nonneg _
  have hk : (k : ℝ) < x * (Nat.clog 2 n : ℝ) + 1 := Int.ceil_lt_add_one _
  have hk2 : (2 * k : ℝ) < (lg n : ℝ) + 2 := by
    have : x * (Nat.clog 2 n : ℝ) ≤ 1 / 2 * lg n := by
      rcases le_total 0 x with h0 | h0
      · exact mul_le_mul hx hcl hcl0 (by norm_num)
      · have : x * (Nat.clog 2 n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hcl0
        have : (0 : ℝ) ≤ 1 / 2 * lg n := by positivity
        linarith
    linarith
  have hk2' : 2 * k ≤ ((lg n + 1 : ℕ) : ℤ) := by
    have : (2 * k : ℤ) < (lg n : ℤ) + 2 := by exact_mod_cast hk2
    push_cast; omega
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ (by norm_num)
  rw [mul_comm]; exact_mod_cast hk2'

lemma I_pow_big : ∀ c : ℕ, 20 ≤ c → (32 * c + 1) ^ 2 ≤ 2 ^ (c + 1) := by
  intro c hc
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    rw [pow_succ]
    have : (32 * (c + 1) + 1) ^ 2 ≤ (32 * c + 1) ^ 2 * 2 := by nlinarith
    exact this.trans (Nat.mul_le_mul_right 2 ih)

lemma I_mA_big (hc : 20 ≤ lg n) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    2 * (n : ℝ) * (2 * (npow n x * 16 * lg n) + 1) ≤ (2 : ℝ) ^ (2 * lg n + 2) := by
  have hn : (n : ℝ) + 2 ≤ 2 ^ lg n := by
    unfold lg; exact_mod_cast Nat.le_pow_clog one_lt_two (n + 2)
  have hN1 := I_npow_ge_one (n := n) hx0
  have hN2 := I_npow_sq (n := n) hx
  have hbig : ((32 * lg n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (lg n + 1) := by
    exact_mod_cast I_pow_big (lg n) hc
  push_cast at hbig
  set N := npow n x
  set c : ℝ := (lg n : ℝ)
  set Y : ℝ := 2 ^ (lg n + 1)
  have hY : (2 : ℝ) ^ (2 * lg n + 2) = Y * Y := by simp only [Y]; rw [← pow_add]; ring_nf
  have hY2 : Y = 2 * 2 ^ lg n := by simp only [Y]; rw [pow_succ]; ring
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hNc : 32 * N * c + 1 ≤ Y := by
    rcases le_total N (32 * c + 1) with h | h
    · nlinarith
    · nlinarith
  rw [hY]
  have h2n : 2 * (n : ℝ) ≤ Y := by rw [hY2]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc 2 * (n : ℝ) * (2 * (N * 16 * c) + 1) = 2 * (n : ℝ) * (32 * N * c + 1) := by ring
    _ ≤ Y * Y := mul_le_mul h2n hNc (by positivity) (by linarith)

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

lemma I_lg_big (hn : 2 ^ 20 ≤ n) : 20 ≤ lg n := by
  by_contra h
  push Not at h
  have h1 : n + 2 ≤ 2 ^ lg n := by unfold lg; exact Nat.le_pow_clog one_lt_two (n + 2)
  have h2 : 2 ^ lg n ≤ 2 ^ 19 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma I_prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (p : A → Prop) :
    prob (fun x : A × B => p x.1) = prob p := by
  unfold prob
  have : (univ.filter (fun x : A × B => p x.1)) = (univ.filter p) ×ˢ (univ : Finset B) := by
    ext x; simp
  rw [this, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma I_dS_nonneg (hd : DoublingMST.IsMetric d) (S : Finset (Fin n)) (v : Fin n) : 0 ≤ dS d S v := by
  unfold dS
  split_ifs with h
  · exact Finset.le_inf' _ _ fun x _ => I_d_nonneg hd _ _
  · exact le_refl _

theorem Ahat_acc_pf {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ}
    (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful Mhat)
    (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St)
    (ωc : ΩC P n) :
    prob (fun ωe : ΩE P n => ¬ |AhatAlg P d Mhat im St ωc ωe.1 - im.A St ωc| ≤ P.ε * Mhat) ≤ 1 / 24 := by
  obtain ⟨a, ha, haa, hPstd⟩ := hP.hstd
  have hε := hP.hε
  obtain ⟨hRdef, hR, hpar, hσ, z, hz, htree⟩ := I_outcome_run hSt
  obtain ⟨hroot, htpar, -⟩ := I_ftree_spec (d := d) St.Sroot z hz
  rw [← htree] at hroot htpar
  have hroot' : St.tree.root ∈ St.Sroot := hroot ▸ hz
  have htpar' : ∀ v, v ∉ St.Sroot → St.tree.par v = St.parR v := fun v hv => by
    rw [htpar v hv, hpar]
  have hM0 := I_mst_nonneg hd
  have hMh0 : 0 ≤ Mhat := hM0.trans hM1

  have hn' : (Par.std P.ε a).n0 ≤ n := by rw [hPstd] at hn; exact hn
  have hn20 : 2 ^ 20 ≤ n := I_n_big hε hP.hε7 ha haa hn'
  have hlg := I_lg_big hn20
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ha0 : P.a0 = a * 10 ^ (⌈1 / P.ε⌉₊ + 2) := congrArg Par.a0 hPstd
  have hmA : P.mA n = 2 * lg n + 2 := congrFun (congrArg Par.mA hPstd) n
  have hsA : P.sA n = ⌈npow n (2 * a * 10 ^ (⌈1 / P.ε⌉₊ + 2)) / P.ε ^ 2⌉₊ * 2000 * lg n ^ 2 :=
    congrFun (congrArg Par.sA hPstd) n
  have ha0nn : 0 ≤ P.a0 := by rw [ha0]; positivity
  have ha0half : P.a0 ≤ 1 / 2 := by
    rw [ha0]
    calc a * 10 ^ (⌈1 / P.ε⌉₊ + 2) ≤ amax P.ε * 10 ^ (⌈1 / P.ε⌉₊ + 2) :=
          mul_le_mul_of_nonneg_right haa (by positivity)
      _ = 1 / 10 ^ 6 := by unfold amax; field_simp
      _ ≤ 1 / 2 := by norm_num

  have hσnn : 0 ≤ St.σ := by rw [hσ]; exact div_nonneg (mul_nonneg hε.le hMh0) (by positivity)
  set Δ := im.cells St ωc
  set t := im.short St ωc
  have haF : ∀ j, 0 ≤ St.aF (t j) ∧ St.aF (t j) ≤ I_W Δ St j := fun j =>
    I_aF_bounds Δ St hR hpar hroot' htpar' hσnn j (him.short_adm ωb St hSt ωc j)
  set fv := Δ.fA d St t
  have hfsum : ∑ v, fv v = im.A St ωc := I_fA_sum Δ St hd hR hpar t
  have hfb : ∀ v, 0 ≤ fv v ∧ fv v ≤ if v ∉ St.Sroot then d v (St.parR v) else 0 :=
    I_fA_le Δ St hd hR hpar t haF
  have hfdS : ∀ v, fv v ≤ dS d St.Sroot v := by
    intro v
    have h := (hfb v).2
    by_cases hv : v ∈ St.Sroot
    · rw [if_neg (fun h' => h' hv)] at h; exact h.trans (I_dS_nonneg hd _ _)
    · rw [if_pos hv, hpar] at h; exact h.trans (I_parR_le_dS hd hR hv)
  have hA0 : 0 ≤ im.A St ωc := by rw [← hfsum]; exact Finset.sum_nonneg fun v _ => (hfb v).1
  have hA_le : im.A St ωc ≤ DoublingMST.mstWeight d := by
    rw [← hfsum]
    calc ∑ v, fv v ≤ ∑ v, (if v ∉ St.Sroot then d v (St.parR v) else 0) :=
          Finset.sum_le_sum fun v _ => (hfb v).2
      _ = ∑ v ∈ univ.filter (fun v => v ∉ St.Sroot), d v (parR d St.Sroot v) := by
          rw [Finset.sum_filter, hpar]
      _ ≤ _ := I_sum_parR_le_mst hd hR
  rcases hMh0.lt_or_eq with hMpos | hMz
  swap
  ·
    have hAz : im.A St ωc = 0 := le_antisymm (hA_le.trans (hM1.trans hMz.symm.le)) hA0
    have hfz : ∀ v, fv v = 0 := by
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => (hfb v).1)).mp (hfsum.trans hAz)
      exact this v (Finset.mem_univ _)
    have hAh : ∀ u, AhatAlg P d Mhat im St ωc u = 0 := by
      intro u
      unfold AhatAlg Ahat
      have : ∀ k, ival (P.mA n) (fun v => dS d St.Sroot v + Mhat / n) fv k = 0 := by
        intro k; unfold ival; split
        · rw [hfz, zero_div]
        · rfl
      have hs : ∑ i, ival (P.mA n) (fun v => dS d St.Sroot v + Mhat / n) fv (u i) = 0 :=
        Finset.sum_eq_zero fun i _ => this (u i)
      show (∑ i, ival (P.mA n) (fun v => dS d St.Sroot v + Mhat / n) fv (u i)) / (P.sA n) = 0
      rw [hs, zero_div]
    refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; norm_num)
    intro ωe h
    apply h
    rw [hAh, hAz, ← hMz]; simp

  set b : Fin n → ℝ := fun v => dS d St.Sroot v + Mhat / n with hbdef
  set m := P.mA n
  set r := P.sA n
  set L := npow n P.a0 * 16 * lg n
  have hb0 : ∀ v, 0 ≤ b v := fun v => add_nonneg (I_dS_nonneg hd _ _) (div_nonneg hMh0 hnpos.le)
  have hbM : ∀ v, Mhat / n ≤ b v := fun v => le_add_of_nonneg_left (I_dS_nonneg hd _ _)
  have hsumdS : ∑ v, dS d St.Sroot v ≤ 2 * L * DoublingMST.mstWeight d := by
    obtain ⟨-, -, h, -⟩ := hb
    rw [hRdef]; exact h
  have hL0 : 0 ≤ L := by have := I_npow_pos (n := n) P.a0; positivity
  have hBeq : ∑ v, b v = ∑ v, dS d St.Sroot v + Mhat := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  set B := ∑ v, b v
  have hB_le : B ≤ (2 * L + 1) * Mhat := by
    rw [hBeq]; nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 2 * L)]
  have hBpos : 0 < B := by rw [hBeq]; linarith [Finset.sum_nonneg fun v (_ : v ∈ univ) => I_dS_nonneg hd St.Sroot v]
  have hmbig : 2 * (n : ℝ) * (2 * L + 1) ≤ 2 ^ m := by
    simp only [m, hmA, L]; exact I_mA_big hlg ha0nn ha0half
  have hpm : ∀ v, b v / (2 * B) ≤ pmass m b v := by
    intro v
    have h1 := I_pmass_ge m b hb0 hBpos v
    have key : 2 * B ≤ b v * 2 ^ m := by
      calc 2 * B ≤ 2 * ((2 * L + 1) * Mhat) := by linarith
        _ = Mhat / n * (2 * n * (2 * L + 1)) := by field_simp
        _ ≤ b v * 2 ^ m := mul_le_mul (hbM v) hmbig (by positivity) (hb0 v)
    have h2 : 1 / (2 : ℝ) ^ m ≤ b v / (2 * B) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h3 : b v / (2 * B) = b v / B - b v / (2 * B) := by field_simp; ring
    linarith
  have hpmpos : ∀ v, pmass m b v ≠ 0 := fun v =>
    (lt_of_lt_of_le (div_pos (lt_of_lt_of_le (by positivity) (hbM v)) (by positivity)) (hpm v)).ne'
  have hfC : ∀ v, fv v ≤ 2 * B * pmass m b v := by
    intro v
    calc fv v ≤ b v := (hfdS v).trans (le_add_of_nonneg_right (by positivity))
      _ = 2 * B * (b v / (2 * B)) := by field_simp
      _ ≤ 2 * B * pmass m b v := mul_le_mul_of_nonneg_left (hpm v) (by positivity)
  have hival0 := I_ival_nonneg m b fv (fun v => (hfb v).1)
  have hivalC := I_ival_le m b fv (by positivity : 0 ≤ 2 * B) hfC
  have hmean : MTSPSMP.tmean (ival m b fv) = im.A St ωc := (I_ival_mean m b fv hpmpos).trans hfsum

  have hrpos : 0 < r := by
    simp only [r, hsA]
    refine Nat.mul_pos (Nat.mul_pos (Nat.ceil_pos.mpr ?_) (by norm_num)) (pow_pos (I_lg_pos n) 2)
    exact div_pos (lt_of_lt_of_le one_pos (I_npow_ge_one (by positivity))) (by positivity)
  have hK : 0 < 2 ^ m := by positivity
  have hcheb := MTSPSMP.cheb_mean (2 ^ m) r hK hrpos (ival m b fv) (P.ε * Mhat) (by positivity)
  have htvar := MTSPSMP.tvar_le_mul_mean (2 ^ m) hK (ival m b fv) (2 * B) hival0 hivalC
  rw [hmean] at htvar hcheb

  have hpar_ineq : 48 * (2 * L + 1) ≤ (r : ℝ) * P.ε ^ 2 := by
    have h2a : 2 * a * 10 ^ (⌈1 / P.ε⌉₊ + 2) = 2 * P.a0 := by rw [ha0]; ring
    have hr : (r : ℝ) = ⌈npow n (2 * P.a0) / P.ε ^ 2⌉₊ * 2000 * (lg n : ℝ) ^ 2 := by
      simp only [r, hsA, h2a]; push_cast; ring
    have hceil := Nat.le_ceil (npow n (2 * P.a0) / P.ε ^ 2)
    set N2 := npow n (2 * P.a0)
    have hN := I_npow_mono (n := n) (by linarith : P.a0 ≤ 2 * P.a0)
    have hN1 := I_npow_ge_one (n := n) ha0nn
    have hlg1 : (1 : ℝ) ≤ lg n := by exact_mod_cast I_lg_pos n
    have hε2 : 0 < P.ε ^ 2 := by positivity
    have hrε : N2 * 2000 * (lg n : ℝ) ^ 2 ≤ (r : ℝ) * P.ε ^ 2 := by
      rw [hr]
      have : N2 = N2 / P.ε ^ 2 * P.ε ^ 2 := by field_simp
      calc N2 * 2000 * (lg n : ℝ) ^ 2 = N2 / P.ε ^ 2 * P.ε ^ 2 * 2000 * (lg n : ℝ) ^ 2 := by
            rw [← this]
        _ ≤ ⌈N2 / P.ε ^ 2⌉₊ * P.ε ^ 2 * 2000 * (lg n : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    simp only [L]
    nlinarith [mul_le_mul_of_nonneg_right hN (by positivity : (0 : ℝ) ≤ lg n),
      mul_le_mul_of_nonneg_left hlg1 (by have := I_npow_pos (n := n) (2 * P.a0); positivity :
        (0 : ℝ) ≤ N2 * lg n)]

  have h24 : 24 * MTSPSMP.tvar (ival m b fv) ≤ (r : ℝ) * (P.ε * Mhat) ^ 2 := by
    have h1 : 2 * B * im.A St ωc ≤ 2 * ((2 * L + 1) * Mhat) * Mhat :=
      mul_le_mul (by linarith) (hA_le.trans hM1) hA0 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hpar_ineq (by positivity : (0 : ℝ) ≤ Mhat ^ 2)]
  refine (I_prob_fst (fun u : Tup m r => ¬ |AhatAlg P d Mhat im St ωc u - im.A St ωc| ≤ P.ε * Mhat)).trans_le ?_
  unfold prob
  have hcardT : (Fintype.card (Tup m r) : ℝ) = ((2 ^ m : ℕ) : ℝ) ^ r := by
    simp [Tup, Fintype.card_fun, Fintype.card_fin]
  rw [hcardT, div_le_iff₀ (by positivity)]
  have hKr : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) ^ r := by positivity
  have hden : (0 : ℝ) < r * (P.ε * Mhat) ^ 2 := by positivity
  have hfin2 : ((2 ^ m : ℕ) : ℝ) ^ r * MTSPSMP.tvar (ival m b fv) / (r * (P.ε * Mhat) ^ 2) ≤
      1 / 24 * ((2 ^ m : ℕ) : ℝ) ^ r := by
    rw [div_le_iff₀ hden]
    have := mul_le_mul_of_nonneg_left h24 hKr.le
    linarith
  refine le_trans ?_ (hcheb.trans hfin2)
  refine Nat.cast_le.mpr (Finset.card_le_card fun u hu => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu ⊢
  exact hu.le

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

lemma L_sum_pi_prod {r : ℕ} (h : Fin r → α → ℝ) :
    ∑ u : Fin r → α, ∏ k, h k (u k) = ∏ k, ∑ x, h k x := (Fintype.prod_sum h).symm

lemma L_sum_coord {r : ℕ} (h : α → ℝ) (i : Fin r) :
    ∑ u : Fin r → α, h (u i) = (Fintype.card α : ℝ) ^ (r - 1) * ∑ x, h x := by
  have e : ∀ u : Fin r → α, h (u i) = ∏ k, (if k = i then h (u k) else 1) := by
    intro u; rw [prod_ite_eq' univ i]; simp
  simp_rw [e]
  rw [L_sum_pi_prod (fun k x => if k = i then h x else 1)]
  have : ∀ k, (∑ x : α, if k = i then h x else 1) =
      if k = i then ∑ x, h x else (Fintype.card α : ℝ) := by
    intro k; split_ifs <;> simp
  simp_rw [this]
  rw [prod_ite, filter_eq' univ i, prod_const, prod_const]
  simp only [mem_univ, if_true, card_singleton, pow_one]
  have hc : (univ.filter (fun x : Fin r => ¬x = i)).card = r - 1 := by
    rw [filter_ne' univ i, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [hc, mul_comm]

lemma L_cross_zero {r : ℕ} (Y : α → ℝ) (hY : ∑ x, Y x = 0) (i j : Fin r) (hij : i ≠ j) :
    ∑ u : Fin r → α, Y (u i) * Y (u j) = 0 := by
  have e : ∀ u : Fin r → α, Y (u i) * Y (u j) =
      ∏ k, ((if k = i then Y (u k) else 1) * (if k = j then Y (u k) else 1)) := by
    intro u
    rw [prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
    simp
  simp_rw [e]
  rw [L_sum_pi_prod (fun k x => (if k = i then Y x else 1) * (if k = j then Y x else 1))]
  apply prod_eq_zero (mem_univ i)
  simp [hij, hY]

lemma L_second_moment {r : ℕ} (Y : α → ℝ) (hY : ∑ x, Y x = 0) :
    ∑ u : Fin r → α, (∑ i, Y (u i)) ^ 2 =
      r * ((Fintype.card α : ℝ) ^ (r - 1) * ∑ x, Y x ^ 2) := by
  have e : ∀ u : Fin r → α, (∑ i, Y (u i)) ^ 2 = ∑ i, ∑ j, Y (u i) * Y (u j) := by
    intro u; rw [sq, sum_mul_sum]
  simp_rw [e]
  rw [sum_comm]
  have h2 : ∀ i : Fin r, ∑ u : Fin r → α, ∑ j, Y (u i) * Y (u j) =
      ∑ u : Fin r → α, Y (u i) ^ 2 := by
    intro i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    rw [sum_eq_zero (fun j hj => L_cross_zero Y hY i j (ne_of_mem_erase hj).symm), add_zero]
    simp [sq]
  simp_rw [h2, L_sum_coord (fun x => Y x ^ 2)]
  simp

noncomputable def L_cnt {s : ℕ} (u : Fin s → α) (S : Finset α) : ℕ :=
  (univ.filter (fun i => u i ∈ S)).card

lemma L_cnt_eq {s : ℕ} (u : Fin s → α) (S : Finset α) :
    (L_cnt u S : ℝ) = ∑ i, (if u i ∈ S then (1 : ℝ) else 0) := by
  unfold L_cnt
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma L_sum_ind (S : Finset α) : ∑ x : α, (if x ∈ S then (1 : ℝ) else 0) = S.card := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]

lemma L_count_sum {s : ℕ} (S : Finset α) :
    ∑ u : Fin s → α, (L_cnt u S : ℝ) = s * ((Fintype.card α : ℝ) ^ (s - 1) * S.card) := by
  simp_rw [L_cnt_eq]
  rw [sum_comm]
  simp_rw [L_sum_coord (fun x => if x ∈ S then (1 : ℝ) else 0), L_sum_ind]
  simp

lemma L_count_mean {s : ℕ} (hs : 0 < s) [Nonempty α] (S : Finset α) :
    ∑ u : Fin s → α, (Fintype.card α : ℝ) / s * (L_cnt u S : ℝ) =
      (Fintype.card α : ℝ) ^ s * S.card := by
  rw [← mul_sum, L_count_sum]
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hKs : (Fintype.card α : ℝ) ^ s = Fintype.card α * (Fintype.card α : ℝ) ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hKs]; field_simp

lemma L_count_sq {s : ℕ} (hs : 0 < s) [Nonempty α] (S : Finset α) :
    ∑ u : Fin s → α, ((Fintype.card α : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 ≤
      (Fintype.card α : ℝ) ^ s * (Fintype.card α * S.card / s) := by
  have hK : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card α : ℝ) with hKdef
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  set p : ℝ := S.card / K
  set Y : α → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - p with hY
  have hYs : ∑ x, Y x = 0 := by
    simp only [hY, sum_sub_distrib, L_sum_ind, sum_const, card_univ, nsmul_eq_mul, p]
    rw [← hKdef]; field_simp; ring
  have hY2 : ∑ x, Y x ^ 2 ≤ S.card := by
    have e : ∀ x, Y x ^ 2 = (1 - 2 * p) * (if x ∈ S then (1 : ℝ) else 0) + p ^ 2 := by
      intro x; simp only [hY]; split_ifs <;> ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, L_sum_ind, sum_const, card_univ, nsmul_eq_mul, ← hKdef]
    have hp : p * K = S.card := by simp only [p]; field_simp
    have hp0 : 0 ≤ p := by positivity
    nlinarith
  have hrew : ∀ u : Fin s → α, K / s * (L_cnt u S : ℝ) - S.card = K / s * ∑ i, Y (u i) := by
    intro u
    simp only [hY, sum_sub_distrib, L_cnt_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, p]
    field_simp
  simp_rw [hrew, mul_pow]
  rw [← mul_sum, L_second_moment Y hYs]
  have hKs : K ^ s = K * K ^ (s - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hKs]
  have h0 : (0 : ℝ) ≤ K ^ (s - 1) := by positivity
  calc (K / s) ^ 2 * (s * (K ^ (s - 1) * ∑ x, Y x ^ 2))
      = K * K ^ (s - 1) * (K * (∑ x, Y x ^ 2) / s) := by field_simp
    _ ≤ K * K ^ (s - 1) * (K * S.card / s) := by gcongr

end LProb

section LCheb
variable {β : Type*} [Fintype β]

noncomputable def L_mean (Y : β → ℝ) : ℝ := (∑ x, Y x) / Fintype.card β

noncomputable def L_var (Y : β → ℝ) : ℝ := (∑ x, (Y x - L_mean Y) ^ 2) / Fintype.card β

lemma L_var_le [Nonempty β] (Y : β → ℝ) (c : ℝ) :
    L_var Y ≤ (∑ x, (Y x - c) ^ 2) / Fintype.card β := by
  have hK : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  unfold L_var
  apply div_le_div_of_nonneg_right _ hK.le
  set μ := L_mean Y
  have hμ : ∑ x, (Y x - μ) = 0 := by
    simp only [μ, L_mean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp; ring
  have e : ∀ x, (Y x - c) ^ 2 = (Y x - μ) ^ 2 + 2 * (μ - c) * (Y x - μ) + (μ - c) ^ 2 := by
    intro x; ring
  simp_rw [e]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hμ]
  have : 0 ≤ ∑ x : β, (μ - c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem L_cheb [Nonempty β] (r : ℕ) (hr : 0 < r) (Y : β → ℝ) (a : ℝ) (ha : 0 < a) :
    ((univ.filter (fun w : Fin r → β => a ≤ |(∑ i, Y (w i)) / r - L_mean Y|)).card : ℝ) ≤
      (Fintype.card β : ℝ) ^ r * L_var Y / (r * a ^ 2) := by
  have hK' : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set μ := L_mean Y
  set Z : β → ℝ := fun x => Y x - μ with hZdef
  have hZsum : ∑ x, Z x = 0 := by
    simp only [hZdef, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, μ, L_mean]
    field_simp; ring
  have hZ : ∀ w : Fin r → β, (∑ i, Y (w i)) / r - μ = (∑ i, Z (w i)) / r := by
    intro w
    simp only [hZdef, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hsm := L_second_moment (r := r) Z hZsum
  set S := univ.filter (fun w : Fin r → β => a ≤ |(∑ i, Y (w i)) / r - μ|)
  have hmark : (S.card : ℝ) * (r * a) ^ 2 ≤ ∑ w : Fin r → β, (∑ i, Z (w i)) ^ 2 := by
    calc (S.card : ℝ) * (r * a) ^ 2 = ∑ _w ∈ S, (r * a) ^ 2 := by simp
      _ ≤ ∑ w ∈ S, (∑ i, Z (w i)) ^ 2 := by
          apply sum_le_sum
          intro w hw
          have hw' := (mem_filter.mp hw).2
          rw [hZ w, abs_div, abs_of_pos hr', le_div_iff₀ hr'] at hw'
          rw [← sq_abs (∑ i, Z (w i))]
          exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hvar : (∑ x, Z x ^ 2) = Fintype.card β * L_var Y := by
    simp only [L_var, hZdef, μ]; field_simp
  rw [hsm, hvar] at hmark
  have hKr : (Fintype.card β : ℝ) ^ (r - 1) * Fintype.card β = (Fintype.card β : ℝ) ^ r := by
    rw [← pow_succ]; congr 1; omega
  rw [le_div_iff₀ (by positivity)]
  calc (S.card : ℝ) * (r * a ^ 2) = (S.card : ℝ) * (r * a) ^ 2 / r := by field_simp
    _ ≤ r * ((Fintype.card β : ℝ) ^ (r - 1) * (Fintype.card β * L_var Y)) / r := by gcongr
    _ = (Fintype.card β : ℝ) ^ r * L_var Y := by rw [← hKr]; field_simp

lemma L_prob_snd {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] (p : B → Prop) :
    prob (fun x : A × B => p x.2) = prob p := by
  unfold prob
  have : (univ.filter (fun x : A × B => p x.2)) = (univ : Finset A) ×ˢ (univ.filter p) := by
    ext x; simp
  rw [this, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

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

lemma L_inMIS_eq_true {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (π : Equiv.Perm (Fin m))
    (v : Fin m) :
    RandomGreedyMIS.inMIS G π v = true ↔
      ∀ w, G.Adj v w → π w < π v → RandomGreedyMIS.inMIS G π w = false := by
  rw [RandomGreedyMIS.inMIS]
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h w hw hlt
    have := h w
    rw [dif_pos ⟨hw, hlt⟩] at this
    simpa using this
  · intro h w
    split_ifs with hw
    · simpa using h w hw.1 hw.2
    · rfl

variable {N : ℕ}

theorem L_gm_isMatching (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin H.edgeFinset.card)) : IsMatching H (RandomGreedyMIS.GM H σ) := by
  constructor
  · intro f hf
    obtain ⟨i, -, rfl⟩ := mem_image.1 hf
    exact SimpleGraph.mem_edgeFinset.1 (RandomGreedyMIS.edgeEnum H i).2
  · intro f hf g hg hfg x hxf hxg
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hf
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hg
    have hij : i ≠ j := fun h => hfg (h ▸ rfl)
    have hi' := (mem_filter.1 hi).2
    have hj' := (mem_filter.1 hj).2
    have hadj : (RandomGreedyMIS.lineGraph H).Adj i j := ⟨hij, x, hxf, hxg⟩
    rcases lt_or_gt_of_ne (σ.injective.ne hij) with h | h
    · have := (L_inMIS_eq_true (RandomGreedyMIS.lineGraph H) σ j).1 hj' i hadj.symm h
      rw [hi'] at this; exact Bool.noConfusion this
    · have := (L_inMIS_eq_true (RandomGreedyMIS.lineGraph H) σ i).1 hi' j hadj h
      rw [hj'] at this; exact Bool.noConfusion this

theorem L_gm_maximal (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin H.edgeFinset.card)) :
    ∀ f ∈ H.edgeSet, ∃ g ∈ RandomGreedyMIS.GM H σ, ∃ x, x ∈ f ∧ x ∈ g := by
  intro f hf
  have hf' : f ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 hf
  set i := (RandomGreedyMIS.edgeEnum H).symm ⟨f, hf'⟩ with hi
  have hei : ((RandomGreedyMIS.edgeEnum H i : H.edgeFinset) : Sym2 (Fin N)) = f := by simp [hi]
  by_cases h : RandomGreedyMIS.inMIS (RandomGreedyMIS.lineGraph H) σ i = true
  · refine ⟨f, mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩, hei⟩, ?_⟩
    induction f using Sym2.ind with
    | h a b => exact ⟨a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b⟩
  · rw [L_inMIS_eq_true] at h
    push Not at h
    obtain ⟨w, hadj, -, hw⟩ := h
    simp only [Bool.not_eq_false] at hw
    obtain ⟨-, x, hx1, hx2⟩ := hadj
    exact ⟨_, mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩, rfl⟩, x, hei ▸ hx1, hx2⟩

noncomputable def L_nonIso (G : SimpleGraph (Fin N)) : Finset (Fin N) :=
  univ.filter (fun u => ∃ v, G.Adj u v)

noncomputable def L_matched (M : Finset (Sym2 (Fin N))) : Finset (Fin N) :=
  univ.filter (fun x => ∃ e ∈ M, x ∈ e)

lemma L_matched_card_le (M : Finset (Sym2 (Fin N))) : (L_matched M).card ≤ 2 * M.card := by
  let F : Sym2 (Fin N) → Finset (Fin N) := fun e => univ.filter (· ∈ e)
  have hsub : L_matched M ⊆ M.biUnion F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.2 ⟨e, he, by simp [F, hxe]⟩
  have hF : ∀ e ∈ M, (F e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | h a b =>
      calc (F s(a, b)).card ≤ ({a, b} : Finset (Fin N)).card := by
            apply card_le_card; intro x; simp [F]
        _ ≤ 2 := card_le_two
  calc (L_matched M).card ≤ (M.biUnion F).card := card_le_card hsub
    _ ≤ ∑ e ∈ M, (F e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ M, 2 := sum_le_sum hF
    _ = 2 * M.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma L_matched_sub {H : SimpleGraph (Fin N)} {M : Finset (Sym2 (Fin N))}
    (hM : ∀ e ∈ M, e ∈ H.edgeSet) : L_matched M ⊆ L_nonIso H := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := (mem_filter.mp hx).2
  have hE := hM e he
  simp only [L_nonIso, mem_filter, mem_univ, true_and]
  induction e using Sym2.ind with
  | h a b =>
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · exact ⟨b, hE⟩
    · exact ⟨a, hE.symm⟩

lemma L_matched_vc {H : SimpleGraph (Fin N)} {M : Finset (Sym2 (Fin N))}
    (hmax : ∀ f ∈ H.edgeSet, ∃ g ∈ M, ∃ x, x ∈ f ∧ x ∈ g) : IsVC H (L_matched M) := by
  intro x y hxy
  obtain ⟨g, hg, w, hw, hwg⟩ := hmax s(x, y) hxy
  rcases Sym2.mem_iff.1 hw with rfl | rfl
  · left; exact mem_filter.2 ⟨mem_univ _, g, hg, hwg⟩
  · right; exact mem_filter.2 ⟨mem_univ _, g, hg, hwg⟩

theorem L_gm_matched (H : SimpleGraph (Fin N)) [DecidableRel H.Adj]
    (σ : Equiv.Perm (Fin H.edgeFinset.card)) :
    matchingNumber H ≤ (L_matched (RandomGreedyMIS.GM H σ)).card ∧
      (L_matched (RandomGreedyMIS.GM H σ)).card ≤ 2 * matchingNumber H ∧
      L_matched (RandomGreedyMIS.GM H σ) ⊆ L_nonIso H := by
  have hM := L_gm_isMatching H σ
  refine ⟨?_, ?_, L_matched_sub hM.1⟩
  · obtain ⟨M0, hM0, hc⟩ := MTSPPL.exists_max_matching H
    rw [← hc]
    exact MTSPKV.matching_le_vc hM0 (L_matched_vc (L_gm_maximal H σ))
  · exact (L_matched_card_le _).trans (Nat.mul_le_mul_left 2 (MTSPPL.card_le_matchingNumber' hM))

lemma L_mu_mono {G₁ G₂ : SimpleGraph (Fin N)} (h : ∀ u v, G₁.Adj u v → G₂.Adj u v) :
    matchingNumber G₁ ≤ matchingNumber G₂ := by
  obtain ⟨M, hM, hc⟩ := MTSPPL.exists_max_matching G₁
  rw [← hc]
  refine MTSPPL.card_le_matchingNumber' ⟨fun e he => ?_, hM.2⟩
  have := hM.1 e he
  induction e using Sym2.ind with
  | h a b => exact h a b this

theorem L_konig_side (G : SimpleGraph (Fin N)) (side : Fin N → Bool)
    (hs : ∀ u v, G.Adj u v → side u ≠ side v) : ∃ C, IsVC G C ∧ C.card ≤ matchingNumber G := by
  let H' : SimpleGraph (Bool × Fin N) :=
    { Adj := fun p q => G.Adj p.2 q.2 ∧ p.1 = side p.2 ∧ q.1 = side q.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hH : ∀ a u b v, H'.Adj (a, u) (b, v) → a ≠ b := by
    rintro a u b v ⟨h1, h2, h3⟩
    simp only at h2 h3
    rw [h2, h3]; exact hs u v h1
  have hk := MTSPKV.konig H' hH
  obtain ⟨C', hC', hCc⟩ := MTSPKV.exists_vc_card H'
  refine ⟨C'.image Prod.snd, ?_, ?_⟩
  · intro u v huv
    rcases hC' (side u, u) (side v, v) ⟨huv, rfl, rfl⟩ with h | h
    · left; exact mem_image.2 ⟨_, h, rfl⟩
    · right; exact mem_image.2 ⟨_, h, rfl⟩
  ·
    let ι : Fin N → Bool × Fin N := fun x => (side x, x)
    have hvert : ∀ e' ∈ H'.edgeSet, ∀ p ∈ e', p = ι p.2 := by
      intro e' he' p hp
      induction e' using Sym2.ind with
      | h a b =>
        have hab : H'.Adj a b := he'
        rcases Sym2.mem_iff.mp hp with rfl | rfl
        · exact Prod.ext hab.2.1 rfl
        · exact Prod.ext hab.2.2 rfl
    have hback : ∀ e' ∈ H'.edgeSet, Sym2.map ι (Sym2.map Prod.snd e') = e' := by
      intro e' he'
      have hv := hvert e' he'
      induction e' using Sym2.ind with
      | h a b =>
        simp only [Sym2.map_mk]
        rw [← hv a (Sym2.mem_mk_left a b), ← hv b (Sym2.mem_mk_right a b)]
    obtain ⟨M', hM', hc'⟩ := MTSPPL.exists_max_matching H'
    have hinj : Set.InjOn (Sym2.map Prod.snd) (M' : Set (Sym2 (Bool × Fin N))) := by
      intro e he f hf hef
      rw [← hback e (hM'.1 e he), ← hback f (hM'.1 f hf), hef]
    have hMG : IsMatching G (M'.image (Sym2.map Prod.snd)) := by
      constructor
      · intro e he
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        have hE := hM'.1 e' he'
        induction e' using Sym2.ind with
        | h a b => exact hE.1
      · intro e he f hf hef x hxe hxf
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        obtain ⟨f', hf', rfl⟩ := mem_image.1 hf
        have hne : e' ≠ f' := fun h => hef (h ▸ rfl)
        obtain ⟨p, hp, hpx⟩ := Sym2.mem_map.mp hxe
        obtain ⟨q, hq, hqx⟩ := Sym2.mem_map.mp hxf
        have hp' := hvert e' (hM'.1 e' he') p hp
        have hq' := hvert f' (hM'.1 f' hf') q hq
        have : p = q := by rw [hp', hq', hpx, hqx]
        exact hM'.2 e' he' f' hf' hne p hp (this ▸ hq)
    have h1 := MTSPPL.card_le_matchingNumber' hMG
    rw [card_image_of_injOn hinj, hc'] at h1
    calc (C'.image Prod.snd).card ≤ C'.card := card_image_le
      _ = matchingNumber H' := hCc.trans hk
      _ ≤ matchingNumber G := h1

lemma L_NI_nonIso_from (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    ∀ (T : ℕ) (s : MTSPPEELE.PState (Fin N)) (f : Fin T → Fin N),
      (s.NI ⊆ L_nonIso G) → (MTSPPEELE.runFrom G T s f).NI ⊆ L_nonIso G
  | 0, _, _, h => h
  | T + 1, s, f, h => by
    apply L_NI_nonIso_from G T
    unfold MTSPPEELE.step
    split_ifs
    · exact h
    · intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact h hv
      · have : G.Adj (f 0) v := by
          have := (mem_sdiff.mp hv).1
          simpa [MTSPPEELE.nbr] using this
        simp only [L_nonIso, mem_filter, mem_univ, true_and]
        exact ⟨f 0, this.symm⟩

lemma L_NI_nonIso (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {T : ℕ} (f : Fin T → Fin N) :
    (MTSPPEELE.run G T f).NI ⊆ L_nonIso G :=
  L_NI_nonIso_from G T _ f (by simp [MTSPPEELE.init])

lemma L_mu_peelH_le (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) {T : ℕ}
    (f : Fin T → Fin N) :
    matchingNumber (peelH G pot thr f) ≤ matchingNumber (MTSPPL.delVerts G (peelX G f)) :=
  L_mu_mono fun _ _ h => ⟨h.1, fun hu => h.2.1 (mem_union_left _ hu),
    fun hv => h.2.2 (mem_union_left _ hv)⟩

lemma L_mu_le_peelH (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) {T : ℕ}
    (f : Fin T → Fin N) :
    matchingNumber (MTSPPL.delVerts G (peelX G f)) ≤
      matchingNumber (peelH G pot thr f) + (peelXp G pot thr f).card := by
  have h1 := MTSPPL.matchingNumber_delVerts (MTSPPL.delVerts G (peelX G f)) (peelXp G pot thr f)
  have h2 : matchingNumber (MTSPPL.delVerts (MTSPPL.delVerts G (peelX G f)) (peelXp G pot thr f)) ≤
      matchingNumber (peelH G pot thr f) := by
    apply L_mu_mono
    intro u v h
    refine ⟨h.1.1, ?_, ?_⟩
    · intro hu; rcases mem_union.mp hu with hu | hu
      · exact h.1.2.1 hu
      · exact h.2.1 hu
    · intro hv; rcases mem_union.mp hv with hv | hv
      · exact h.1.2.2 hv
      · exact h.2.2 hv
  omega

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

lemma L_min_ge (U c y δ : ℝ) (hc : c ≤ U) (hδ : 0 < δ) :
    c / 2 - (y - c / 2) ^ 2 / δ - δ / 4 ≤ min (U / 2) y := by
  have h1 : 0 ≤ (y - c / 2 + δ / 2) ^ 2 / δ := by positivity
  have h2 : (y - c / 2 + δ / 2) ^ 2 / δ = (y - c / 2) ^ 2 / δ + δ / 4 + (y - c / 2) := by
    field_simp; ring
  have h3 : 0 ≤ (y - c / 2) ^ 2 / δ := by positivity
  rcases min_cases (U / 2) y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

lemma L_min_sq_le (U c y : ℝ) (hc : c ≤ U) : (min (U / 2) y - c / 2) ^ 2 ≤ (y - c / 2) ^ 2 := by
  rcases min_cases (U / 2) y with ⟨h, h'⟩ | ⟨h, _⟩
  · rw [h]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rw [h]

variable {N : ℕ}

lemma L_cnt_mean_fin {s : ℕ} (hs : 0 < s) (hN : 0 < N) (S : Finset (Fin N)) :
    ∑ u : Fin s → Fin N, (N : ℝ) / s * (L_cnt u S : ℝ) = (N : ℝ) ^ s * S.card := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := L_count_mean (α := Fin N) hs S
  simpa using this

lemma L_cnt_sq_fin {s : ℕ} (hs : 0 < s) (hN : 0 < N) (S : Finset (Fin N)) :
    ∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 ≤
      (N : ℝ) ^ s * (N * S.card / s) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have := L_count_sq (α := Fin N) hs S
  simpa using this

noncomputable def L_mu {s : ℕ} (U : ℝ) (u : Fin s → Fin N) (S : Finset (Fin N)) : ℝ :=
  min (U / 2) ((N : ℝ) / (2 * s) * (L_cnt u S : ℝ))

lemma L_mu_le_half {s : ℕ} (U : ℝ) (u : Fin s → Fin N) (S : Finset (Fin N)) :
    L_mu U u S ≤ (N : ℝ) / s * (L_cnt u S : ℝ) / 2 := by
  unfold L_mu
  refine (min_le_right _ _).trans (le_of_eq ?_)
  rw [mul_comm (2 : ℝ)]; ring

lemma L_mu_sum_le {s : ℕ} (hs : 0 < s) (hN : 0 < N) (U : ℝ) (S : Finset (Fin N)) :
    ∑ u : Fin s → Fin N, L_mu U u S ≤ (N : ℝ) ^ s * (S.card / 2) := by
  calc ∑ u : Fin s → Fin N, L_mu U u S ≤ ∑ u : Fin s → Fin N, (N : ℝ) / s * (L_cnt u S : ℝ) / 2 :=
        sum_le_sum fun u _ => L_mu_le_half U u S
    _ = (N : ℝ) ^ s * (S.card / 2) := by rw [← sum_div, L_cnt_mean_fin hs hN]; ring

lemma L_mu_sq_eq {s : ℕ} (u : Fin s → Fin N) (S : Finset (Fin N)) :
    ((N : ℝ) / (2 * s) * (L_cnt u S : ℝ) - S.card / 2) ^ 2 =
      ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 / 4 := by
  rw [div_mul_eq_mul_div, mul_comm (2 : ℝ) s, ← div_div, div_mul_eq_mul_div]
  ring

lemma L_mu_sum_ge {s : ℕ} (hs : 0 < s) (hN : 0 < N) {U : ℝ} (S : Finset (Fin N))
    (hc : (S.card : ℝ) ≤ U) {δ : ℝ} (hδ : 0 < δ) :
    (N : ℝ) ^ s * (S.card / 2 - N * U / (4 * s * δ) - δ / 4) ≤ ∑ u : Fin s → Fin N, L_mu U u S := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hpt : ∀ u : Fin s → Fin N, (S.card : ℝ) / 2 -
      ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 / 4 / δ - δ / 4 ≤ L_mu U u S := by
    intro u
    have := L_min_ge U S.card ((N : ℝ) / (2 * s) * (L_cnt u S : ℝ)) δ hc hδ
    rw [L_mu_sq_eq] at this
    exact this
  have hsum := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin s → Fin N))) => hpt u
  have hsq := L_cnt_sq_fin hs hN S
  have hcard : (Fintype.card (Fin s → Fin N) : ℝ) = (N : ℝ) ^ s := by simp
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul,
    nsmul_eq_mul, hcard, ← sum_div, ← sum_div] at hsum
  have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hNs : (0 : ℝ) ≤ (N : ℝ) ^ s := by positivity
  have hb : (∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2) / 4 / δ ≤
      (N : ℝ) ^ s * (N * U / (4 * s * δ)) := by
    rw [div_div, div_le_iff₀ (by positivity)]
    calc ∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2
        ≤ (N : ℝ) ^ s * (N * S.card / s) := hsq
      _ ≤ (N : ℝ) ^ s * (N * U / s) := by gcongr
      _ = (N : ℝ) ^ s * (N * U / (4 * s * δ)) * (4 * δ) := by field_simp
  nlinarith

lemma L_mu_sq_sum {s : ℕ} (hs : 0 < s) (hN : 0 < N) {U : ℝ} (S : Finset (Fin N))
    (hc : (S.card : ℝ) ≤ U) :
    ∑ u : Fin s → Fin N, (L_mu U u S - S.card / 2) ^ 2 ≤ (N : ℝ) ^ s * (N * U / (4 * s)) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc ∑ u : Fin s → Fin N, (L_mu U u S - S.card / 2) ^ 2
      ≤ ∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 / 4 := by
        refine sum_le_sum fun u _ => ?_
        rw [← L_mu_sq_eq]; exact L_min_sq_le U _ _ hc
    _ = (∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2) / 4 := by
        rw [sum_div]
    _ ≤ (N : ℝ) ^ s * (N * S.card / s) / 4 := by gcongr; exact L_cnt_sq_fin hs hN S
    _ ≤ (N : ℝ) ^ s * (N * U / s) / 4 := by gcongr
    _ = (N : ℝ) ^ s * (N * U / (4 * s)) := by field_simp

lemma L_nI_sq_sum {s : ℕ} (hs : 0 < s) (hN : 0 < N) {U : ℝ} (S : Finset (Fin N))
    (hc : (S.card : ℝ) ≤ U) :
    ∑ u : Fin s → Fin N, ((N : ℝ) / s * (L_cnt u S : ℝ) - S.card) ^ 2 ≤ (N : ℝ) ^ s * (N * U / s) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc _ ≤ (N : ℝ) ^ s * (N * S.card / s) := L_cnt_sq_fin hs hN S
    _ ≤ (N : ℝ) ^ s * (N * U / s) := by gcongr

variable {T mR sV sN : ℕ}

abbrev L_Ω (N T mR sV sN : ℕ) : Type :=
  (Fin T → Fin N) × (Sym2 (Fin N) → Fin (2 ^ mR)) × (Fin sV → Fin N) × (Fin sN → Fin N)

variable (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ) (U : ℝ)

noncomputable def L_S (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) : Finset (Fin N) :=
  L_matched (rgmm (peelH G pot thr f) ρ)

noncomputable def L_NI (f : Fin T → Fin N) : Finset (Fin N) := (MTSPPEELE.run G T f).NI

lemma L_Zone_eq (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) (uV : Fin sV → Fin N)
    (uN : Fin sN → Fin N) :
    Zone G pot thr U f ρ uV uN =
      (N : ℝ) / sN * (L_cnt uN (L_NI G f) : ℝ) + 2 * L_mu U uV (L_S G pot thr f ρ) := by
  simp only [Zone, L_cnt, L_NI, L_S, L_matched, L_mu, mem_filter, mem_univ, true_and]
  congr 4

lemma L_S_props (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    matchingNumber (peelH G pot thr f) ≤ (L_S G pot thr f ρ).card ∧
      (L_S G pot thr f ρ).card ≤ 2 * matchingNumber (peelH G pot thr f) ∧
      L_S G pot thr f ρ ⊆ L_nonIso G := by
  obtain ⟨h1, h2, h3⟩ := L_gm_matched (peelH G pot thr f) (rankPerm (peelH G pot thr f) ρ)
  refine ⟨h1, h2, h3.trans ?_⟩
  intro x hx
  simp only [L_nonIso, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy.1⟩

lemma L_sum_Ω (F : L_Ω N T mR sV sN → ℝ) :
    ∑ ω, F ω = ∑ f, ∑ ρ, ∑ uV, ∑ uN, F (f, ρ, uV, uN) := by
  simp only [Fintype.sum_prod_type]

lemma L_inner_split (a : (Fin sN → Fin N) → ℝ) (b : (Fin sV → Fin N) → ℝ) :
    ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, (a uN + 2 * b uV) =
      (N : ℝ) ^ sV * ∑ uN, a uN + (N : ℝ) ^ sN * (2 * ∑ uV, b uV) := by
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  push_cast; ring

variable {G} {U}

lemma L_sq_split (A D η : ℝ) (hη : 0 < η) : (A + D) ^ 2 ≤ (1 + η) * A ^ 2 + (1 + 1 / η) * D ^ 2 := by
  have h : 0 ≤ (η * A - D) ^ 2 / η := by positivity
  have e : (η * A - D) ^ 2 / η = η * A ^ 2 - 2 * A * D + D ^ 2 / η := by field_simp; ring
  have e2 : (1 + 1 / η) * D ^ 2 = D ^ 2 + D ^ 2 / η := by ring
  nlinarith

section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize

lemma L_S_le (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    ((L_S G pot thr f ρ).card : ℝ) ≤ U :=
  le_trans (by exact_mod_cast card_le_card (L_S_props G pot thr f ρ).2.2) hsize

lemma L_NI_le (f : Fin T → Fin N) : ((L_NI G f).card : ℝ) ≤ U :=
  le_trans (by exact_mod_cast card_le_card (L_NI_nonIso G f)) hsize

lemma L_inner_le (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, Zone G pot thr U f ρ uV uN ≤
      (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((L_NI G f).card + (L_S G pot thr f ρ).card) := by
  simp_rw [L_Zone_eq]
  rw [L_inner_split, L_cnt_mean_fin hsN hN]
  have := L_mu_sum_le hsV hN U (L_S G pot thr f ρ)
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ sN := by positivity
  nlinarith

lemma L_inner_ge (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) {δ : ℝ} (hδ : 0 < δ) :
    (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((L_NI G f).card + (L_S G pot thr f ρ).card -
      2 * (N * U / (4 * sV * δ) + δ / 4)) ≤
    ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, Zone G pot thr U f ρ uV uN := by
  simp_rw [L_Zone_eq]
  rw [L_inner_split, L_cnt_mean_fin hsN hN]
  have := L_mu_sum_ge hsV hN (L_S G pot thr f ρ) (L_S_le pot thr hN hsV hsN hsize f ρ) hδ
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ sN := by positivity
  nlinarith

lemma L_inner_sq (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) {η : ℝ} (hη : 0 < η) :
    ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, (Zone G pot thr U f ρ uV uN - U) ^ 2 ≤
      (N : ℝ) ^ sV * (N : ℝ) ^ sN *
        ((1 + η) * U ^ 2 + (1 + 1 / η) * (2 * (N * U / sN) + 2 * (N * U / sV))) := by
  set S := L_S G pot thr f ρ
  set I := L_NI G f
  have hS := L_S_le pot thr hN hsV hsN hsize f ρ
  have hI := L_NI_le hN hsV hsN hsize (T := T) f
  set A : ℝ := (I.card : ℝ) + S.card - U
  have hA : A ^ 2 ≤ U ^ 2 := by
    have h0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hU : 0 ≤ U := h0.trans hI
    exact sq_le_sq' (by simp only [A]; linarith) (by simp only [A]; linarith)
  have hpt : ∀ (uV : Fin sV → Fin N) (uN : Fin sN → Fin N), (Zone G pot thr U f ρ uV uN - U) ^ 2 ≤
      (1 + η) * U ^ 2 + (1 + 1 / η) * (2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2 +
        8 * (L_mu U uV S - S.card / 2) ^ 2) := by
    intro uV uN
    rw [L_Zone_eq]
    have e : (N : ℝ) / sN * (L_cnt uN I : ℝ) + 2 * L_mu U uV S - U =
        A + (((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) + 2 * (L_mu U uV S - S.card / 2)) := by
      simp only [A]; ring
    rw [e]
    refine (L_sq_split _ _ η hη).trans ?_
    have h1 : (1 + η) * A ^ 2 ≤ (1 + η) * U ^ 2 := by gcongr
    have h2 : (((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) + 2 * (L_mu U uV S - S.card / 2)) ^ 2 ≤
        2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2 + 8 * (L_mu U uV S - S.card / 2) ^ 2 := by
      nlinarith [sq_nonneg (((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) - 2 * (L_mu U uV S - S.card / 2))]
    have h3 : 0 ≤ 1 + 1 / η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]
  have hsum : ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, (Zone G pot thr U f ρ uV uN - U) ^ 2 ≤
      ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, ((1 + η) * U ^ 2 + (1 + 1 / η) *
        (2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2 + 8 * (L_mu U uV S - S.card / 2) ^ 2)) :=
    sum_le_sum fun uV _ => sum_le_sum fun uN _ => hpt uV uN
  refine hsum.trans ?_
  have e2 : ∀ uV : Fin sV → Fin N, ∀ uN : Fin sN → Fin N, ((1 + η) * U ^ 2 + (1 + 1 / η) *
      (2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2 + 8 * (L_mu U uV S - S.card / 2) ^ 2)) =
      ((1 + η) * U ^ 2 + (1 + 1 / η) * 2 * ((N : ℝ) / sN * (L_cnt uN I : ℝ) - I.card) ^ 2) +
        (1 + 1 / η) * 8 * (L_mu U uV S - S.card / 2) ^ 2 := by intros; ring
  simp_rw [e2, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  push_cast
  have hq1 := L_nI_sq_sum hsN hN I hI
  have hq2 := L_mu_sq_sum hsV hN S hS (s := sV)
  have hc : 0 ≤ 1 + 1 / η := by positivity
  have hp1 : (0 : ℝ) ≤ (N : ℝ) ^ sV := by positivity
  have hp2 : (0 : ℝ) ≤ (N : ℝ) ^ sN := by positivity
  have hsV' : (0 : ℝ) < sV := by exact_mod_cast hsV
  have e3 : (N : ℝ) * U / (4 * sV) * 8 = 2 * (N * U / sV) := by field_simp; ring
  have t1 : (N : ℝ) ^ sV * ((1 + 1 / η) * 2 * ∑ i : Fin sN → Fin N, ((N : ℝ) / sN * (L_cnt i I : ℝ) - I.card) ^ 2) ≤
      (N : ℝ) ^ sV * ((1 + 1 / η) * 2 * ((N : ℝ) ^ sN * (N * U / sN))) := by gcongr
  have t2 : (N : ℝ) ^ sN * ((1 + 1 / η) * 8 * ∑ i : Fin sV → Fin N, (L_mu U i S - S.card / 2) ^ 2) ≤
      (N : ℝ) ^ sN * ((1 + 1 / η) * 8 * ((N : ℝ) ^ sV * (N * U / (4 * sV)))) := by gcongr
  have e4 : (N : ℝ) ^ sN * ((1 + 1 / η) * 8 * ((N : ℝ) ^ sV * (N * U / (4 * sV)))) =
      (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((1 + 1 / η) * (2 * (N * U / sV))) := by rw [← e3]; ring
  have e5 : (N : ℝ) ^ sV * ((1 + 1 / η) * 2 * ((N : ℝ) ^ sN * (N * U / sN))) =
      (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((1 + 1 / η) * (2 * (N * U / sN))) := by ring
  have e6 : (N : ℝ) ^ sV * (N : ℝ) ^ sN *
      ((1 + η) * U ^ 2 + (1 + 1 / η) * (2 * (N * U / sN) + 2 * (N * U / sV))) =
      (N : ℝ) ^ sV * ((N : ℝ) ^ sN * ((1 + η) * U ^ 2)) +
        (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((1 + 1 / η) * (2 * (N * U / sN))) +
        (N : ℝ) ^ sV * (N : ℝ) ^ sN * ((1 + 1 / η) * (2 * (N * U / sV))) := by ring
  rw [e6]
  linarith [t1, t2, e4, e5]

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

lemma L_card_Ω : (Fintype.card (L_Ω N T mR sV sN) : ℝ) =
    (N : ℝ) ^ T * (Fintype.card (Sym2 (Fin N) → Fin (2 ^ mR)) : ℝ) * ((N : ℝ) ^ sV * (N : ℝ) ^ sN) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast; ring

section Main
variable (hN : 0 < N) (hsV : 0 < sV) (hsN : 0 < sN) (hsize : ((L_nonIso G).card : ℝ) ≤ U)
include hN hsV hsN hsize

theorem L_EZ_upper (side : Fin N → Bool) (hside : ∀ u v, G.Adj u v → side u ≠ side v) :
    ∑ ω : L_Ω N T mR sV sN, Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ≤
      (Fintype.card (L_Ω N T mR sV sN) : ℝ) * (2 * matchingNumber G) := by
  obtain ⟨C, hC, hCc⟩ := L_konig_side G side hside
  set KB : ℝ := (Fintype.card (Sym2 (Fin N) → Fin (2 ^ mR)) : ℝ)
  set KVN : ℝ := (N : ℝ) ^ sV * (N : ℝ) ^ sN
  have hKVN : 0 ≤ KVN := by positivity
  rw [L_sum_Ω]
  have h1 : ∀ f : Fin T → Fin N, ∀ ρ : Sym2 (Fin N) → Fin (2 ^ mR),
      ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, Zone G pot thr U f ρ uV uN ≤
        KVN * (((MTSPPEELE.run G T f).NI.card : ℝ) +
          2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X)) := by
    intro f ρ
    refine (L_inner_le pot thr hN hsV hsN hsize f ρ).trans ?_
    obtain ⟨-, h2, -⟩ := L_S_props G pot thr f ρ
    have h3 := L_mu_peelH_le G pot thr f
    have : ((L_S G pot thr f ρ).card : ℝ) ≤
        2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X) := by
      have : (L_S G pot thr f ρ).card ≤ 2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X) :=
        h2.trans (Nat.mul_le_mul_left 2 h3)
      exact_mod_cast this
    unfold L_NI
    exact mul_le_mul_of_nonneg_left (by linarith) hKVN
  have hsum := sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin T → Fin N))) =>
    sum_le_sum fun ρ (_ : ρ ∈ (univ : Finset (Sym2 (Fin N) → Fin (2 ^ mR)))) => h1 f ρ
  refine hsum.trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hp := MTSPPEELE.part4_upper_vc G T hC
  have hp' : ∑ f : Fin T → Fin N, (((MTSPPEELE.run G T f).NI.card : ℝ) +
      2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X)) ≤
      (N : ℝ) ^ T * (2 * C.card) := by
    have := (Nat.cast_le (α := ℝ)).mpr hp
    push_cast at this
    simpa using this
  rw [← mul_sum, ← mul_sum]
  rw [L_card_Ω]
  have hC' : (C.card : ℝ) ≤ matchingNumber G := by exact_mod_cast hCc
  have hNT : (0 : ℝ) ≤ (N : ℝ) ^ T := by positivity
  have hKB : (0 : ℝ) ≤ KB := by positivity
  calc (Fintype.card (Sym2 (Fin N) → Fin (2 ^ mR)) : ℝ) *
        (KVN * ∑ f : Fin T → Fin N, (((MTSPPEELE.run G T f).NI.card : ℝ) +
          2 * matchingNumber (MTSPPL.delVerts G (MTSPPEELE.run G T f).X)))
      ≤ KB * (KVN * ((N : ℝ) ^ T * (2 * C.card))) := by gcongr
    _ ≤ KB * (KVN * ((N : ℝ) ^ T * (2 * matchingNumber G))) := by gcongr
    _ = _ := by ring

theorem L_EZ_lower {ξ : ℝ}
    (hXp : ∑ f : Fin T → Fin N, ((peelXp G pot thr f).card : ℝ) ≤ (N : ℝ) ^ T * ξ)
    {δ : ℝ} (hδ : 0 < δ) :
    (Fintype.card (L_Ω N T mR sV sN) : ℝ) *
        (matchingNumber G - ξ - 2 * (N * U / (4 * sV * δ) + δ / 4)) ≤
      ∑ ω : L_Ω N T mR sV sN, Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := by
  set KB : ℝ := (Fintype.card (Sym2 (Fin N) → Fin (2 ^ mR)) : ℝ)
  set KVN : ℝ := (N : ℝ) ^ sV * (N : ℝ) ^ sN
  set s1 : ℝ := 2 * (N * U / (4 * sV * δ) + δ / 4)
  have hKVN : 0 ≤ KVN := by positivity
  rw [L_sum_Ω]
  have h1 : ∀ f : Fin T → Fin N, ∀ ρ : Sym2 (Fin N) → Fin (2 ^ mR),
      KVN * ((matchingNumber G : ℝ) - (peelXp G pot thr f).card - s1) ≤
      ∑ uV : Fin sV → Fin N, ∑ uN : Fin sN → Fin N, Zone G pot thr U f ρ uV uN := by
    intro f ρ
    refine le_trans ?_ (L_inner_ge pot thr hN hsV hsN hsize f ρ hδ)
    obtain ⟨h2, -, -⟩ := L_S_props G pot thr f ρ
    have h3 := L_mu_le_peelH G pot thr f
    have h4 := MTSPPEELE.matchingNumber_le_peel G (MTSPPEELE.inv_run G T f)
    have : (matchingNumber G : ℝ) - (peelXp G pot thr f).card ≤
        (L_NI G f).card + (L_S G pot thr f ρ).card := by
      have : matchingNumber G ≤ (L_NI G f).card + (L_S G pot thr f ρ).card + (peelXp G pot thr f).card := by
        unfold L_NI; unfold peelX at h3; omega
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this; linarith
    exact mul_le_mul_of_nonneg_left (by simp only [s1]; linarith) hKVN
  have hsum := sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin T → Fin N))) =>
    sum_le_sum fun ρ (_ : ρ ∈ (univ : Finset (Sym2 (Fin N) → Fin (2 ^ mR)))) => h1 f ρ
  refine le_trans ?_ hsum
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have e : ∑ f : Fin T → Fin N, KVN * ((matchingNumber G : ℝ) - (peelXp G pot thr f).card - s1) =
      KVN * ((N : ℝ) ^ T * ((matchingNumber G : ℝ) - s1) -
        ∑ f : Fin T → Fin N, ((peelXp G pot thr f).card : ℝ)) := by
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ]
    simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [← mul_sum, e, L_card_Ω]
  have hKB : (0 : ℝ) ≤ KB := by positivity
  have hNT : (0 : ℝ) ≤ (N : ℝ) ^ T := by positivity
  have := mul_le_mul_of_nonneg_left hXp (mul_nonneg hKB hKVN)
  nlinarith

theorem L_EZ_sq {η : ℝ} (hη : 0 < η) :
    ∑ ω : L_Ω N T mR sV sN, (Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 - U) ^ 2 ≤
      (Fintype.card (L_Ω N T mR sV sN) : ℝ) *
        ((1 + η) * U ^ 2 + (1 + 1 / η) * (2 * (N * U / sN) + 2 * (N * U / sV))) := by
  rw [L_sum_Ω (fun ω => (Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 - U) ^ 2)]
  have hsum := sum_le_sum fun f (_ : f ∈ (univ : Finset (Fin T → Fin N))) =>
    sum_le_sum fun ρ (_ : ρ ∈ (univ : Finset (Sym2 (Fin N) → Fin (2 ^ mR)))) =>
      L_inner_sq pot thr hN hsV hsN hsize f ρ hη
  refine hsum.trans (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul, L_card_Ω, Fintype.card_fun, Fintype.card_fin]
  push_cast; ring

theorem L_Zbar_good (side : Fin N → Bool) (hside : ∀ u v, G.Adj u v → side u ≠ side v)
    {ε : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hXp : ∑ f : Fin T → Fin N, ((peelXp G pot thr f).card : ℝ) ≤ (N : ℝ) ^ T * (ε * U))
    (h1 : 400 * (N : ℝ) ≤ ε ^ 2 * U * sV) (h2 : 80800 * (N : ℝ) ≤ U * sN)
    (h3 : 80800 * (N : ℝ) ≤ U * sV) (r : ℕ) (hr : 612 ≤ (r : ℝ) * ε ^ 2) :
    ((univ.filter (fun w : Fin r → L_Ω N T mR sV sN =>
        ¬ ((matchingNumber G : ℝ) - 5 / 4 * (ε * U) ≤
            (∑ i, Zone G pot thr U (w i).1 (w i).2.1 (w i).2.2.1 (w i).2.2.2) / r ∧
          (∑ i, Zone G pot thr U (w i).1 (w i).2.1 (w i).2.2.1 (w i).2.2.2) / r ≤
            2 * matchingNumber G + ε * U / 5))).card : ℝ) ≤
      (Fintype.card (L_Ω N T mR sV sN) : ℝ) ^ r / 24 := by
  have hNe : Nonempty (L_Ω N T mR sV sN) :=
    ⟨(fun _ => ⟨0, hN⟩, fun _ => ⟨0, by positivity⟩, fun _ => ⟨0, hN⟩, fun _ => ⟨0, hN⟩)⟩
  have hK : (0 : ℝ) < Fintype.card (L_Ω N T mR sV sN) := by exact_mod_cast Fintype.card_pos
  set K : ℝ := (Fintype.card (L_Ω N T mR sV sN) : ℝ)
  set Z : L_Ω N T mR sV sN → ℝ := fun ω => Zone G pot thr U ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
  set ν : ℝ := (matchingNumber G : ℝ)
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h] at hr; norm_num at hr
    · exact h
  have hr' : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hsV' : (0 : ℝ) < sV := by exact_mod_cast hsV
  have hsN' : (0 : ℝ) < sN := by exact_mod_cast hsN

  have hup := L_EZ_upper pot thr (T := T) (mR := mR) hN hsV hsN hsize side hside
  have hδ : 0 < ε * U / 20 := by positivity
  have hlo := L_EZ_lower pot thr (T := T) (mR := mR) hN hsV hsN hsize hXp hδ
  have hmean_up : L_mean Z ≤ 2 * ν := by
    unfold L_mean; rw [div_le_iff₀ hK]; linarith
  have hslack : 2 * (N * U / (4 * sV * (ε * U / 20)) + ε * U / 20 / 4) ≤ ε * U / 20 := by
    have e : (N : ℝ) * U / (4 * sV * (ε * U / 20)) = 5 * N / (sV * ε) := by field_simp; ring
    rw [e]
    have : 5 * (N : ℝ) / (sV * ε) ≤ ε * U / 80 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hmean_lo : ν - ε * U - ε * U / 20 ≤ L_mean Z := by
    unfold L_mean; rw [le_div_iff₀ hK]
    have : K * (ν - ε * U - 2 * (N * U / (4 * sV * (ε * U / 20)) + ε * U / 20 / 4)) ≤ ∑ ω, Z ω := hlo
    nlinarith

  have hsq := L_EZ_sq pot thr (T := T) (mR := mR) hN hsV hsN hsize (by norm_num : (0 : ℝ) < 1 / 100)
  have hvar : L_var Z ≤ 51 / 50 * U ^ 2 := by
    refine (L_var_le Z U).trans ?_
    rw [div_le_iff₀ hK]
    refine hsq.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hK.le
    have e1 : 2 * ((N : ℝ) * U / sN) ≤ U ^ 2 / 40400 := by
      have : (N : ℝ) * U / sN ≤ U ^ 2 / 80800 := by
        rw [div_le_div_iff₀ hsN' (by norm_num)]; nlinarith
      linarith
    have e2 : 2 * ((N : ℝ) * U / sV) ≤ U ^ 2 / 40400 := by
      have : (N : ℝ) * U / sV ≤ U ^ 2 / 80800 := by
        rw [div_le_div_iff₀ hsV' (by norm_num)]; nlinarith
      linarith
    norm_num
    nlinarith

  have hcheb := L_cheb r hrpos Z (ε * U / 5) (by positivity)
  refine le_trans ?_ (hcheb.trans ?_)
  · refine Nat.cast_le.mpr (card_le_card fun w hw => ?_)
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    apply hw
    constructor <;> [skip; skip]
    · show ν - 5 / 4 * (ε * U) ≤ (∑ i, Z (w i)) / r
      linarith [hlt.1]
    · show (∑ i, Z (w i)) / r ≤ 2 * ν + ε * U / 5
      linarith [hlt.2]
  · have hden : 0 < (r : ℝ) * (ε * U / 5) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hKr : (0 : ℝ) ≤ K ^ r := by positivity
    have h51 : (51 / 50 * U ^ 2) * 24 ≤ r * (ε * U / 5) ^ 2 := by
      have e : (r : ℝ) * (ε * U / 5) ^ 2 = (r * ε ^ 2) * U ^ 2 / 25 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right hr (sq_nonneg U)
      linarith
    have hv : L_var Z * 24 ≤ r * (ε * U / 5) ^ 2 := by linarith
    calc K ^ r * L_var Z * 24 = K ^ r * (L_var Z * 24) := by ring
      _ ≤ K ^ r * (r * (ε * U / 5) ^ 2) := mul_le_mul_of_nonneg_left hv hKr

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

lemma L_npow_ratio {x : ℝ} (hx : 25 ≤ x * (Nat.clog 2 n : ℝ)) :
    2 ^ 20 * npow n (x / 10) ≤ npow n x := by
  unfold npow
  set L : ℝ := (Nat.clog 2 n : ℝ)
  have hc1 : ((⌈x / 10 * L⌉ : ℤ) : ℝ) < x / 10 * L + 1 := Int.ceil_lt_add_one _
  have hc0 : x * L ≤ ((⌈x * L⌉ : ℤ) : ℝ) := Int.le_ceil _
  have hlt : ((20 + ⌈x / 10 * L⌉ : ℤ) : ℝ) < ((⌈x * L⌉ : ℤ) : ℝ) := by
    push_cast; nlinarith
  have hle : 20 + ⌈x / 10 * L⌉ ≤ ⌈x * L⌉ := by exact_mod_cast hlt.le
  calc (2 : ℝ) ^ 20 * (2 : ℝ) ^ ⌈x / 10 * L⌉ = (2 : ℝ) ^ (20 + ⌈x / 10 * L⌉) := by
        rw [zpow_add₀ (by norm_num)]; norm_num
    _ ≤ (2 : ℝ) ^ ⌈x * L⌉ := zpow_le_zpow_right₀ (by norm_num) hle

theorem L_std_numerics {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) :
    let P := Par.std ε a
    let N : ℝ := ((2 ^ P.mU n : ℕ) : ℝ)
    let U : ℝ := 200 * n / ε
    0 < P.sV n ∧ 0 < P.sN n ∧ 400 * N ≤ ε ^ 2 * U * P.sV n ∧ 80800 * N ≤ U * P.sN n ∧
      80800 * N ≤ U * P.sV n ∧ 612 ≤ (P.reps n : ℝ) * ε ^ 2 := by
  intro P N U
  have hε1 : ε ≤ 1 := hε7.trans (by norm_num)
  have hn20 : 2 ^ 20 ≤ n := I_n_big hε hε7 ha ha' hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a0 : ℝ := a * 10 ^ (⌈1 / ε⌉₊ + 2)
  have ha0 : a ≤ a0 := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
  have hL := L_clog_big hε hε7 ha ha' hn
  have hL0 : (0 : ℝ) ≤ Nat.clog 2 n := Nat.cast_nonneg _
  have h25 : 25 ≤ a0 * (Nat.clog 2 n : ℝ) := by
    have : a * (1000 / a) ≤ a0 * (Nat.clog 2 n : ℝ) := mul_le_mul ha0 hL (by positivity) (by positivity)
    rw [mul_div_cancel₀ _ ha.ne'] at this; linarith
  have hratio := L_npow_ratio (n := n) h25
  set p0 := npow n a0
  set p1 := npow n (a0 / 10)
  have hp1 : 1 ≤ p1 := I_npow_ge_one (by positivity)
  have hlg : (1 : ℝ) ≤ lg n := by exact_mod_cast I_lg_pos n

  have hN : N ≤ 320016 * n * p1 / ε := by
    set X := 2 * n * (⌈40000 * p1 / ε⌉₊ + 1)
    have hX1 : 1 ≤ X := by
      have : 1 ≤ n := by omega
      simp only [X]; nlinarith [Nat.zero_le ⌈40000 * p1 / ε⌉₊]
    have hmU : P.mU n = Nat.clog 2 X + 1 := rfl
    have h4 : (N : ℝ) ≤ 4 * X := by
      simp only [N, hmU]; exact_mod_cast L_pow_clog_le X hX1
    have hceil : ((⌈40000 * p1 / ε⌉₊ : ℕ) : ℝ) ≤ 40000 * p1 / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hXr : (X : ℝ) ≤ 2 * n * (40000 * p1 / ε + 2) := by
      simp only [X]; push_cast; nlinarith
    have h2 : (2 : ℝ) ≤ 2 * p1 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    calc N ≤ 4 * X := h4
      _ ≤ 4 * (2 * n * (40000 * p1 / ε + 2)) := by linarith
      _ ≤ 4 * (2 * n * (40000 * p1 / ε + 2 * p1 / ε)) := by gcongr
      _ = 320016 * n * p1 / ε := by ring

  have hs : (1000 * p0 / ε ^ 2 : ℝ) ≤ P.sV n ∧ (1000 * p0 / ε ^ 2 : ℝ) ≤ P.sN n := by
    have hc : p0 / ε ^ 2 ≤ ((⌈p0 / ε ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hp0 : 0 ≤ p0 / ε ^ 2 := by unfold p0 npow; positivity
    have : (1000 * p0 / ε ^ 2 : ℝ) ≤ ((⌈p0 / ε ^ 2⌉₊ * 1000 * lg n : ℕ) : ℝ) := by
      push_cast
      have : 1000 * p0 / ε ^ 2 = p0 / ε ^ 2 * 1000 * 1 := by ring
      rw [this]
      gcongr
    exact ⟨this, this⟩
  have hp0pos : 0 < p0 := I_npow_pos _
  have hspos : (0 : ℝ) < 1000 * p0 / ε ^ 2 := by positivity
  have hsV0 : 0 < P.sV n := by exact_mod_cast hspos.trans_le hs.1
  have hsN0 : 0 < P.sN n := by exact_mod_cast hspos.trans_le hs.2
  have hreps : (1000 : ℝ) ≤ (P.reps n : ℝ) * ε ^ 2 := by
    have hc : 1 / ε ^ 2 ≤ ((⌈1 / ε ^ 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have : (P.reps n : ℝ) = ((⌈1 / ε ^ 2⌉₊ : ℕ) : ℝ) * 1000 := by
      show ((⌈1 / ε ^ 2⌉₊ * 1000 : ℕ) : ℝ) = _; push_cast; ring
    rw [this]
    have h1 : 1 / ε ^ 2 * ε ^ 2 = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ ε ^ 2 * 1000)]

  have hUs : 200000 * 2 ^ 20 * (n * p1 / ε) ≤ U * (1000 * p0 / ε ^ 2) := by
    have e : U * (1000 * p0 / ε ^ 2) = 200000 * (n * p0 / ε) / ε ^ 2 := by
      simp only [U]; field_simp; norm_num
    rw [e, le_div_iff₀ (by positivity)]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    have hq : 0 ≤ n * p1 / ε := by positivity
    have : 2 ^ 20 * (n * p1 / ε) ≤ n * p0 / ε := by
      have e2 : 2 ^ 20 * (n * p1 / ε) = n * (2 ^ 20 * p1) / ε := by ring
      rw [e2]; gcongr
    nlinarith
  have hUs2 : 200000 * 2 ^ 20 * (n * p1 / ε) ≤ ε ^ 2 * U * (1000 * p0 / ε ^ 2) := by
    have e : ε ^ 2 * U * (1000 * p0 / ε ^ 2) = 200000 * (n * p0 / ε) := by
      simp only [U]; field_simp; norm_num
    rw [e]
    have : 2 ^ 20 * (n * p1 / ε) ≤ n * p0 / ε := by
      have e2 : 2 ^ 20 * (n * p1 / ε) = n * (2 ^ 20 * p1) / ε := by ring
      rw [e2]; gcongr
    linarith
  have hNq : N ≤ 320016 * (n * p1 / ε) := by
    have e : 320016 * ((n : ℝ) * p1 / ε) = 320016 * n * p1 / ε := by ring
    rw [e]; exact hN
  have hU0 : 0 ≤ U := by positivity
  refine ⟨hsV0, hsN0, ?_, ?_, ?_, by linarith⟩
  · calc 400 * N ≤ 400 * (320016 * (n * p1 / ε)) := by linarith
      _ ≤ 200000 * 2 ^ 20 * (n * p1 / ε) := by
          have : 0 ≤ n * p1 / ε := by positivity
          nlinarith
      _ ≤ ε ^ 2 * U * (1000 * p0 / ε ^ 2) := hUs2
      _ ≤ ε ^ 2 * U * P.sV n := by gcongr; exact hs.1
  · calc 80800 * N ≤ 80800 * (320016 * (n * p1 / ε)) := by linarith
      _ ≤ 200000 * 2 ^ 20 * (n * p1 / ε) := by
          have : 0 ≤ n * p1 / ε := by positivity
          nlinarith
      _ ≤ U * (1000 * p0 / ε ^ 2) := hUs
      _ ≤ U * P.sN n := by gcongr; exact hs.2
  · calc 80800 * N ≤ 80800 * (320016 * (n * p1 / ε)) := by linarith
      _ ≤ 200000 * 2 ^ 20 * (n * p1 / ε) := by
          have : 0 ≤ n * p1 / ε := by positivity
          nlinarith
      _ ≤ U * (1000 * p0 / ε ^ 2) := hUs
      _ ≤ U * P.sV n := by gcongr; exact hs.1

end Numerics

section Main
variable {n : ℕ} {d : Fin n → Fin n → ℝ}

theorem tauHat_acc_pf {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ}
    (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful Mhat)
    (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St)
    (ωc : ΩC P n) (hT : TauLaw P d Mhat im St ωc) :
    prob (fun ωe : ΩE P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ tauHat P d Mhat im St ωc ωe.2 ∧
      tauHat P d Mhat im St ωc ωe.2 ≤ im.tau St ωc)) ≤ 1 / 24 := by
  obtain ⟨a, ha, haa, hPstd⟩ := hP.hstd
  have hε := hP.hε
  obtain ⟨-, -, -, hσ, -⟩ := I_outcome_run hSt
  have hMh0 : 0 ≤ Mhat := (I_mst_nonneg hd).trans hM1
  have htau := him.cg_tau ωb St hSt ωc
  set G := im.cg St ωc
  set ν : ℝ := (matchingNumber G : ℝ)
  have hν0 : 0 ≤ ν := Nat.cast_nonneg _
  have hNeA : Nonempty (Tup (P.mA n) (P.sA n)) := ⟨fun _ => ⟨0, by positivity⟩⟩
  refine (L_prob_snd (A := Tup (P.mA n) (P.sA n))
    (fun w : Fin (P.reps n) → ΩT P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ tauHat P d Mhat im St ωc w ∧
      tauHat P d Mhat im St ωc w ≤ im.tau St ωc))).trans_le ?_
  rcases hMh0.lt_or_eq with hMpos | hMz
  swap
  ·
    have hσ0 : St.σ = 0 := by rw [hσ, ← hMz]; simp
    have ht0 : im.tau St ωc = 0 := by rw [← htau, hσ0]; simp
    have hth : ∀ w, tauHat P d Mhat im St ωc w = 0 := by
      intro w; unfold tauHat; rw [hσ0]; simp
    refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; norm_num)
    intro w h; apply h; rw [hth, ht0, ← hMz]; simp

  have hn' : (Par.std P.ε a).n0 ≤ n := by rw [hPstd] at hn; exact hn
  have hn20 : 2 ^ 20 ≤ n := I_n_big hε hP.hε7 ha haa hn'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hσpos : 0 < St.σ := by rw [hσ]; positivity
  set U : ℝ := 2 * Mhat / St.σ with hUdef
  have hU : U = 200 * n / P.ε := by
    rw [hUdef, hσ]; field_simp; norm_num
  have hUpos : 0 < U := by rw [hU]; positivity
  have hσU : St.σ * U = 2 * Mhat := by rw [hUdef]; field_simp
  obtain ⟨hsV, hsN, h1, h2, h3, hr⟩ := L_std_numerics hε hP.hε7 ha haa hn'
  rw [← hPstd] at hsV hsN h1 h2 h3 hr
  rw [← hU] at h1 h2 h3
  obtain ⟨side, hside⟩ := hT.bip
  have key := L_Zbar_good (N := 2 ^ P.mU n) (T := P.Tp n) (mR := P.mR n) (sV := P.sV n) (sN := P.sN n)
    (G := G) (im.pot St ωc) (P.thr n) (U := U) (by positivity) hsV hsN hT.size side hside hε hUpos
    hT.xp h1 h2 h3 (P.reps n) hr
  unfold prob
  have hcard : (Fintype.card (Fin (P.reps n) → ΩT P n) : ℝ) =
      (Fintype.card (L_Ω (2 ^ P.mU n) (P.Tp n) (P.mR n) (P.sV n) (P.sN n)) : ℝ) ^ (P.reps n) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [hcard, div_le_iff₀ (by positivity)]
  refine le_trans ?_ (key.trans (le_of_eq (by ring)))
  refine Nat.cast_le.mpr (card_le_card fun w hw => ?_)
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  intro hgood
  apply hw
  obtain ⟨hlo, hhi⟩ := hgood
  set Zb := (∑ i, Zone G (im.pot St ωc) (P.thr n) U (w i).1 (w i).2.1 (w i).2.2.1 (w i).2.2.2) / P.reps n
  have hth : tauHat P d Mhat im St ωc w = St.σ / 4 * max 0 (Zb - P.ε * U / 4) := rfl
  rw [hth, ← htau]
  have hεU : 0 ≤ P.ε * U := by positivity
  constructor
  · have hm : Zb - P.ε * U / 4 ≤ max 0 (Zb - P.ε * U / 4) := le_max_right _ _
    have : St.σ / 4 * (Zb - P.ε * U / 4) ≤ St.σ / 4 * max 0 (Zb - P.ε * U / 4) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have hεM : 0 ≤ P.ε * Mhat := by positivity
    nlinarith
  · have hm : max 0 (Zb - P.ε * U / 4) ≤ 2 * ν := max_le (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ St.σ / 4)
    linarith

end Main

end MTSPS9E

end ASM93


section ASM95
-- from Solutions.S9.R_PeelDeg

namespace MTSPPEELE

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

lemma X_subset_step (s : PState W) (u : W) : s.X ⊆ (step G s u).X := by
  unfold step; split_ifs
  · exact Subset.rfl
  · exact subset_union_left

lemma X_subset_runFrom : ∀ (T : ℕ) (s : PState W) (f : Fin T → W), s.X ⊆ (runFrom G T s f).X
  | 0, _, _ => Subset.rfl
  | T + 1, s, f => (X_subset_step G s (f 0)).trans (X_subset_runFrom T _ _)

def Heavy (Δ : ℕ) (v : W) (s : PState W) : Prop := v ∉ s.X ∧ Δ < (nbr G v \ s.X).card

lemma heavy_anti {Δ : ℕ} {v : W} {s t : PState W} (hst : s.X ⊆ t.X) (h : Heavy G Δ v t) : Heavy G Δ v s :=
  ⟨fun hv => h.1 (hst hv), h.2.trans_le (card_le_card (sdiff_subset_sdiff Subset.rfl hst))⟩

lemma mem_step_of_nbr {s : PState W} {v u : W} (hu : u ∈ nbr G v \ s.X) : v ∈ (step G s u).X := by
  rw [mem_sdiff] at hu
  unfold step
  rw [if_neg hu.2]
  have hvu : G.Adj u v := (mem_filter.1 hu.1).2.symm
  exact mem_union_right _ (mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hvu⟩))

lemma heavy_runFrom_imp (Δ : ℕ) (v : W) (T : ℕ) (s : PState W) (f : Fin T → W)
    (h : Heavy G Δ v (runFrom G T s f)) : Heavy G Δ v s :=
  heavy_anti G (X_subset_runFrom G T s f) h

open scoped Classical in

theorem heavy_count (Δ : ℕ) (v : W) : ∀ (T : ℕ) (s : PState W),
    ∑ f : Fin T → W, (if Heavy G Δ v (runFrom G T s f) then 1 else 0) ≤
      (Fintype.card W - (Δ + 1)) ^ T
  | 0, s => by
    rw [Fintype.sum_unique]; split_ifs <;> simp
  | T + 1, s => by
    set K := Fintype.card W - (Δ + 1)
    rw [sum_fin_succ]
    simp only [runFrom, Fin.cons_zero, Fin.tail_cons]
    by_cases hs : Heavy G Δ v s
    · set A := nbr G v \ s.X
      have hA : ∀ u ∈ A, ∑ f' : Fin T → W,
          (if Heavy G Δ v (runFrom G T (step G s u) f') then 1 else 0) = 0 := by
        intro u hu
        refine sum_eq_zero fun f' _ => if_neg fun h => ?_
        exact (heavy_runFrom_imp G Δ v T _ f' h).1 (mem_step_of_nbr G hu)
      rw [← sum_sdiff (subset_univ A), sum_eq_zero hA, add_zero]
      calc ∑ u ∈ univ \ A, ∑ f' : Fin T → W,
            (if Heavy G Δ v (runFrom G T (step G s u) f') then 1 else 0)
          ≤ (univ \ A).card • K ^ T := sum_le_card_nsmul _ _ _ fun u _ => heavy_count Δ v T _
        _ ≤ K • K ^ T := by
            refine Nat.mul_le_mul_right _ ?_
            rw [card_univ_sdiff]
            have h2 : Δ < A.card := hs.2
            omega
        _ = K ^ (T + 1) := by rw [smul_eq_mul, pow_succ, mul_comm]
    · refine le_of_eq_of_le (sum_eq_zero fun u _ => sum_eq_zero fun f' _ => if_neg fun h => ?_)
        (Nat.zero_le _)
      exact hs (heavy_anti G (X_subset_step G s u) (heavy_runFrom_imp G Δ v T _ f' h))

open scoped Classical in

theorem sum_card_le_of_heavy (Δ T : ℕ) (S : Finset W) (hS : ∀ v w, G.Adj v w → v ∈ S)
    (Xp : (Fin T → W) → Finset W) (hXp : ∀ f, ∀ e ∈ Xp f, Heavy G Δ e (run G T f)) :
    ∑ f : Fin T → W, (Xp f).card ≤ S.card * (Fintype.card W - (Δ + 1)) ^ T := by
  have hsub : ∀ f, Xp f ⊆ S.filter (fun e => Heavy G Δ e (run G T f)) := by
    intro f e he
    have hh := hXp f e he
    obtain ⟨w, hw⟩ := card_pos.1 (Nat.zero_lt_of_lt hh.2)
    exact mem_filter.2 ⟨hS e w (mem_filter.1 (mem_sdiff.1 hw).1).2, hh⟩
  calc ∑ f : Fin T → W, (Xp f).card
      ≤ ∑ f : Fin T → W, (S.filter (fun e => Heavy G Δ e (run G T f))).card :=
        sum_le_sum fun f _ => card_le_card (hsub f)
    _ = ∑ e ∈ S, ∑ f : Fin T → W, (if Heavy G Δ e (run G T f) then 1 else 0) := by
        simp only [card_filter]; exact sum_comm
    _ ≤ ∑ e ∈ S, (Fintype.card W - (Δ + 1)) ^ T := sum_le_sum fun e _ => heavy_count G Δ e T init
    _ = S.card * (Fintype.card W - (Δ + 1)) ^ T := by rw [sum_const, smul_eq_mul]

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

lemma R_nonIso_mem (v w : Fin N) (h : G.Adj v w) : v ∈ L_nonIso G := by
  simp only [L_nonIso, mem_filter, mem_univ, true_and]; exact ⟨w, h⟩

theorem R_xp_count (pot : Fin N → Finset (Fin N)) (thr T : ℕ)
    (hpot : ∀ u, pot u ⊆ univ.filter (G.Adj u)) :
    ∑ f : Fin T → Fin N, (peelXp G pot thr f).card ≤ (L_nonIso G).card * (N - (thr + 1)) ^ T := by
  have h := MTSPPEELE.sum_card_le_of_heavy G thr T (L_nonIso G) (R_nonIso_mem G)
    (fun f => peelXp G pot thr f) (fun f e he => by
      simp only [peelXp, mem_filter, mem_univ, true_and] at he
      exact ⟨he.1, he.2.trans_le (card_le_card (sdiff_subset_sdiff (hpot e) Subset.rfl))⟩)
  simpa [Fintype.card_fin] using h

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

lemma R_exp_lg_le {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) : Real.exp (-(lg n : ℝ)) ≤ ε := by
  have ha1 : a ≤ 1 := (ha'.trans (I_amax_le ε)).trans (by norm_num)
  have hε1 : ε ≤ 1 := hε7.trans (by norm_num)

  have hεa : ε * a ≤ ε := mul_le_of_le_one_right hε.le ha1
  have h1 : 1 / ε ≤ 1 / (ε * a) := one_div_le_one_div_of_le (by positivity) hεa
  have hb1 : (1 : ℝ) ≤ 1 / (ε * a) := le_trans (by rw [le_div_iff₀ hε]; linarith) h1
  have he1 : (1 : ℝ) ≤ 1000 / a := by rw [le_div_iff₀ ha]; linarith
  have h2 : 1 / (ε * a) ≤ (1 / (ε * a)) ^ (1000 / a) := Real.self_le_rpow_of_one_le hb1 he1
  have h3 : (1 / (ε * a)) ^ (1000 / a) ≤ ((Par.std ε a).n0 : ℝ) := Nat.le_ceil _
  have h4 : ((Par.std ε a).n0 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 / ε ≤ (n : ℝ) := h1.trans (h2.trans (h3.trans h4))

  have h5 : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ lg n := by
    unfold lg; exact_mod_cast Nat.le_pow_clog one_lt_two (n + 2)
  have h6 : (2 : ℝ) ^ lg n ≤ Real.exp (lg n : ℝ) := by
    have := Real.add_one_le_exp 1
    rw [show (lg n : ℝ) = (lg n : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hnE : (n : ℝ) ≤ Real.exp (lg n : ℝ) := by push_cast at h5; linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn1
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have : 1 ≤ ε * n := by rw [div_le_iff₀ hε] at hn1; linarith
  nlinarith [Real.exp_pos (lg n : ℝ)]

lemma R_std_peel {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) :
    ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) * (lg n : ℝ) ≤
      ((Par.std ε a).thr n : ℝ) * ((Par.std ε a).Tp n : ℝ) := by
  have hε1 : ε ≤ 1 := hε7.trans (by norm_num)
  have hn20 : 2 ^ 20 ≤ n := I_n_big hε hε7 ha ha' hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a0 : ℝ := a * 10 ^ (⌈1 / ε⌉₊ + 2) with ha0def
  set c : ℕ := Nat.clog 2 n with hcdef
  have hL := L_clog_big hε hε7 ha ha' hn
  have h100 : (100 : ℝ) ≤ 10 ^ (⌈1 / ε⌉₊ + 2) := by
    rw [pow_add]; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 10) (n := ⌈1 / ε⌉₊) (by norm_num)]
  have hac : 1000 ≤ a * (c : ℝ) := by
    have := mul_le_mul_of_nonneg_left hL ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have ha0c : 100000 ≤ a0 * c := by
    have : a * 100 * c ≤ a0 * c := by
      apply mul_le_mul_of_nonneg_right _ hc0
      simp only [ha0def]; exact mul_le_mul_of_nonneg_left h100 ha.le
    nlinarith
  set p1 := npow n (a0 / 10) with hp1def
  set q1 := npow n (1 / 4 + a0 / 10) with hq1def
  set q3 := npow n (3 / 4 + a0 / 10) with hq3def
  have hp1 : 1 ≤ p1 := I_npow_ge_one (by positivity)

  have hp13 : 8192 ≤ p1 := by
    simp only [hp1def, npow]
    have hk : (13 : ℝ) ≤ ⌈a0 / 10 * (c : ℝ)⌉ := by
      refine le_trans ?_ (Int.le_ceil _); nlinarith
    have hk' : (13 : ℤ) ≤ ⌈a0 / 10 * (c : ℝ)⌉ := by exact_mod_cast hk
    calc (8192 : ℝ) = (2 : ℝ) ^ (13 : ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hk'

  have hq : (n : ℝ) * (p1 * p1) ≤ 4 * (q1 * q3) := by
    simp only [hp1def, hq1def, hq3def, npow]
    set k := ⌈a0 / 10 * (c : ℝ)⌉
    set i1 := ⌈(1 / 4 + a0 / 10) * (c : ℝ)⌉
    set i3 := ⌈(3 / 4 + a0 / 10) * (c : ℝ)⌉
    have hk : (k : ℝ) < a0 / 10 * c + 1 := Int.ceil_lt_add_one _
    have hi1 : (1 / 4 + a0 / 10) * (c : ℝ) ≤ i1 := Int.le_ceil _
    have hi3 : (3 / 4 + a0 / 10) * (c : ℝ) ≤ i3 := Int.le_ceil _
    have hlt : ((c : ℤ) + (k + k) : ℝ) < ((2 + (i1 + i3) : ℤ) : ℝ) := by push_cast; nlinarith
    have hle : (c : ℤ) + (k + k) ≤ 2 + (i1 + i3) := by exact_mod_cast hlt.le
    have h2 : (2 : ℝ) ^ ((c : ℤ) + (k + k)) ≤ (2 : ℝ) ^ (2 + (i1 + i3)) :=
      zpow_le_zpow_right₀ (by norm_num) hle
    rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero,
      zpow_add₀ two_ne_zero, zpow_natCast] at h2
    have hnc : (n : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast Nat.le_pow_clog one_lt_two n
    have hpk : (0 : ℝ) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by positivity
    calc (n : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hnc hpk
      _ ≤ (2 : ℝ) ^ (2 : ℤ) * ((2 : ℝ) ^ i1 * (2 : ℝ) ^ i3) := h2
      _ = 4 * ((2 : ℝ) ^ i1 * (2 : ℝ) ^ i3) := by norm_num

  have hN : ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ≤ 320016 * n * p1 / ε := by
    set X := 2 * n * (⌈40000 * p1 / ε⌉₊ + 1)
    have hX1 : 1 ≤ X := by
      have : 1 ≤ n := by omega
      simp only [X]; nlinarith [Nat.zero_le ⌈40000 * p1 / ε⌉₊]
    have hmU : (Par.std ε a).mU n = Nat.clog 2 X + 1 := rfl
    have h4 : ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ≤ 4 * X := by
      rw [hmU]; exact_mod_cast L_pow_clog_le X hX1
    have hceil : ((⌈40000 * p1 / ε⌉₊ : ℕ) : ℝ) ≤ 40000 * p1 / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hXr : (X : ℝ) ≤ 2 * n * (40000 * p1 / ε + 2) := by
      simp only [X]; push_cast; nlinarith
    have h2 : (2 : ℝ) ≤ 2 * p1 / ε := by
      rw [le_div_iff₀ hε]; nlinarith
    calc ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ≤ 4 * X := h4
      _ ≤ 4 * (2 * n * (40000 * p1 / ε + 2)) := by linarith
      _ ≤ 4 * (2 * n * (40000 * p1 / ε + 2 * p1 / ε)) := by gcongr
      _ = 320016 * n * p1 / ε := by ring

  have hthr : 16 * q1 / ε ≤ ((Par.std ε a).thr n : ℝ) := by
    have hc' : q1 / ε ≤ ((⌈q1 / ε⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have e : ((Par.std ε a).thr n : ℝ) = ((⌈q1 / ε⌉₊ : ℕ) : ℝ) * 16 := by
      show ((⌈q1 / ε⌉₊ * 16 : ℕ) : ℝ) = _; push_cast; ring
    rw [e]; have : 16 * q1 / ε = q1 / ε * 16 := by ring
    rw [this]; linarith
  have hTp : 16 * (lg n : ℝ) * q3 ≤ ((Par.std ε a).Tp n : ℝ) := by
    have hc' : q3 ≤ ((⌈q3⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have e : ((Par.std ε a).Tp n : ℝ) = ((⌈q3⌉₊ : ℕ) : ℝ) * 16 * (lg n : ℝ) := by
      show ((⌈q3⌉₊ * 16 * lg n : ℕ) : ℝ) = _; push_cast; ring
    rw [e]
    have hlg : (0 : ℝ) ≤ lg n := Nat.cast_nonneg _
    nlinarith
  have hlg : (0 : ℝ) ≤ lg n := Nat.cast_nonneg _
  have hq1 : 0 ≤ q1 := (I_npow_pos _).le
  have hq3 : 0 ≤ q3 := (I_npow_pos _).le
  calc ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) * (lg n : ℝ) ≤ 320016 * n * p1 / ε * lg n :=
        mul_le_mul_of_nonneg_right hN hlg
    _ ≤ 64 * (n * (p1 * p1)) * lg n / ε := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
        have : 0 ≤ (n : ℝ) * p1 * lg n := by positivity
        nlinarith
    _ ≤ 64 * (4 * (q1 * q3)) * lg n / ε := by gcongr
    _ = 16 * q1 / ε * (16 * (lg n : ℝ) * q3) := by ring
    _ ≤ ((Par.std ε a).thr n : ℝ) * ((Par.std ε a).Tp n : ℝ) :=
        mul_le_mul hthr hTp (by positivity) (by positivity)

theorem R_std_tail {ε a : ℝ} (hε : 0 < ε) (hε7 : ε ≤ 1 / 10 ^ 7) (ha : 0 < a) (ha' : a ≤ amax ε)
    (hn : (Par.std ε a).n0 ≤ n) :
    (((2 ^ (Par.std ε a).mU n - ((Par.std ε a).thr n + 1) : ℕ) : ℝ)) ^ ((Par.std ε a).Tp n) ≤
      ((2 ^ (Par.std ε a).mU n : ℕ) : ℝ) ^ ((Par.std ε a).Tp n) * ε :=
  R_tail (by positivity) (R_std_peel hε hε7 ha ha' hn) (R_exp_lg_le hε hε7 ha ha' hn)

end Numerics

section Main
variable {P : Par} {n : ℕ} {d : Fin n → Fin n → ℝ}

def Impl.PotReal (im : Impl P d) (Mhat : ℝ) : Prop :=
  ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc u,
    im.pot St ωc u ⊆ univ.filter ((im.cg St ωc).Adj u)

theorem R_tauLaw_xp {c : ℝ} (hP : P.Ok c) (hn : P.n0 ≤ n) {Mhat : ℝ} (im : Impl P d) (St : Stage n)
    (ωc : ΩC P n) (hpot : ∀ u, im.pot St ωc u ⊆ univ.filter ((im.cg St ωc).Adj u))
    (hsize : ((L_nonIso (im.cg St ωc)).card : ℝ) ≤ 2 * Mhat / St.σ) :
    ∑ f : Tup (P.mU n) (P.Tp n), ((peelXp (im.cg St ωc) (im.pot St ωc) (P.thr n) f).card : ℝ) ≤
      ((2 ^ P.mU n : ℕ) : ℝ) ^ (P.Tp n) * (P.ε * (2 * Mhat / St.σ)) := by
  obtain ⟨a, ha, haa, hPstd⟩ := hP.hstd
  have hn' : (Par.std P.ε a).n0 ≤ n := by rw [hPstd] at hn; exact hn
  have ht := R_std_tail hP.hε hP.hε7 ha haa hn'
  rw [← hPstd] at ht
  have hcnt := R_xp_count (im.cg St ωc) (im.pot St ωc) (P.thr n) (P.Tp n) hpot
  have hcnt' : ((∑ f : Tup (P.mU n) (P.Tp n),
      (peelXp (im.cg St ωc) (im.pot St ωc) (P.thr n) f).card : ℕ) : ℝ) ≤
      ((L_nonIso (im.cg St ωc)).card : ℝ) * (((2 ^ P.mU n - (P.thr n + 1) : ℕ) : ℝ)) ^ (P.Tp n) := by
    exact_mod_cast hcnt
  push_cast at hcnt'
  have hU0 : (0 : ℝ) ≤ 2 * Mhat / St.σ := le_trans (Nat.cast_nonneg _) hsize
  calc ∑ f : Tup (P.mU n) (P.Tp n), ((peelXp (im.cg St ωc) (im.pot St ωc) (P.thr n) f).card : ℝ)
      ≤ ((L_nonIso (im.cg St ωc)).card : ℝ) * (((2 ^ P.mU n - (P.thr n + 1) : ℕ) : ℝ)) ^ (P.Tp n) := by
        refine le_of_eq_of_le ?_ hcnt'; rfl
    _ ≤ (2 * Mhat / St.σ) * (((2 ^ P.mU n : ℕ) : ℝ) ^ (P.Tp n) * P.ε) :=
        mul_le_mul hsize ht (by positivity) hU0
    _ = ((2 ^ P.mU n : ℕ) : ℝ) ^ (P.Tp n) * (P.ε * (2 * Mhat / St.σ)) := by ring

theorem TauLaw.of_potReal {c : ℝ} (hP : P.Ok c) (hn : P.n0 ≤ n) {Mhat : ℝ} {im : Impl P d}
    (hr : im.PotReal Mhat) {ωb : ΩB P n} {St : Stage n} (hSt : outcome P d Mhat ωb = .run St)
    (ωc : ΩC P n)
    (hbip : ∃ side : Fin (2 ^ P.mU n) → Bool, ∀ u v, (im.cg St ωc).Adj u v → side u ≠ side v)
    (hsize : ((L_nonIso (im.cg St ωc)).card : ℝ) ≤ 2 * Mhat / St.σ) :
    TauLaw P d Mhat im St ωc :=
  ⟨hbip, hsize, R_tauLaw_xp hP hn im St ωc (hr ωb St hSt ωc) hsize⟩

end Main

end MTSPS9E

end ASM96



open scoped Classical in
open MTSPS9E MetricTSPSublinear in
theorem solution {n : ℕ} {d : Fin n → Fin n → ℝ} {c : ℝ} {P : Par} (hP : P.Ok c) (hd : DoublingMST.IsMetric d) {Mhat : ℝ} (hM1 : DoublingMST.mstWeight d ≤ Mhat) (hn : P.n0 ≤ n) (im : Impl P d) (him : im.Lawful2 Mhat) (ωb : ΩB P n) (hb : BaseGood P d ωb) (St : Stage n) (hSt : outcome P d Mhat ωb = .run St) (ωc : ΩC P n) :
    prob (fun ωe : ΩE P n => ¬ (im.tau St ωc / 2 - P.ε * Mhat ≤ tauHat P d Mhat im St ωc ωe.2 ∧ tauHat P d Mhat im St ωc ωe.2 ≤ im.tau St ωc)) ≤ 1 / 24 :=
  MTSPS9E.tauHat_acc_pf hP hd hM1 hn im him.toLawful ωb hb St hSt ωc (TauLaw.of_potReal hP hn him.pot_real hSt ωc (him.cg_bip ωb St hSt ωc) (him.cg_size ωb St hSt ωc))
