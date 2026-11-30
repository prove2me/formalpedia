-- Prove2me | solution 1 for MetricMSO.inequality_1
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T09:35:27.146238+00:00
-- url     : https://prove2.me/submissions/4909ba6d-cea9-4fd3-b601-f5a4eebc26e5

import Theorems.hex_03.hex_85.Thm_OPG500Counterexample_finite_geodesic_cycles_generate
import Definitions.hex_15.hex_50.Def_MetricMSO_cbl
import Definitions.hex_d7.hex_a4.Def_MetricMSO_gcl
import Definitions.hex_3e.hex_a2.Def_opg500_weighted_cycle_models
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Star
import Definitions.hex_17.hex_ea.Def_MetricMSO_ctw
import Definitions.hex_b6.hex_b4.Def_PlantedSubgraphLD_tw
import Mathlib.Order.Lattice.Nat
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace FPTMetricIneq

/-- Forgetting an extra restriction cannot raise the least feasible width. -/
theorem minWidth_mono {ordinary constrained : Set ℕ}
    (h : constrained ⊆ ordinary) (hn : constrained.Nonempty) :
    sInf ordinary ≤ sInf constrained :=
  Nat.sInf_le (h (Nat.sInf_mem hn))

/-- Converts a bag certificate with three vertices into the desired doubled-width
bound. The six local distance bounds come from three paths routed via a
Steiner junction. This is the parity-safe estimate in Diestel–Müller Lemma 7.1. -/
theorem doubleWidth_of_threePaths {cycleLen width ab bc ca x y z : ℕ}
    (hcycle : cycleLen ≤ ab + bc + ca)
    (hab : ab ≤ x + y) (hbc : bc ≤ y + z) (hca : ca ≤ z + x)
    (htree : x + y + z ≤ width) :
    cycleLen ≤ 2 * width := by
  omega

/-- The diameter (antipodal pair) case of Diestel–Müller Lemma 7.1. -/
theorem doubleWidth_of_diameter {cycleLen width d : ℕ}
    (hcycle : cycleLen ≤ 2 * d) (hd : d ≤ width) :
    cycleLen ≤ 2 * width := by
  omega

end FPTMetricIneq

namespace FPTMetricIneq

open RobertsonSeymour1986.GM5

/-- The leaves of the bag tree are the connected components; the center gets an empty bag.
This works for an empty graph as well as for a graph with several components. -/
theorem connectedWidthWitness {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ k : ℕ, ∃ (T : Type) (_ : Fintype T) (t : SimpleGraph T) (X : T → Finset V),
      IsTreeDecomposition G t X ∧ (∀ s, (X s).card ≤ k + 1) ∧
      ∀ s, (X s).Nonempty → (G.induce ((X s : Finset V) : Set V)).Connected := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let T := Option G.ConnectedComponent
  let t : SimpleGraph T := SimpleGraph.starGraph none
  let X : T → Finset V := fun s =>
    Finset.univ.filter fun v => s = some (G.connectedComponentMk v)
  have hx (s : T) (v : V) : v ∈ X s ↔ s = some (G.connectedComponentMk v) := by
    simp [X]
  refine ⟨Fintype.card V, T, inferInstance, t, X, ?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.isTree_starGraph _, ?_, ?_, ?_⟩
    · intro v
      exact ⟨some (G.connectedComponentMk v), (hx _ _).2 rfl⟩
    · intro u v huv
      refine ⟨some (G.connectedComponentMk u), (hx _ _).2 rfl, (hx _ _).2 ?_⟩
      exact congrArg some (SimpleGraph.ConnectedComponent.sound huv.reachable)
    · intro s s' s'' p hp hsp v hv
      obtain ⟨hv₁,hv₂⟩ := Finset.mem_inter.mp hv
      have hs : s = s'' := ((hx _ _).1 hv₁).trans (((hx _ _).1 hv₂).symm)
      subst s''
      have hnil : p = SimpleGraph.Walk.nil := (SimpleGraph.Walk.isPath_iff_nil.mp hp).eq_nil
      subst p
      have he : s' = s := by simpa using hsp
      simpa [he] using hv₁
  · intro s
    exact (Finset.card_le_univ _).trans (Nat.le_succ _)
  · intro s hn
    cases s with
    | none =>
      obtain ⟨v,hv⟩ := hn
      have h : (none : T) = some (G.connectedComponentMk v) := (hx _ _).1 hv
      cases h
    | some C =>
      have he : ((X (some C) : Finset V) : Set V) = C.supp := by
        ext v
        change v ∈ X (some C) ↔ v ∈ C.supp
        rw [hx, SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact ⟨fun h => (Option.some.inj h).symm, fun h => congrArg some h.symm⟩
      rw [he]
      exact C.connected_toSimpleGraph

/-- The third conjunct of Prove2Me's MetricMSO inequality (1), on the exact
platform definitions. -/
theorem tw_le_ctw {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    PlantedSubgraphLD.tw G ≤ MetricMSO.ctw G := by
  unfold PlantedSubgraphLD.tw MetricMSO.ctw
  apply minWidth_mono
  · rintro k ⟨T, fT, t, X, hd, hw, _⟩
    exact ⟨T, fT, t, X, hd, hw⟩
  · exact connectedWidthWitness G

end FPTMetricIneq


namespace FPTMetricIneq

/-- Three terminals in a connected graph have perimeter at most twice its number of
vertices minus two. Take an x-y path, and stop a z-x path the first time it hits it. -/
theorem dist_perimeter_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (x y z : V) :
    G.dist x y + G.dist y z + G.dist z x ≤ 2 * (Fintype.card V - 1) := by
  obtain ⟨p, hp, _⟩ := hG.exists_path_of_dist x y
  obtain ⟨r, hr, _⟩ := hG.exists_path_of_dist z x
  let s := p.support.toFinset
  have hs : {w ∈ s | w ∈ r.support}.Nonempty := by
    exact ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, r.end_mem_support⟩⟩
  obtain ⟨w, hws, hwr, hfirst⟩ := r.exists_mem_support_forall_mem_support_imp_eq s hs
  let q := r.takeUntil w hwr
  let t := q.support.toFinset
  have hq : q.IsPath := hr.takeUntil hwr
  have hst : s ∩ t = {w} := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun hv => hfirst v hv.1 (List.mem_toFinset.mp hv.2),
      fun hv => hv ▸ ⟨hws, List.mem_toFinset.mpr q.end_mem_support⟩⟩
  have hcs : s.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support]
  have hct : t.card = q.length + 1 := by
    rw [List.toFinset_card_of_nodup hq.support_nodup, q.length_support]
  have hcard := Finset.card_union_add_card_inter s t
  rw [hst, Finset.card_singleton, hcs, hct] at hcard
  have hun := Finset.card_le_univ (s ∪ t)
  have hwp := List.mem_toFinset.mp hws
  have hsplit : (p.takeUntil w hwp).length + (p.dropUntil w hwp).length = p.length := by
    rw [← SimpleGraph.Walk.length_append, p.take_spec hwp]
  have hxy := SimpleGraph.dist_le p
  have hyz := SimpleGraph.dist_le ((p.dropUntil w hwp).reverse.append q.reverse)
  have hzx := SimpleGraph.dist_le (q.append (p.takeUntil w hwp).reverse)
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hyz hzx
  omega

end FPTMetricIneq

namespace FPTMetricIneq

/-- Once a connected bag has three suitable cycle vertices, the ambient metric
already certifies its necessary width. No decomposition data enter this lemma. -/
theorem doubleWidth_of_bag_perimeter {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (B : Finset V) (hB : (G.induce (B : Set V)).Connected)
    (x y z : B) {cycleLen width : ℕ}
    (hcycle : cycleLen ≤ G.dist x y + G.dist y z + G.dist z x)
    (hwidth : B.card ≤ width + 1) :
    cycleLen ≤ 2 * width := by
  let H := G.induce (B : Set V)
  let f : H →g G := ⟨Subtype.val, fun h => h⟩
  have hmap (a b : B) : G.dist a b ≤ H.dist a b := by
    obtain ⟨p, _, hp⟩ := hB.exists_path_of_dist a b
    have hpmap := SimpleGraph.dist_le (p.map f)
    rw [SimpleGraph.Walk.length_map, hp] at hpmap
    exact hpmap
  have htriangle := dist_perimeter_le H hB x y z
  have hbc : Fintype.card (B : Set V) = B.card :=
    (Fintype.card_congr (Equiv.refl (B : Set V) : (B : Set V) ≃ B)).trans (Fintype.card_coe B)
  rw [hbc] at htriangle
  have hxy := hmap x y
  have hyz := hmap y z
  have hzx := hmap z x
  omega

end FPTMetricIneq


namespace FPTMetricIneq

open SimpleGraph

/-- A vertex subset containing every path between any two members. -/
def PathConvex {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ {a b : V}, a ∈ S → b ∈ S → ∀ (p : G.Walk a b), p.IsPath →
    ∀ x ∈ p.support, x ∈ S

private theorem append_isPath_of_meet {V : Type} {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ v ∈ p.support, v ∈ q.support → v = b) :
    (p.append q).IsPath := by
  have hd : p.support.dropLast.Nodup := hp.support_nodup.sublist (List.dropLast_sublist _)
  have hh : p.support.dropLast.Disjoint q.support := by
    intro v hv hqv
    have hvb := h v (List.mem_of_mem_dropLast hv) hqv
    subst v
    have hn := hp.support_nodup
    rw [← p.dropLast_support_concat] at hn
    exact (List.disjoint_of_nodup_append hn) hv (by simp)
  exact Walk.IsPath.mk' (p.support_append_eq_support_dropLast_append q ▸ hd.append hq.support_nodup hh)

/-- A nearest point of a nonempty path-convex set is its gate from the root. -/
theorem nearest_gate {V : Type} [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (S : Finset V) (hne : S.Nonempty) (hc : PathConvex G S) :
    ∃ a ∈ S, ∀ x ∈ S, ∀ p : G.Walk r x, p.IsPath → a ∈ p.support := by
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image (G.dist r) hne
  refine ⟨a, ha, ?_⟩
  intro x hx p hp
  obtain ⟨q, hq, hqd⟩ := hG.connected.exists_path_of_dist a r
  let s := p.support.toFinset
  have hs : {w ∈ s | w ∈ q.support}.Nonempty := by
    exact ⟨r, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, q.end_mem_support⟩⟩
  obtain ⟨w, hws, hwq, hfirst⟩ := q.exists_mem_support_forall_mem_support_imp_eq s hs
  have hwp := List.mem_toFinset.mp hws
  let t := q.takeUntil w hwq
  let u := p.dropUntil w hwp
  have ht : t.IsPath := hq.takeUntil hwq
  have hu : u.IsPath := hp.dropUntil hwp
  have hpath : (t.append u).IsPath := append_isPath_of_meet ht hu fun v hv hvu =>
    hfirst v (List.mem_toFinset.mpr (p.support_dropUntil_subset_support hwp hvu)) hv
  have hwS : w ∈ S := hc ha hx (t.append u) hpath w
    ((t.mem_support_append_iff u).mpr (Or.inl t.end_mem_support))
  have hle : G.dist r a ≤ G.dist r w := hmin w hwS
  have hsplit : t.length + (q.dropUntil w hwq).length = q.length := by
    rw [← Walk.length_append, q.take_spec hwq]
  have hdrop := dist_le (q.dropUntil w hwq)
  rw [dist_comm (u := r) (v := a), dist_comm (u := r) (v := w)] at hle
  have hz : t.length = 0 := by omega
  have haw : a = w := ht.nil_iff_eq.mp (Walk.length_eq_zero_iff.mp hz)
  exact haw.symm ▸ hwp

private theorem treePath_length_eq_dist {V : Type} {G : SimpleGraph V} (hG : G.IsTree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q, hq, hqd⟩ := hG.connected.exists_path_of_dist x y
  rw [(hG.existsUnique_path x y).unique hp hq, hqd]

/-- Along a rooted tree path, larger depth means occurring no earlier. -/
private theorem mem_suffix_of_depth_ge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsTree) {r x a b : V} (p : G.Walk r x) (hp : p.IsPath)
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hab : G.dist r b ≤ G.dist r a) :
    a ∈ (p.dropUntil b hb).support := by
  rw [← treePath_length_eq_dist hG _ (hp.takeUntil hb),
      ← treePath_length_eq_dist hG _ (hp.takeUntil ha),
      p.length_takeUntil hb, p.length_takeUntil ha] at hab
  have hget : (p.drop (p.support.idxOf b)).getVert
        (p.support.idxOf a - p.support.idxOf b) = a := by
    rw [p.drop_getVert, Nat.add_sub_of_le hab, p.getVert_support_idxOf ha]
  have hm : a ∈ (p.drop (p.support.idxOf b)).support := by
    rw [← hget]
    exact (p.drop _).getVert_mem_support _
  rw [p.dropUntil_eq_drop, Walk.support_copy]
  exact hm

/-- Helly's property for pairwise-intersecting nonempty path-convex sets in a
tree, with a finite nonempty family. -/
theorem tree_helly {V I : Type} [DecidableEq V] [Fintype I] [Nonempty I]
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) (S : I → Finset V)
    (hne : ∀ i, (S i).Nonempty) (hc : ∀ i, PathConvex G (S i))
    (hp : ∀ i j, ∃ x ∈ S i, x ∈ S j) :
    ∃ a, ∀ i, a ∈ S i := by
  classical
  let a (i : I) := Classical.choose (nearest_gate hG r (S i) (hne i) (hc i))
  have ha (i : I) := Classical.choose_spec (nearest_gate hG r (S i) (hne i) (hc i))
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I)
    (fun i => G.dist r (a i)) Finset.univ_nonempty
  refine ⟨a i, ?_⟩
  intro j
  obtain ⟨x, hxi, hxj⟩ := hp i j
  obtain ⟨p, hp', _⟩ := hG.connected.exists_path_of_dist r x
  have hai : a i ∈ p.support := (ha i).2 x hxi p hp'
  have haj : a j ∈ p.support := (ha j).2 x hxj p hp'
  have hdepth : G.dist r (a j) ≤ G.dist r (a i) := hmax j (Finset.mem_univ _)
  exact hc j (ha j).1 hxj _ (hp'.dropUntil haj) _ (mem_suffix_of_depth_ge hG p hp' hai haj hdepth)

end FPTMetricIneq

namespace FPTMetricIneq

open SimpleGraph RobertsonSeymour1986.GM5

/-- The bags meeting a connected vertex set are path-convex in the bag tree. -/
theorem bagHits_pathConvex {V T : Type} [DecidableEq V] [Fintype T] [DecidableEq T]
    (G : SimpleGraph V) (t : SimpleGraph T) (X : T → Finset V)
    (h : IsTreeDecomposition G t X) (B : Finset V) (hB : (G.induce (B : Set V)).Connected) :
    PathConvex t ({s ∈ (Finset.univ : Finset T) | ∃ v ∈ B, v ∈ X s}) := by
  classical
  have hwalk {u v : (B : Set V)} (p : (G.induce (B : Set V)).Walk u v) :
      ∀ s₁ s₂ : T, u.val ∈ X s₁ → v.val ∈ X s₂ →
      ∃ q : t.Walk s₁ s₂, ∀ s ∈ q.support, ∃ v ∈ B, v ∈ X s := by
    induction p with
    | @nil u =>
      intro s₁ s₂ hu hv
      obtain ⟨q, hq, _⟩ := h.1.connected.exists_path_of_dist s₁ s₂
      exact ⟨q, fun s hs => ⟨u.val, u.property, h.2.2.2 _ _ _ q hq hs (Finset.mem_inter.mpr ⟨hu,hv⟩)⟩⟩
    | @cons u w v hadj p ih =>
      intro s₁ s₂ hu hv
      obtain ⟨s', hus', hws'⟩ := h.2.2.1 _ _ hadj
      obtain ⟨q₁, hq₁, _⟩ := h.1.connected.exists_path_of_dist s₁ s'
      obtain ⟨q₂, hq₂⟩ := ih s' s₂ hws' hv
      refine ⟨q₁.append q₂, ?_⟩
      intro s hs
      rcases (q₁.mem_support_append_iff q₂).mp hs with h₁ | h₂
      · exact ⟨u.val, u.property, h.2.2.2 _ _ _ q₁ hq₁ h₁ (Finset.mem_inter.mpr ⟨hu,hus'⟩)⟩
      · exact hq₂ s h₂
  intro s₁ s₂ hs₁ hs₂ p hp s hs
  obtain ⟨u, huB, hu⟩ := (Finset.mem_filter.mp hs₁).2
  obtain ⟨v, hvB, hv⟩ := (Finset.mem_filter.mp hs₂).2
  obtain ⟨q₀, _, _⟩ := hB.exists_path_of_dist ⟨u, huB⟩ ⟨v, hvB⟩
  obtain ⟨q, hq⟩ := hwalk q₀ s₁ s₂ hu hv
  have he := (h.1.existsUnique_path s₁ s₂).unique hp q.bypass_isPath
  rw [he] at hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq s (q.support_bypass_subset_support hs)⟩

/-- A finite bramble (touching connected sets) is collectively hit by one bag. -/
theorem bag_hits_bramble {V T I : Type} [DecidableEq V] [Fintype T] [DecidableEq T]
    [Fintype I] [Nonempty I]
    (G : SimpleGraph V) (t : SimpleGraph T) (X : T → Finset V)
    (h : IsTreeDecomposition G t X) (B : I → Finset V)
    (hne : ∀ i, (B i).Nonempty) (hconn : ∀ i, (G.induce (B i : Set V)).Connected)
    (htouch : ∀ i j, ∃ u ∈ B i, ∃ v ∈ B j, u = v ∨ G.Adj u v) :
    ∃ s : T, ∀ i, ∃ v ∈ B i, v ∈ X s := by
  classical
  let S (i : I) : Finset T := {s ∈ Finset.univ | ∃ v ∈ B i, v ∈ X s}
  obtain ⟨r⟩ := h.1.connected.nonempty
  have hS (i : I) : (S i).Nonempty := by
    obtain ⟨v, hv⟩ := hne i
    obtain ⟨s, hs⟩ := h.2.1 v
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hs⟩⟩
  have hij (i j : I) : ∃ s ∈ S i, s ∈ S j := by
    obtain ⟨u, hu, v, hv, he | hadj⟩ := htouch i j
    · subst v
      obtain ⟨s, hs⟩ := h.2.1 u
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hv, hs⟩⟩
    · obtain ⟨s, hsu, hsv⟩ := h.2.2.1 _ _ hadj
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, hsu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hsv⟩⟩
  obtain ⟨s, hs⟩ := tree_helly h.1 r S hS (fun i => bagHits_pathConvex G t X h (B i) (hconn i)) hij
  exact ⟨s, fun i => (Finset.mem_filter.mp (hs i)).2⟩
end FPTMetricIneq

namespace FPTMetricIneq

open SimpleGraph
open OPG500Counterexample (EdgeWeight Cycle CycleList.edgeVectorSum IsPositive)

private theorem cycle_weightedLength_one {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    OPG500Counterexample.Walk.weightedLength (fun _ => (1:ℝ)) p = (p.length : ℝ) := by
  simp [OPG500Counterexample.Walk.weightedLength, OPG500Counterexample.Walk.edgeList, List.map_map, Function.comp_def, SimpleGraph.Walk.length_edges]

private theorem shortest_unit_length {V : Type} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : OPG500Counterexample.Walk.IsShortest (fun _ => (1:ℝ)) p) :
    p.length = G.dist u v := by
  obtain ⟨q, hq, hlen⟩ := p.reachable.exists_path_of_dist
  have hh := hp.2 q hq
  rw [cycle_weightedLength_one, cycle_weightedLength_one, hlen] at hh
  exact Nat.le_antisymm (by exact_mod_cast hh) (dist_le p)

private theorem card_cycle_support {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (h : p.IsCycle) :
    p.support.toFinset.card = p.length := by
  have hset : p.support.toFinset = p.support.tail.toFinset := by
    ext w
    simp only [List.mem_toFinset]
    rw [p.mem_support_iff]
    exact ⟨fun hw => hw.elim (fun he => he ▸ p.end_mem_tail_support h.not_nil) id, Or.inr⟩
  rw [hset, List.toFinset_card_of_nodup h.support_nodup, List.length_tail, p.length_support]
  omega

theorem unitGeodesic_to_metric {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (C : Cycle G) (hg : C.IsGeodesic fun _ => (1:ℝ)) :
    MetricMSO.IsGeodesicCycleSet G C.walk.support.toFinset := by
  constructor
  · refine ⟨C.base, C.walk, C.isCycle, rfl, ?_⟩
    intro x hx y hy hadj
    obtain ⟨p, hp, hs⟩ := hg (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    have hlen := shortest_unit_length p hp
    rw [dist_eq_one_iff_adj.mpr hadj] at hlen
    have he := Walk.eq_of_length_le_one (p := p) (q := hadj.toWalk) (Nat.le_of_eq hlen)
      (by simp)
    rw [he] at hs
    exact hs (by simp)
  · intro x hx y hy
    let s : Set V := (C.walk.support.toFinset : Set V)
    let H := G.induce s
    obtain ⟨p, hp, hs⟩ := hg (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
    have hlen := shortest_unit_length p hp
    have hsupport (z : V) (hz : z ∈ p.support) : z ∈ s := by
      classical
      by_cases hnil : p.Nil
      · rw [Walk.nil_iff_support_eq.mp hnil] at hz
        have he : z = x := List.mem_singleton.mp hz
        exact he.symm ▸ hx
      · obtain ⟨e,he,hez⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hz
        exact List.mem_toFinset.mpr (Walk.mem_support_of_mem_edges (hs he) hez)
    let p' := p.induce s hsupport
    have hp' : p'.length = p.length := by
      rw [← Walk.length_map (f := (SimpleGraph.Embedding.induce s).toHom)]
      rw [Walk.map_induce]; rfl
    change H.dist ⟨x, hx⟩ ⟨y, hy⟩ = G.dist x y
    apply Nat.le_antisymm
    · exact (dist_le p').trans (by rw [hp', hlen])
    · obtain ⟨q, _, hq⟩ := p'.reachable.exists_path_of_dist
      have hb := dist_le (q.map (SimpleGraph.Embedding.induce s).toHom)
      rw [Walk.length_map, hq] at hb
      exact hb

end FPTMetricIneq

namespace FPTMetricIneq

open SimpleGraph
open OPG500Counterexample (Cycle)

private theorem gcl_set_bdd {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {k | ∃ C : Finset V, MetricMSO.IsGeodesicCycleSet G C ∧ C.card = k} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨C, _, rfl⟩
  exact Finset.card_le_univ _

private theorem unit_cycle_length_le_gcl {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (C : Cycle G) (hC : C.IsGeodesic (fun _ => (1:ℝ))) :
    C.walk.length ≤ MetricMSO.gcl G :=
  le_csSup (gcl_set_bdd G)
    ⟨_, unitGeodesic_to_metric C hC, card_cycle_support C.walk C.isCycle⟩

private theorem cycleList_mem_shortCycleSpan {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (cs : List (Cycle G))
    (hs : ∀ D ∈ cs, D.IsGeodesic (fun _ => (1:ℝ))) :
    OPG500Counterexample.CycleList.edgeVectorSum cs ∈ MetricMSO.shortCycleSpan G (MetricMSO.gcl G) := by
  classical
  induction cs with
  | nil =>
      exact (MetricMSO.shortCycleSpan G (MetricMSO.gcl G)).zero_mem
  | cons D ds ih =>
      have hD := hs D List.mem_cons_self
      have hd := ih (fun c hc => hs c (List.mem_cons_of_mem D hc))
      have hv : MetricMSO.cycleVec D.walk ∈ MetricMSO.shortCycleSpan G (MetricMSO.gcl G) :=
        Submodule.subset_span ⟨_, _, D.isCycle, unit_cycle_length_le_gcl D hD, rfl⟩
      have he : OPG500Counterexample.CycleList.edgeVectorSum (D :: ds) =
          MetricMSO.cycleVec D.walk + OPG500Counterexample.CycleList.edgeVectorSum ds := by
        funext e
        by_cases h : e ∈ D.walk.edges <;>
          simp [OPG500Counterexample.CycleList.edgeVectorSum, OPG500Counterexample.Cycle.edgeVector,
            MetricMSO.cycleVec, h]
      rw [he]
      exact Submodule.add_mem _ hv hd

/-- The first conjunct of the exact card follows from the same-version
Prove2Me statement OPG500Counterexample.finite_geodesic_cycles_generate.
The input is precisely its specialization to unit edge weights; this helper
is independently verified without importing any theorem placeholder. -/
theorem cbl_le_gcl_of_unit_generator {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (gen : ∀ C : Cycle G, ∃ cs : List (Cycle G),
      (∀ D ∈ cs, D.IsGeodesic (fun _ => (1:ℝ))) ∧
        OPG500Counterexample.CycleList.edgeVectorSum cs = C.edgeVector) :
    MetricMSO.cbl G ≤ MetricMSO.gcl G := by
  classical
  apply Nat.sInf_le
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro f ⟨v,p,hp,_,rfl⟩
    exact Submodule.subset_span ⟨v,p,hp,rfl⟩
  · apply Submodule.span_le.mpr
    rintro f ⟨v,p,hp,rfl⟩
    let C : Cycle G := ⟨v,p,hp⟩
    obtain ⟨cs,hcs,he⟩ := gen C
    have h := cycleList_mem_shortCycleSpan cs hcs
    rw [he] at h
    have hv : MetricMSO.cycleVec p = C.edgeVector := by
      funext e
      by_cases hz : e ∈ p.edges <;> simp [MetricMSO.cycleVec, OPG500Counterexample.Cycle.edgeVector, C,hz]
    rwa [hv]

end FPTMetricIneq

open scoped Sym2
namespace FPTMetricIneq
open SimpleGraph

def CircleNear (n i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ i=0 ∧ j+1=n ∨ j=0 ∧ i+1=n

def CircleDist (n i j : ℕ) : ℕ :=
  min ((i-j)+(j-i)) (n-((i-j)+(j-i)))

theorem circleDist_step {n i j k : ℕ} (hi : i<n) (hj : j<n) (hk : k<n)
    (h : CircleNear n i j) :
    CircleDist n i k ≤ (CircleDist n j k)+1 := by
  unfold CircleNear at h
  unfold CircleDist
  rcases h with h | h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega

/-- A graph with all edges going to circular neighbours cannot shortcut the
circular distance in any walk. -/
theorem circleDist_le_walk {V : Type} {G : SimpleGraph V} (n : ℕ) (coord : V → Fin n)
    (h : ∀ ⦃u v⦄, G.Adj u v → CircleNear n (coord u).val (coord v).val)
    {u v : V} (p : G.Walk u v) :
    CircleDist n (coord u).val (coord v).val ≤ p.length := by
  induction p with
  | nil => simp [CircleDist]
  | @cons u w v he p ih =>
    have hh := circleDist_step (coord u).isLt (coord w).isLt (coord v).isLt (h he)
    simp only [Walk.length_cons]
    omega

def cycleIndex {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V} (c : G.Walk v v) :
    Fin c.length → (c.support.toFinset : Set V) := fun i =>
  ⟨c.getVert i.val, List.mem_toFinset.mpr (c.getVert_mem_support i.val)⟩

end FPTMetricIneq

namespace FPTMetricIneq
open SimpleGraph

theorem cycleIndex_bijective {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) : Function.Bijective (cycleIndex c) := by
  constructor
  · intro i j h
    apply Fin.ext
    exact hc.getVert_injOn' (by have := i.isLt; simp; omega)
      (by have := j.isLt; simp; omega) (congrArg Subtype.val h)
  · intro z
    have hz : z.val ∈ c.support := List.mem_toFinset.mp z.property
    obtain ⟨i,hi,hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rcases hlen.eq_or_lt with he | hl
    · subst i
      have hpos := hc.three_le_length
      use ⟨0, by omega⟩
      apply Subtype.ext
      simpa [cycleIndex] using hi
    · use ⟨i, hl⟩
      exact Subtype.ext hi

noncomputable def cycleCoord {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle) : (c.support.toFinset : Set V) ≃ Fin c.length :=
  (Equiv.ofBijective (cycleIndex c) (cycleIndex_bijective hc)).symm

private theorem getVert_mod_succ {V : Type} {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) {i : ℕ} (hi : i < c.length) :
    c.getVert ((i+1) % c.length) = c.getVert (i+1) := by
  by_cases h : i + 1 < c.length
  · rw [Nat.mod_eq_of_lt h]
  · have he : i+1 = c.length := by omega
    rw [he, Nat.mod_self]
    simp

theorem near_of_cycleIndex_adj {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle)
    (hchord : ∀ u ∈ c.support, ∀ w ∈ c.support, G.Adj u w → s(u,w) ∈ c.edges)
    {i j : Fin c.length} (h : G.Adj (cycleIndex c i).val (cycleIndex c j).val) :
    CircleNear c.length i.val j.val := by
  have he := hchord _ (c.getVert_mem_support i.val) _ (c.getVert_mem_support j.val) h
  obtain ⟨k, hk, hkedge⟩ := (c.mk_mem_edges_iff_exists.mp he)
  let k₁ : Fin c.length := ⟨k, hk⟩
  let k₂ : Fin c.length := ⟨(k + 1) % c.length, Nat.mod_lt _ (by omega)⟩
  have hkedge := hkedge.symm
  rw [← getVert_mod_succ c hk] at hkedge
  have hh : i = k₁ ∧ j = k₂ ∨ i = k₂ ∧ j = k₁ := by
    have hinj := (cycleIndex_bijective hc).1
    rcases (Sym2.mk_eq_mk_iff (p:= (c.getVert i.val,c.getVert j.val)) (q:= (c.getVert k,c.getVert ((k+1)%c.length)))).mp hkedge with hl | hr
    · exact Or.inl ⟨hinj (Subtype.ext (congrArg Prod.fst hl)),
        hinj (Subtype.ext (congrArg Prod.snd hl))⟩
    · exact Or.inr ⟨hinj (Subtype.ext (congrArg Prod.fst hr)),
        hinj (Subtype.ext (congrArg Prod.snd hr))⟩
  have hk₁₂ : CircleNear c.length k₁.val k₂.val := by
    by_cases ht : k+1 < c.length
    · exact Or.inl ((Nat.mod_eq_of_lt ht).symm)
    · have hkn : k+1 = c.length := by omega
      exact Or.inr (Or.inr (Or.inr ⟨by simp [k₂, hkn], hkn⟩))
  have hcomm {n a b : ℕ} (h : CircleNear n a b) : CircleNear n b a := by
    unfold CircleNear at *
    tauto
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hk₁₂
  · exact hcomm hk₁₂

theorem circleDist_le_induced_cycle_dist {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V}
    {c : G.Walk v v} (hc : c.IsCycle)
    (hchord : ∀ u ∈ c.support, ∀ w ∈ c.support, G.Adj u w → s(u,w) ∈ c.edges)
    (i j : Fin c.length) :
    CircleDist c.length i.val j.val ≤
      (G.induce (c.support.toFinset : Set V)).dist (cycleIndex c i) (cycleIndex c j) := by
  let H := G.induce (c.support.toFinset : Set V)
  have hH : H.Connected := by
    have hs : (c.support.toFinset : Set V) = {v | v ∈ c.support} := by
      ext w
      simp
    exact Eq.mpr (congrArg (fun S : Set V => (G.induce S).Connected) hs) c.connected_induce_support
  obtain ⟨p, _, hp⟩ := hH.exists_path_of_dist (cycleIndex c i) (cycleIndex c j)
  have hnear {u w : (c.support.toFinset : Set V)} (ha : H.Adj u w) :
      CircleNear c.length (cycleCoord hc u).val (cycleCoord hc w).val := by
    have he (x : (c.support.toFinset : Set V)) : cycleIndex c (cycleCoord hc x) = x :=
      (cycleCoord hc).symm_apply_apply x
    apply near_of_cycleIndex_adj hc hchord
    rw [he, he]
    exact ha
  have hd := circleDist_le_walk c.length (cycleCoord hc) (fun _ _ ha => hnear ha) p
  have hei : cycleCoord hc (cycleIndex c i) = i := (cycleCoord hc).apply_symm_apply i
  have hej : cycleCoord hc (cycleIndex c j) = j := (cycleCoord hc).apply_symm_apply j
  rw [hei, hej, hp] at hd
  exact hd

end FPTMetricIneq

open SimpleGraph

namespace FPTMetricIneq

def walkSlice {V : Type} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) (start : ℕ) :
    (len : ℕ) → G.Walk (f start) (f (start+len))
  | 0 => .nil
  | k+1 => (walkSlice f hf start k).concat (hf (start+k))

theorem mem_support_walkSlice {V : Type} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) (start len : ℕ) (v : V) :
    v ∈ (walkSlice f hf start len).support ↔ ∃ i ≤ len, v = f (start+i) := by
  induction len with
  | zero => simp [walkSlice]
  | succ k ih =>
    simp only [walkSlice, Walk.support_concat, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i,hi,he⟩ | h)
      · exact ⟨i, Nat.le_succ_of_le hi, he⟩
      · exact ⟨k+1, le_rfl, h⟩
    · rintro ⟨i,hi,he⟩
      by_cases h : i ≤ k
      · exact Or.inl ⟨i,h,he⟩
      · have hi' : i = k + 1 := by omega
        exact Or.inr (hi' ▸ he)

def arcBag {V : Type} [DecidableEq V] {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) (h start : ℕ) : Finset V :=
  (walkSlice f hf start (h-1)).support.toFinset

theorem mem_arcBag {V : Type} [DecidableEq V] {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) {h : ℕ} (hh : 0<h) (start : ℕ) (v : V) :
    v ∈ arcBag f hf h start ↔ ∃ i < h, v = f (start+i) := by
  simp only [arcBag, List.mem_toFinset, mem_support_walkSlice]
  constructor
  · rintro ⟨i,hi,he⟩; exact ⟨i,by omega,he⟩
  · rintro ⟨i,hi,he⟩; exact ⟨i,by omega,he⟩

theorem arcBag_nonempty {V : Type} [DecidableEq V] {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) (h start : ℕ) :
    (arcBag f hf h start).Nonempty :=
  ⟨f start, List.mem_toFinset.mpr (walkSlice f hf start (h-1)).start_mem_support⟩

theorem arcBag_connected {V : Type} [DecidableEq V] {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) (h start : ℕ) :
    (G.induce (arcBag f hf h start : Set V)).Connected := by
  let p := walkSlice f hf start (h-1)
  have hs : (arcBag f hf h start : Set V) = {v | v ∈ p.support} := by
    ext v
    simp [arcBag,p]
  exact Eq.mpr (congrArg (fun S : Set V => (G.induce S).Connected) hs) p.connected_induce_support

private theorem arcBag_period {V : Type} [DecidableEq V] {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) {h n : ℕ} (hh : 0<h)
    (hperiod : ∀ i, f (i+n) = f i) (i : ℕ) :
    arcBag f hf h (i+n) = arcBag f hf h i := by
  ext v
  simp only [mem_arcBag f hf hh, Nat.add_right_comm i n, hperiod]

private theorem arcBag_touches_linear {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (f : ℕ → V) (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) {h i j : ℕ}
    (hh : 0<h) (hij : i ≤ j) (hgap : j ≤ i+h) :
    ∃ u ∈ arcBag f hf h i, ∃ v ∈ arcBag f hf h j, u=v ∨ G.Adj u v := by
  have hm₀ : f j ∈ arcBag f hf h j :=
    (mem_arcBag f hf hh j _).mpr ⟨0,hh,by simp⟩
  by_cases he : j=i+h
  · refine ⟨f (i+(h-1)), (mem_arcBag f hf hh _ _).mpr ⟨h-1, by omega, rfl⟩,
      f j, hm₀, Or.inr ?_⟩
    rw [show j=i+(h-1)+1 by omega]
    exact hf _
  · refine ⟨f j, (mem_arcBag f hf hh _ _).mpr ⟨j-i,by omega,?_⟩,
      f j,hm₀,Or.inl rfl⟩
    rw [Nat.add_sub_of_le hij]

theorem arcBag_touches {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (f : ℕ → V) (hf : ∀ i : ℕ, G.Adj (f i) (f (i+1))) {h n : ℕ}
    (hh : 0<h) (hn : n ≤ 2*h+1) (hperiod : ∀ i, f (i+n) = f i)
    (i j : Fin n) :
    ∃ u ∈ arcBag f hf h i.val, ∃ v ∈ arcBag f hf h j.val, u=v ∨ G.Adj u v := by
  have hswap {a b : ℕ}
      (hhit : ∃ u ∈ arcBag f hf h a, ∃ v ∈ arcBag f hf h b, u=v ∨ G.Adj u v) :
      ∃ u ∈ arcBag f hf h b, ∃ v ∈ arcBag f hf h a, u=v ∨ G.Adj u v := by
    obtain ⟨u,hu,v,hv,he | ha⟩ := hhit
    · exact ⟨v,hv,u,hu,Or.inl he.symm⟩
    · exact ⟨v,hv,u,hu,Or.inr ha.symm⟩
  by_cases hij : i.val ≤ j.val
  · by_cases hg : j.val ≤ i.val+h
    · exact arcBag_touches_linear f hf hh hij hg
    · have hij' : j.val ≤ i.val+n := by have := j.isLt; omega
      have hg' : i.val+n ≤ j.val+h := by omega
      have ht := arcBag_touches_linear f hf hh hij' hg'
      rw [arcBag_period f hf hh hperiod i.val] at ht
      exact hswap ht
  · by_cases hg : i.val ≤ j.val+h
    · exact hswap (arcBag_touches_linear f hf hh (by omega) hg)
    · have hij' : i.val ≤ j.val+n := by have := i.isLt; omega
      have hg' : j.val+n ≤ i.val+h := by omega
      have ht := arcBag_touches_linear f hf hh hij' hg'
      rw [arcBag_period f hf hh hperiod j.val] at ht
      exact ht

end FPTMetricIneq

namespace FPTMetricIneq

/-- A set hitting every half-circle interval contains, relative to any chosen
member at offset zero, two more points with all three cyclic gaps at most half
the circumference. The two additional points may coincide in the even case. -/
theorem halfArc_hit_three {n : ℕ} (hn : 3 ≤ n) (S : Finset ℕ)
    (hHit : ∀ a, a+n/2 ≤ n → ∃ i ∈ S, a ≤ i ∧ i < a+n/2) :
    ∃ j ∈ S, ∃ k ∈ S, j ≤ k ∧ j ≤ n/2 ∧ k-j ≤ n/2 ∧ n-k ≤ n/2 ∧ k<n := by
  let h := n/2
  have hh : 0<h := by dsimp [h]; omega
  have hn0 : n ≤ 2*h+1 := by dsimp [h]; omega
  have hn1 : 2*h ≤ n := by dsimp [h]; omega
  let L := S.filter (fun j => 1 ≤ j ∧ j ≤ h)
  let R := S.filter (fun j => n-h ≤ j ∧ j<n)
  obtain ⟨jl,hjl,hl₁,hl₂⟩ := hHit 1 (by omega)
  obtain ⟨kr,hkr,hr₁,hr₂⟩ := hHit (n-h) (by omega)
  have hL : L.Nonempty := ⟨jl,Finset.mem_filter.mpr ⟨hjl,by change _ ≤ _ ∧ _ ≤ h; omega⟩⟩
  have hR : R.Nonempty := ⟨kr,Finset.mem_filter.mpr ⟨hkr,by change n-h ≤ _ ∧ _ < n; omega⟩⟩
  obtain ⟨j,hj,hjmax⟩ := L.exists_max_image id hL
  obtain ⟨k,hk,hkmin⟩ := R.exists_min_image id hR
  obtain ⟨hjS,hj₁,hj₂⟩ := Finset.mem_filter.mp hj
  obtain ⟨hkS,hk₁,hk₂⟩ := Finset.mem_filter.mp hk
  refine ⟨j,hjS,k,hkS,by omega,hj₂,?_,by omega,hk₂⟩
  by_contra! hgap
  obtain ⟨i,hiS,hi₁,hi₂⟩ := hHit (j+1) (by omega)
  by_cases hil : i ≤ h
  · have hiL : i ∈ L := Finset.mem_filter.mpr ⟨hiS,by omega⟩
    have hle : i ≤ j := hjmax i hiL
    omega
  · have hiR : i ∈ R := Finset.mem_filter.mpr ⟨hiS,by omega⟩
    have hle : k ≤ i := hkmin i hiR
    omega

/-- Three ordered points with gaps at most half circumference carry the full
circular perimeter. -/
theorem circleDist_perimeter_zero {n j k : ℕ} (hk : k<n) (hjk : j≤k)
    (hj : j≤n/2) (hgap : k-j≤n/2) (hback : n-k≤n/2) :
    n = CircleDist n 0 j + CircleDist n j k + CircleDist n k 0 := by
  unfold CircleDist
  omega

theorem circleDist_rotate {n a i j : ℕ} (ha : a<n) (hi : i<n) (hj : j<n) :
    CircleDist n ((a+i)%n) ((a+j)%n) = CircleDist n i j := by
  have mod1 {x : ℕ} (hx : n ≤ x) (ht : x < 2*n) : x%n=x-n := by
    rw [Nat.mod_eq_sub_mod hx, Nat.mod_eq_of_lt (by omega : x-n<n)]
  by_cases h₁ : a+i<n <;> by_cases h₂ : a+j<n
  · rw [Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂]; unfold CircleDist; omega
  · rw [Nat.mod_eq_of_lt h₁,mod1 (by omega : n≤a+j) (by omega)]; unfold CircleDist; omega
  · rw [mod1 (by omega : n≤a+i) (by omega),Nat.mod_eq_of_lt h₂]; unfold CircleDist; omega
  · rw [mod1 (by omega : n≤a+i) (by omega),mod1 (by omega : n≤a+j) (by omega)]
    unfold CircleDist
    omega

end FPTMetricIneq

namespace FPTMetricIneq

open SimpleGraph RobertsonSeymour1986.GM5

theorem geodesic_cycle_le_double_width {V T : Type} [DecidableEq V] [Fintype T]
    (G : SimpleGraph V) (t : SimpleGraph T) (X : T → Finset V)
    (hD : IsTreeDecomposition G t X) (k : ℕ)
    (hwidth : ∀ s, (X s).card ≤ k+1)
    (hconn : ∀ s, (X s).Nonempty → (G.induce (X s : Set V)).Connected)
    (C : Finset V) (hC : MetricMSO.IsGeodesicCycleSet G C) :
    C.card ≤ 2*k := by
  classical
  obtain ⟨v,c,hc,hr,hchord⟩ := hC.1
  subst C
  have hchord' (u : V) (hu : u ∈ c.support) (w : V) (hw : w ∈ c.support)
      (ha : G.Adj u w) : s(u,w) ∈ c.edges :=
    hchord u (List.mem_toFinset.mpr hu) w (List.mem_toFinset.mpr hw) ha
  let n := c.length
  have hn : 3 ≤ n := hc.three_le_length
  have hn₀ : 0 < n := by omega
  let f : ℕ → V := fun i => c.getVert (i % n)
  have hmod (a b : ℕ) : (a % n + b) % n = (a+b) % n := by
    calc
      (a%n+b)%n = ((a%n)%n+b%n)%n := Nat.add_mod ..
      _ = (a+b)%n := by rw [Nat.mod_mod, Nat.add_mod a b]
  have hstep (i : ℕ) : G.Adj (f i) (f (i+1)) := by
    dsimp [f]
    rw [← hmod, getVert_mod_succ c (Nat.mod_lt i hn₀)]
    exact c.adj_getVert_succ (Nat.mod_lt i hn₀)
  have hperiod (i : ℕ) : f (i+n) = f i := by simp [f]
  let h := n/2
  have hh : 0 < h := by dsimp [h]; omega
  have hn₂ : n ≤ 2*h+1 := by dsimp [h]; omega
  let A (i : Fin n) := arcBag f hstep h i.val
  letI : Nonempty (Fin n) := ⟨⟨0,hn₀⟩⟩
  obtain ⟨b,hb⟩ := bag_hits_bramble G t X hD A
    (fun i => arcBag_nonempty f hstep h i.val)
    (fun i => arcBag_connected f hstep h i.val)
    (arcBag_touches f hstep hh hn₂ hperiod)
  let B := X b
  have hhit (a : ℕ) : ∃ i<h, f (a+i) ∈ B := by
    obtain ⟨u,hu,huB⟩ := hb ⟨a%n,Nat.mod_lt a hn₀⟩
    obtain ⟨i,hi,hei⟩ := (mem_arcBag f hstep hh (a%n) u).mp hu
    refine ⟨i,hi,?_⟩
    rw [hei] at huB
    simpa only [f,hmod] using huB
  obtain ⟨a, ha, haB⟩ := hhit 0
  simp only [Nat.zero_add] at haB
  have hant : a<n := by dsimp [h] at ha; omega
  let S := (Finset.range n).filter (fun i => f (a+i) ∈ B)
  have hSHit (i : ℕ) (hi : i + n/2 ≤ n) : ∃ j ∈ S, i ≤ j ∧ j < i + n/2 := by
    obtain ⟨l,hl,hlB⟩ := hhit (a+i)
    refine ⟨i+l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [h] at hl; omega), ?_⟩,
      by omega, by dsimp [h] at hl; omega⟩
    simpa only [Nat.add_assoc] using hlB
  obtain ⟨j,hj,k',hk,hjk,hjhalf,hgap,hback,hkn⟩ := halfArc_hit_three hn S hSHit
  have hjn : j<n := by omega
  have hjB : f (a+j) ∈ B := (Finset.mem_filter.mp hj).2
  have hkB : f (a+k') ∈ B := (Finset.mem_filter.mp hk).2
  have hcoord {i j : ℕ} (hi : i<n) (hj' : j<n) :
      CircleDist n i j ≤ G.dist (f (a+i)) (f (a+j)) := by
    have hu (i : ℕ) : f i ∈ c.support.toFinset :=
      List.mem_toFinset.mpr (c.getVert_mem_support _)
    have hl := circleDist_le_induced_cycle_dist hc hchord'
      ⟨(a+i)%n, Nat.mod_lt _ hn₀⟩ ⟨(a+j)%n, Nat.mod_lt _ hn₀⟩
    have he := hC.2 (f (a+i)) (hu _) (f (a+j)) (hu _)
    have hl' : CircleDist n ((a+i)%n) ((a+j)%n) ≤ G.dist (f (a+i)) (f (a+j)) :=
      hl.trans (Nat.le_of_eq he)
    rw [circleDist_rotate hant hi hj'] at hl'
    exact hl'
  have hper := circleDist_perimeter_zero hkn hjk hjhalf hgap hback
  have h₁ := hcoord hn₀ hjn
  have h₂ := hcoord hjn hkn
  have h₃ := hcoord hkn hn₀
  simp only [Nat.add_zero] at h₁ h₃
  have hl : n ≤ G.dist (f a) (f (a+j)) + G.dist (f (a+j)) (f (a+k')) +
      G.dist (f (a+k')) (f a) := by omega
  have hbnd := doubleWidth_of_bag_perimeter G B (hconn b ⟨f a,haB⟩)
    ⟨f a,haB⟩ ⟨f (a+j),hjB⟩ ⟨f (a+k'),hkB⟩ hl (hwidth b)
  rw [card_cycle_support c hc]
  exact hbnd

theorem gcl_le_double_ctw {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    MetricMSO.gcl G ≤ 2 * MetricMSO.ctw G := by
  classical
  have hex := connectedWidthWitness G
  have hct := Nat.sInf_mem hex
  obtain ⟨T, fT, t, X, hD, hw, hc⟩ := hct
  unfold MetricMSO.gcl
  by_cases hem : ({k | ∃ C : Finset V, MetricMSO.IsGeodesicCycleSet G C ∧ C.card = k} : Set ℕ).Nonempty
  · apply csSup_le hem
    rintro k ⟨C,hC,rfl⟩
    exact geodesic_cycle_le_double_width G t X hD _ hw hc C hC
  · have he : ({k | ∃ C : Finset V, MetricMSO.IsGeodesicCycleSet G C ∧ C.card = k} : Set ℕ) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hem
    simp [he]

end FPTMetricIneq

open OPG500Counterexample in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    MetricMSO.cbl G ≤ MetricMSO.gcl G ∧
      MetricMSO.gcl G ≤ 2 * MetricMSO.ctw G ∧ PlantedSubgraphLD.tw G ≤ MetricMSO.ctw G := by
  refine ⟨FPTMetricIneq.cbl_le_gcl_of_unit_generator G ?_, FPTMetricIneq.gcl_le_double_ctw G,
    FPTMetricIneq.tw_le_ctw G⟩
  intro C
  have hpos : IsPositive (fun _ : Edge G => (1 : ℝ)) := fun _ => zero_lt_one
  obtain ⟨cs, hcs, he⟩ := finite_geodesic_cycles_generate G _ hpos C
  exact ⟨cs, fun D hD => (hcs D hD).1, he⟩

#print axioms solution
