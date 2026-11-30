-- Prove2me | solution 1 for Lax689794.Bodlaender.bounded_output_word_ram
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:28:05.723762+00:00
-- url     : https://prove2.me/submissions/9a3e1580-3b5b-4df8-8311-651768cd3c44

import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_cb.hex_e4.Def_BodlaenderKloks_FunctionalMachine
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Theorems.hex_0d.hex_1d.Thm_Lax689794Proofs_Chars_improveC_correct
import Theorems.hex_e0.hex_af.Thm_Lax689794Proofs_Fun_A1_decompose_run
import Theorems.hex_78.hex_f4.Thm_Lax808846Proofs_Simulation_compileProgram_runsTo

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

-- Lax689794Proofs.Trees.Basic
section SourceModule0

/-!
# Decompositions as inductive rooted trees, nice trees (definitions; the two bridges live in `Trees/Bridge1`, `Trees/Bridge2`)

**Representation decision (PLAN §a).**  All the algorithmic mathematics lives on *inductive rooted trees with
`Finset ℕ` bags* (`RT`), and on *nice trees* (`NT`).  Validity is a recursive predicate (no `SimpleGraph` tree
structure, no node types).  There are exactly two bridges, both proved once and used only at the two ends:

* `RT ↔ Lax228581.Treewidth.TreeDecomposition`   (`hasTreewidthAtMost_iff_rt`)  — the *statement* of the
  concept (`¬ HasTreewidthAtMost` for the negative answer);
* `NT ↔ GraphWords.NiceDecomposition`            (`niceDecomposition_encode`, `niceDecomposition_parse`) — the
  *word format* of input and output.

Every vertex is a natural number; a graph on `Fin n` is lifted along `Fin.val`.
-/

namespace Lax689794Proofs.Trees

open Lax228581.Treewidth

/-! ## rooted decomposition trees -/

/-- The graph on `Fin n` seen as a graph on `ℕ` (with vertex set `range n`). -/
def liftGraph {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph ℕ :=
  G.map Fin.valEmbedding

/-! ## nice trees -/

/-! ### The word format (`GraphWords`) -/

end Lax689794Proofs.Trees

end SourceModule0

-- Lax689794Proofs.Trees.Bridge1Rt
section SourceModule1

/-!
# Basic facts about `RT`

Induction principle, membership characterisations of `verts`/`bags`, and unfolding of `Conn`.
-/

namespace Lax689794Proofs.Trees

namespace RT

mutual
theorem ind_rec {P : RT → Prop} (h : ∀ b ks, (∀ k ∈ ks, P k) → P (.node b ks)) : ∀ t, P t
  | .node b ks => h b ks (indL_rec h ks)
theorem indL_rec {P : RT → Prop} (h : ∀ b ks, (∀ k ∈ ks, P k) → P (.node b ks)) :
    ∀ ks : List RT, ∀ k ∈ ks, P k
  | [] => by simp
  | k' :: ks => by
    intro k hk
    rcases List.mem_cons.1 hk with e | hk
    · exact e ▸ ind_rec h k'
    · exact indL_rec h ks k hk
end

theorem ind_pair : (type_of% @ind_rec) ∧ (type_of% @indL_rec) :=
  ⟨@ind_rec, @indL_rec⟩

/-- Induction principle for `RT` (nested through `List`). -/
theorem ind : type_of% @ind_rec := ind_pair.1

mutual
theorem mem_verts_iff : ∀ (t : RT) (x : ℕ), x ∈ t.verts ↔ ∃ X ∈ t.bags, x ∈ X
  | .node b ks, x => by
    simp only [verts, bags, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [mem_vertsL_iff ks x]
    simp only [mem_bagsL_iff ks]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact Or.inl h
      · obtain ⟨X, hX, hx⟩ := (mem_verts_iff k x).1 h
        exact Or.inr ⟨X, ⟨k, hk, hX⟩, hx⟩
    · rintro (h | ⟨X, ⟨k, hk, hX⟩, hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, (mem_verts_iff k x).2 ⟨X, hX, hx⟩⟩
theorem mem_vertsL_iff : ∀ (ks : List RT) (x : ℕ), x ∈ vertsL ks ↔ ∃ k ∈ ks, x ∈ k.verts
  | [], x => by simp [vertsL]
  | k :: ks, x => by
    simp only [vertsL, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    rw [mem_vertsL_iff ks x]
theorem mem_bagsL_iff : ∀ (ks : List RT) (X : Finset ℕ), X ∈ bagsL ks ↔ ∃ k ∈ ks, X ∈ k.bags
  | [], X => by simp [bagsL]
  | k :: ks, X => by
    simp only [bagsL, List.mem_append, List.mem_cons, exists_eq_or_imp]
    rw [mem_bagsL_iff ks X]
end

mutual
theorem connL_iff : ∀ ks : List RT, ConnL ks ↔ ∀ k ∈ ks, Conn k
  | [] => by simp [ConnL]
  | k :: ks => by
    simp only [ConnL, List.mem_cons, forall_eq_or_imp]
    rw [connL_iff ks]
end

theorem conn_node_iff (b : Finset ℕ) (ks : List RT) :
    Conn (.node b ks) ↔ (∀ k ∈ ks, Conn k) ∧ (∀ k ∈ ks, ∀ v ∈ b, v ∈ verts k → v ∈ rootBag k) ∧
      ks.Pairwise (fun k₁ k₂ => ∀ v, v ∈ verts k₁ → v ∈ verts k₂ → v ∈ b) := by
  rw [Conn, connL_iff]

theorem verts_node {x : ℕ} (b : Finset ℕ) (ks : List RT) :
    x ∈ verts (.node b ks) ↔ x ∈ b ∨ ∃ k ∈ ks, x ∈ verts k := by
  simp only [verts, Finset.mem_union, mem_vertsL_iff]

theorem bags_node {X : Finset ℕ} (b : Finset ℕ) (ks : List RT) :
    X ∈ bags (.node b ks) ↔ X = b ∨ ∃ k ∈ ks, X ∈ bags k := by
  simp only [bags, List.mem_cons, mem_bagsL_iff]

theorem root_mem_bags (t : RT) : t.rootBag ∈ t.bags := by
  cases t; simp [rootBag, bags]

end RT

end Lax689794Proofs.Trees

end SourceModule1

-- Lax689794Proofs.Trees.Bridge1Restrict
section SourceModule2

/-!
# Restricting an `RT` to a vertex set

`RT.restrict U t` intersects every bag with `U`; this keeps `Conn`, edges among `U`, and does not increase width.
-/

namespace Lax689794Proofs.Trees

namespace RT

mutual
/-- Intersect every bag with `U`. -/
def restrict (U : Finset ℕ) : RT → RT
  | .node b ks => .node (b ∩ U) (restrictL U ks)
def restrictL (U : Finset ℕ) : List RT → List RT
  | [] => []
  | k :: ks => restrict U k :: restrictL U ks
end

theorem restrictL_eq (U : Finset ℕ) : ∀ ks : List RT, restrictL U ks = ks.map (restrict U)
  | [] => rfl
  | k :: ks => by simp [restrictL, restrictL_eq U ks]

theorem restrict_node (U : Finset ℕ) (b : Finset ℕ) (ks : List RT) :
    restrict U (.node b ks) = .node (b ∩ U) (ks.map (restrict U)) := by
  simp [restrict, restrictL_eq]

theorem rootBag_restrict (U : Finset ℕ) (t : RT) : (restrict U t).rootBag = t.rootBag ∩ U := by
  cases t; simp [restrict, rootBag]

theorem mem_bags_restrict (U : Finset ℕ) : ∀ (t : RT) (X : Finset ℕ),
    X ∈ (restrict U t).bags ↔ ∃ Y ∈ t.bags, X = Y ∩ U := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    intro X
    rw [restrict_node, bags_node]
    constructor
    · rintro (rfl | ⟨k, hk, hX⟩)
      · exact ⟨b, (bags_node b ks).2 (Or.inl rfl), rfl⟩
      · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
        obtain ⟨Y, hY, e⟩ := (ih k' hk' X).1 hX
        exact ⟨Y, (bags_node b ks).2 (Or.inr ⟨k', hk', hY⟩), e⟩
    · rintro ⟨Y, hY, rfl⟩
      rcases (bags_node b ks).1 hY with rfl | ⟨k, hk, hY⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨restrict U k, List.mem_map.2 ⟨k, hk, rfl⟩, (ih k hk _).2 ⟨Y, hY, rfl⟩⟩

theorem mem_verts_restrict (U : Finset ℕ) (t : RT) (x : ℕ) :
    x ∈ (restrict U t).verts ↔ x ∈ t.verts ∧ x ∈ U := by
  rw [mem_verts_iff, mem_verts_iff]
  constructor
  · rintro ⟨X, hX, hx⟩
    obtain ⟨Y, hY, rfl⟩ := (mem_bags_restrict U t X).1 hX
    exact ⟨⟨Y, hY, (Finset.mem_inter.1 hx).1⟩, (Finset.mem_inter.1 hx).2⟩
  · rintro ⟨⟨Y, hY, hx⟩, hxU⟩
    exact ⟨Y ∩ U, (mem_bags_restrict U t _).2 ⟨Y, hY, rfl⟩, Finset.mem_inter.2 ⟨hx, hxU⟩⟩

theorem Conn.restrict (U : Finset ℕ) : ∀ t : RT, t.Conn → (restrict U t).Conn := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    intro hc
    obtain ⟨hks, h2, h3⟩ := (conn_node_iff b ks).1 hc
    rw [restrict_node, conn_node_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro k' hk'
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      exact ih k hk (hks k hk)
    · intro k' hk' x hx hxv
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hk'
      rw [mem_verts_restrict] at hxv
      rw [rootBag_restrict]
      exact Finset.mem_inter.2 ⟨h2 k hk x (Finset.mem_inter.1 hx).1 hxv.1, hxv.2⟩
    · rw [List.pairwise_map]
      refine h3.imp ?_
      intro k1 k2 h x hx1 hx2
      rw [mem_verts_restrict] at hx1 hx2
      exact Finset.mem_inter.2 ⟨h x hx1.1 hx2.1, hx1.2⟩

theorem Width.restrict {t : RT} {w : ℕ} (U : Finset ℕ) (h : t.Width w) : (restrict U t).Width w := by
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := (mem_bags_restrict U t X).1 hX
  exact le_trans (Finset.card_le_card Finset.inter_subset_left) (h Y hY)

theorem IsTD.restrict {G : SimpleGraph ℕ} {U₀ : Finset ℕ} {t : RT} (h : t.IsTD G U₀) (U : Finset ℕ) :
    (restrict U t).IsTD G (U₀ ∩ U) := by
  refine ⟨?_, ?_, Conn.restrict U t h.conn⟩
  · ext x
    rw [mem_verts_restrict, h.verts_eq, Finset.mem_inter]
  · intro u v huv hu hv
    obtain ⟨X, hX, hu', hv'⟩ := h.edges u v huv (Finset.mem_inter.1 hu).1 (Finset.mem_inter.1 hv).1
    exact ⟨X ∩ U, (mem_bags_restrict U t _).2 ⟨X, hX, rfl⟩,
      Finset.mem_inter.2 ⟨hu', (Finset.mem_inter.1 hu).2⟩,
      Finset.mem_inter.2 ⟨hv', (Finset.mem_inter.1 hv).2⟩⟩

end RT

end Lax689794Proofs.Trees

end SourceModule2

-- Lax689794Proofs.Trees.NiceLemmas
section SourceModule18

/-!
# Basic facts about nice trees (T2)

The recursive predicates `RT.Conn`, `RT.Width`, `RT.IsTD` unfolded on `NT.toRT`, so that everything can be proved by
induction on `NT` (a plain inductive type).
-/

namespace Lax689794Proofs.Trees

namespace NT

@[simp] lemma bag_leaf : bag leaf = ∅ := rfl

@[simp] lemma bag_intro (v : ℕ) (c : NT) : bag (intro v c) = insert v (bag c) := rfl

@[simp] lemma bag_forget (v : ℕ) (c : NT) : bag (forget v c) = (bag c).erase v := rfl

@[simp] lemma bag_join (a b : NT) : bag (join a b) = bag a := rfl

/-- All vertices occurring in the tree. -/
abbrev vs (t : NT) : Finset ℕ := t.toRT.verts

/-- The bags of all nodes (root first). -/
abbrev bs (t : NT) : List (Finset ℕ) := t.toRT.bags

@[simp] lemma vs_leaf : vs leaf = ∅ := by simp [vs, toRT, RT.verts, RT.vertsL]

@[simp] lemma vs_intro (v : ℕ) (c : NT) : vs (intro v c) = bag (intro v c) ∪ vs c := by
  simp [vs, toRT, RT.verts, RT.vertsL]

@[simp] lemma vs_forget (v : ℕ) (c : NT) : vs (forget v c) = bag (forget v c) ∪ vs c := by
  simp [vs, toRT, RT.verts, RT.vertsL]

@[simp] lemma vs_join (a b : NT) : vs (join a b) = bag a ∪ (vs a ∪ vs b) := by
  simp [vs, toRT, RT.verts, RT.vertsL]

@[simp] lemma bs_leaf : bs leaf = [∅] := by simp [bs, toRT, RT.bags, RT.bagsL]

@[simp] lemma bs_intro (v : ℕ) (c : NT) : bs (intro v c) = bag (intro v c) :: bs c := by
  simp [bs, toRT, RT.bags, RT.bagsL]

@[simp] lemma bs_forget (v : ℕ) (c : NT) : bs (forget v c) = bag (forget v c) :: bs c := by
  simp [bs, toRT, RT.bags, RT.bagsL]

@[simp] lemma bs_join (a b : NT) : bs (join a b) = bag a :: (bs a ++ bs b) := by
  simp [bs, toRT, RT.bags, RT.bagsL]

/-- The root bag is the first bag. -/
lemma bag_mem_bs (t : NT) : t.bag ∈ bs t := by
  cases t <;> simp

/-- The root bag is among the vertices. -/
lemma bag_subset_vs (t : NT) : t.bag ⊆ vs t := by
  cases t <;> simp

/-- Membership in `vs` as membership in some bag. -/
lemma mem_vs_iff (t : NT) (u : ℕ) : u ∈ vs t ↔ ∃ X ∈ bs t, u ∈ X := by
  induction t with
  | leaf => simp
  | intro v c ih => simp [ih, or_assoc]
  | forget v c ih => simp [ih]
  | join a b ih₁ ih₂ =>
    simp only [vs_join, bs_join, Finset.mem_union, List.mem_cons, List.mem_append, ih₁, ih₂]
    constructor
    · rintro (h | ⟨X, hX, hu⟩ | ⟨X, hX, hu⟩)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨X, Or.inr (Or.inl hX), hu⟩
      · exact ⟨X, Or.inr (Or.inr hX), hu⟩
    · rintro ⟨X, (rfl | hX | hX), hu⟩
      · exact Or.inl hu
      · exact Or.inr (Or.inl ⟨X, hX, hu⟩)
      · exact Or.inr (Or.inr ⟨X, hX, hu⟩)

lemma vs_subset_of_mem_bs {t : NT} {X : Finset ℕ} (h : X ∈ bs t) : X ⊆ vs t := by
  intro u hu; exact (mem_vs_iff t u).2 ⟨X, h, hu⟩

/-- `RT.Conn` of a nice tree, unfolded. -/
def NConn : NT → Prop
  | leaf => True
  | intro v c => v ∉ vs c ∧ NConn c
  | forget _ c => NConn c
  | join a b => (∀ u, u ∈ vs a → u ∈ vs b → u ∈ bag a) ∧ NConn a ∧ NConn b

@[simp] lemma rootBag_toRT (t : NT) : t.toRT.rootBag = t.bag := by
  cases t <;> rfl

lemma conn_toRT_iff {t : NT} (h : t.Wf) : t.toRT.Conn ↔ NConn t := by
  induction t with
  | leaf => simp [toRT, RT.Conn, RT.ConnL, NConn]
  | intro v c ih =>
    obtain ⟨hv, hc⟩ := h
    have := ih hc
    simp only [toRT, RT.Conn, RT.ConnL, NConn, this, List.mem_singleton, forall_eq, rootBag_toRT,
      List.pairwise_singleton, and_true]
    constructor
    · rintro ⟨hn, hall⟩
      refine ⟨fun hvc => hv (hall v (by simp) hvc), hn⟩
    · rintro ⟨hvc, hn⟩
      refine ⟨hn, fun u hu hu' => ?_⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact absurd hu' hvc
      · exact hu
  | forget v c ih =>
    have := ih h.2
    simp only [toRT, RT.Conn, RT.ConnL, NConn, this, List.mem_singleton, forall_eq, rootBag_toRT,
      List.pairwise_singleton, and_true]
    constructor
    · exact fun h => h.1
    · exact fun hn => ⟨hn, fun u hu _ => Finset.mem_of_mem_erase hu⟩
  | join a b ih₁ ih₂ =>
    obtain ⟨hab, ha, hb⟩ := h
    have h1 := ih₁ ha
    have h2 := ih₂ hb
    simp [toRT, RT.Conn, RT.ConnL, NConn, h1, h2, hab]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, hj⟩
      exact ⟨hj, h1, h2⟩
    · rintro ⟨hj, h1, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨fun _ hv _ => hv, fun _ hv _ => hv⟩, hj⟩

end NT

end Lax689794Proofs.Trees

end SourceModule18

-- Lax689794Proofs.Chars.Restrict
section SourceModule19

/-!
# Graph-level basics of the exact layer (C2/C3 part 1)

* `good_of_isNiceTD`: a nice tree decomposition of `G[U]` satisfies the side conditions `NT.Good`;
* `PTD.restrict_intro`, `PTD.restrict_join_left`, `PTD.restrict_join_right`: restricting a partial decomposition
  of a node to the vertices below a child gives a partial decomposition of the child.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees

/-! ## `NT.under` versus the vertices of the tree -/

theorem NT.under_subset_vs : ∀ t : NT, t.under ⊆ t.vs := by
  intro t
  induction t with
  | leaf => simp [NT.under]
  | intro v c ih =>
    intro x hx
    simp only [NT.under, Finset.mem_insert] at hx
    rw [NT.vs_intro]
    rcases hx with rfl | hx
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (ih hx)
  | forget v c ih =>
    intro x hx
    rw [NT.vs_forget]
    exact Finset.mem_union_right _ (ih hx)
  | join a b iha ihb =>
    intro x hx
    simp only [NT.under, Finset.mem_union] at hx
    rw [NT.vs_join]
    rcases hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (iha hx))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (ihb hx))

/-! ## a child of a tree decomposition is a tree decomposition -/

theorem RT.IsTD.kid {G : SimpleGraph ℕ} {U : Finset ℕ} {b : Finset ℕ} {ks : List RT}
    (h : (RT.node b ks).IsTD G U) {k : RT} (hk : k ∈ ks) : k.IsTD G k.verts := by
  obtain ⟨hks, h2, h3⟩ := (RT.conn_node_iff b ks).1 h.conn
  refine ⟨rfl, ?_, hks k hk⟩
  intro u v huv hu hv
  have hUu : u ∈ U := by
    rw [← h.verts_eq, RT.verts_node]; exact Or.inr ⟨k, hk, hu⟩
  have hUv : v ∈ U := by
    rw [← h.verts_eq, RT.verts_node]; exact Or.inr ⟨k, hk, hv⟩
  obtain ⟨X, hX, hxu, hxv⟩ := h.edges u v huv hUu hUv
  rcases (RT.bags_node b ks).1 hX with rfl | ⟨k', hk', hX'⟩
  · exact ⟨k.rootBag, RT.root_mem_bags k, h2 k hk u hxu hu, h2 k hk v hxv hv⟩
  · by_cases hkk : k' = k
    · subst hkk; exact ⟨X, hX', hxu, hxv⟩
    · have hu' : u ∈ k'.verts := (RT.mem_verts_iff k' u).2 ⟨X, hX', hxu⟩
      have hv' : v ∈ k'.verts := (RT.mem_verts_iff k' v).2 ⟨X, hX', hxv⟩
      have hpw := List.pairwise_iff_get.1 h3
      obtain ⟨i, rfl⟩ := List.get_of_mem hk
      obtain ⟨j, rfl⟩ := List.get_of_mem hk'
      have hne : i ≠ j := fun e => hkk (by rw [e])
      have key : ∀ x, x ∈ (ks.get j).verts → x ∈ (ks.get i).verts → x ∈ b := by
        intro x hxj hxi
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hpw i j hlt x hxi hxj
        · exact hpw j i hlt x hxj hxi
      exact ⟨(ks.get i).rootBag, RT.root_mem_bags _, h2 _ (List.get_mem _ _) u (key u hu' hu) hu,
        h2 _ (List.get_mem _ _) v (key v hv' hv) hv⟩

/-! ## `good_of_isNiceTD` -/

theorem good_of_isTD {adj : Adj} : ∀ {t : NT} {U : Finset ℕ}, t.Wf → t.toRT.IsTD adj.graph U → t.Good adj := by
  intro t
  induction t with
  | leaf => intro U _ _; trivial
  | intro v c ih =>
    intro U hw h
    obtain ⟨hv, hwc⟩ := hw
    have hkid : c.toRT.IsTD adj.graph c.toRT.verts := by
      have h' : (RT.node (NT.bag (NT.intro v c)) [c.toRT]).IsTD adj.graph U := h
      exact RT.IsTD.kid h' (List.mem_singleton_self _)
    have hgood := ih hwc hkid
    have hconn := (NT.conn_toRT_iff (t := NT.intro v c) ⟨hv, hwc⟩).1 h.conn
    have hvs : v ∉ c.vs := hconn.1
    refine ⟨hv, ?_, fun hu => hvs (NT.under_subset_vs c hu), hgood⟩
    intro u hu hadj
    have huvs : u ∈ c.vs := NT.under_subset_vs c hu
    have hne : v ≠ u := fun e => hvs (e ▸ huvs)
    have hadjG : adj.graph.Adj v u := by
      simp only [Adj.graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl hadj⟩
    have hvU : v ∈ U := by
      rw [← h.verts_eq]; simp [NT.toRT, RT.verts_node]
    have huU : u ∈ U := by
      rw [← h.verts_eq]
      simp only [NT.toRT, RT.verts_node]; exact Or.inr ⟨c.toRT, List.mem_singleton_self _, huvs⟩
    obtain ⟨X, hX, hxv, hxu⟩ := h.edges v u hadjG hvU huU
    have hX' : X ∈ (RT.node (NT.bag (NT.intro v c)) [c.toRT]).bags := hX
    rcases (RT.bags_node _ _).1 hX' with rfl | ⟨k, hk, hXk⟩
    · rcases Finset.mem_insert.1 hxu with rfl | hu'
      · exact absurd rfl hne
      · exact hu'
    · rw [List.mem_singleton] at hk; subst hk
      exact absurd ((NT.mem_vs_iff c v).2 ⟨X, hXk, hxv⟩) hvs
  | forget v c ih =>
    intro U hw h
    obtain ⟨hv, hwc⟩ := hw
    have hkid : c.toRT.IsTD adj.graph c.toRT.verts := by
      have h' : (RT.node (NT.bag (NT.forget v c)) [c.toRT]).IsTD adj.graph U := h
      exact RT.IsTD.kid h' (List.mem_singleton_self _)
    exact ⟨hv, ih hwc hkid⟩
  | join a b iha ihb =>
    intro U hw h
    obtain ⟨hab, hwa, hwb⟩ := hw
    have h' : (RT.node (NT.bag a) [a.toRT, b.toRT]).IsTD adj.graph U := h
    have hka : a.toRT.IsTD adj.graph a.toRT.verts := RT.IsTD.kid h' (by simp)
    have hkb : b.toRT.IsTD adj.graph b.toRT.verts := RT.IsTD.kid h' (by simp)
    have hconn := (NT.conn_toRT_iff (t := NT.join a b) ⟨hab, hwa, hwb⟩).1 h.conn
    refine ⟨hab, ?_, iha hwa hka, ihb hwb hkb, ?_⟩
    · intro u hu
      exact hconn.1 u (NT.under_subset_vs a (Finset.mem_inter.1 hu).1) (NT.under_subset_vs b (Finset.mem_inter.1 hu).2)
    · -- no edge between the two sides outside the bag
      intro u hu v hv hadj
      by_cases huv : u = v
      · subst huv
        exact Or.inl (hconn.1 u (NT.under_subset_vs a hu) (NT.under_subset_vs b hv))
      · have hadjG : adj.graph.Adj u v := by
          simp only [Adj.graph, SimpleGraph.fromRel_adj]; exact ⟨huv, hadj⟩
        have hua : u ∈ a.vs := NT.under_subset_vs a hu
        have hvb : v ∈ b.vs := NT.under_subset_vs b hv
        have huU : u ∈ U := by
          rw [← h.verts_eq]
          simp only [NT.toRT, RT.verts_node]; exact Or.inr ⟨a.toRT, by simp, hua⟩
        have hvU : v ∈ U := by
          rw [← h.verts_eq]
          simp only [NT.toRT, RT.verts_node]; exact Or.inr ⟨b.toRT, by simp, hvb⟩
        obtain ⟨X, hX, hxu, hxv⟩ := h.edges u v hadjG huU hvU
        have hX' : X ∈ (RT.node (NT.bag a) [a.toRT, b.toRT]).bags := hX
        rcases (RT.bags_node _ _).1 hX' with rfl | ⟨k, hk, hXk⟩
        · exact Or.inl hxu
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact Or.inr (hconn.1 v ((NT.mem_vs_iff _ v).2 ⟨X, hXk, hxv⟩) hvb)
          · rw [List.mem_singleton] at hk; subst hk
            exact Or.inl (hconn.1 u hua ((NT.mem_vs_iff _ u).2 ⟨X, hXk, hxu⟩))

/-! ## restrictions of partial decompositions -/

end Lax689794Proofs.Chars

end SourceModule19

-- Lax689794Proofs.Chars.Join
section SourceModule21

/-!
# The exact join layer (C3): `char_join_dom` (Lemma 3.14) and `joinC_mono` (Lemma 3.13 per run)

* `AR.All P` — a predicate on the chains of every run of an analysis (a generic invariant carrier);
* `analyze_all` — chains are non-empty, every chain node of a run with label `S` has `bag ∩ B = S` and is a bag of
  the analysed tree;
* `joinC_charF` — for one analysis `r` and three size functions with `f₃ + |S| = f₁ + f₂` on the chains, the join of
  `charF f₁` and `charF f₂` contains an element dominating `charF f₃`;
* `char_join_dom`, `joinC_mono`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-! ## invariants on analyses -/

/-! ## the join of one analysis -/

/-! ## `char_join_dom` -/

theorem NT.bag_subset_under : ∀ t : NT, t.bag ⊆ t.under := by
  intro t
  induction t with
  | leaf => simp [NT.bag, NT.under]
  | intro v c ih =>
    intro x hx
    simp only [NT.bag, Finset.mem_insert] at hx
    simp only [NT.under, Finset.mem_insert]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (ih hx)
  | forget v c ih =>
    intro x hx
    exact ih (Finset.mem_of_mem_erase hx)
  | join a b iha ihb =>
    intro x hx
    simp only [NT.bag] at hx
    simp only [NT.under, Finset.mem_union]
    exact Or.inl (iha hx)

/-! ## `joinC_mono` -/

end Lax689794Proofs.Chars

end SourceModule21

-- Lax689794Proofs.Wrap.Decompose
section SourceModule41

/-! ### `Lax689794Proofs.Trees.AddEverywhere` -/

section

/-!
# Adding a vertex to every bag of a nice tree (T2, BP2 part 1)

`NT.addEverywhere v` puts an introduce node above every leaf.  Everything is proved by induction on `NT`,
through the local characterisation of `RT.Conn` (`NT.NConn`).

Statement audit note: BP2 states `bag_addEverywhere` without hypotheses.  That is false (`t = forget v (intro v leaf)`);
the correct hypotheses are `t.Wf` and `v ∉ t.vs` (`v` occurs nowhere), which is what `addEverywhere_isNiceTD` has.
-/

namespace Lax689794Proofs.Trees

namespace NT

lemma not_mem_vs_intro {v u : ℕ} {c : NT} (h : v ∉ vs (intro u c)) : v ∉ vs c ∧ v ≠ u := by
  simp only [vs_intro, Finset.mem_union, not_or, bag_intro, Finset.mem_insert] at h
  tauto

lemma not_mem_vs_forget {v u : ℕ} {c : NT} (h : v ∉ vs (forget u c)) : v ∉ vs c := by
  simp only [vs_forget, Finset.mem_union, not_or] at h
  exact h.2

lemma not_mem_vs_join {v : ℕ} {a b : NT} (h : v ∉ vs (join a b)) : v ∉ vs a ∧ v ∉ vs b := by
  simp only [vs_join, Finset.mem_union, not_or] at h
  exact ⟨h.2.1, h.2.2⟩

/-- The bag of the root after adding `v` everywhere. -/
theorem bag_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) :
    (addEverywhere v t).bag = insert v t.bag := by
  induction t with
  | leaf => simp [addEverywhere]
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    simp [addEverywhere, ih hc hv', Finset.insert_comm u v]
  | forget u c ih =>
    obtain ⟨hu, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    have : v ≠ u := fun h => hv' (h ▸ bag_subset_vs c hu)
    simp only [addEverywhere, bag_forget, ih hc hv']
    exact Finset.erase_insert_of_ne this
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    simp [addEverywhere, ih₁ ha hva]

theorem wf_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) : (addEverywhere v t).Wf := by
  induction t with
  | leaf => simp [addEverywhere, Wf]
  | intro u c ih =>
    obtain ⟨hu, hc⟩ := hw
    obtain ⟨hv', hne⟩ := not_mem_vs_intro hv
    refine ⟨?_, ih hc hv'⟩
    rw [bag_addEverywhere v c hc hv']
    simp [Ne.symm hne, hu]
  | forget u c ih =>
    obtain ⟨hu, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    refine ⟨?_, ih hc hv'⟩
    rw [bag_addEverywhere v c hc hv']
    exact Finset.mem_insert_of_mem hu
  | join a b ih₁ ih₂ =>
    obtain ⟨hab, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    refine ⟨?_, ih₁ ha hva, ih₂ hb hvb⟩
    rw [bag_addEverywhere v a ha hva, bag_addEverywhere v b hb hvb, hab]

theorem vs_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) :
    (addEverywhere v t).vs = insert v t.vs := by
  induction t with
  | leaf => simp [addEverywhere]
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    simp only [addEverywhere, vs_intro, bag_intro]
    rw [bag_addEverywhere v c hc hv', ih hc hv']
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  | forget u c ih =>
    obtain ⟨-, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    simp only [addEverywhere, vs_forget, bag_forget]
    rw [bag_addEverywhere v c hc hv', ih hc hv']
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    simp only [addEverywhere, vs_join]
    rw [bag_addEverywhere v a ha hva, ih₁ ha hva, ih₂ hb hvb]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto

/-- Every bag of the new tree is `∅` (a new leaf) or an old bag plus `v`. -/
theorem mem_bs_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) {X : Finset ℕ}
    (hX : X ∈ bs (addEverywhere v t)) : X = ∅ ∨ ∃ Y ∈ bs t, X = insert v Y := by
  induction t with
  | leaf =>
    simp only [addEverywhere, bs_intro, bs_leaf, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl
    · right; exact ⟨∅, by simp, by simp⟩
    · left; rfl
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    simp only [addEverywhere, bs_intro, List.mem_cons] at hX
    rcases hX with hX | hX
    · right
      refine ⟨(intro u c).bag, bag_mem_bs _, ?_⟩
      rw [hX, bag_intro, bag_intro, bag_addEverywhere v c hc hv']; simp [Finset.insert_comm u v]
    · rcases ih hc hv' hX with h | ⟨Y, hY, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, by simp [hY], rfl⟩
  | forget u c ih =>
    obtain ⟨hu, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    have hne : v ≠ u := fun h => hv' (h ▸ bag_subset_vs c hu)
    simp only [addEverywhere, bs_forget, List.mem_cons] at hX
    rcases hX with hX | hX
    · right
      refine ⟨(forget u c).bag, bag_mem_bs _, ?_⟩
      rw [hX, bag_forget, bag_forget, bag_addEverywhere v c hc hv']; simp [Finset.erase_insert_of_ne hne]
    · rcases ih hc hv' hX with h | ⟨Y, hY, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, by simp [hY], rfl⟩
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    simp only [addEverywhere, bs_join, List.mem_cons, List.mem_append] at hX
    rcases hX with hX | hX | hX
    · right
      refine ⟨(join a b).bag, bag_mem_bs _, ?_⟩
      rw [hX, bag_join, bag_addEverywhere v a ha hva]
    · rcases ih₁ ha hva hX with h | ⟨Y, hY, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, by simp [hY], rfl⟩
    · rcases ih₂ hb hvb hX with h | ⟨Y, hY, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨Y, by simp [hY], rfl⟩

/-- Every old bag plus `v` is a bag of the new tree. -/
theorem insert_mem_bs_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) {Y : Finset ℕ}
    (hY : Y ∈ bs t) : insert v Y ∈ bs (addEverywhere v t) := by
  induction t with
  | leaf =>
    simp only [bs_leaf, List.mem_singleton] at hY
    subst hY
    simp [addEverywhere]
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    simp only [addEverywhere, bs_intro, List.mem_cons] at hY ⊢
    rcases hY with hY | hY
    · left; rw [hY, bag_intro, bag_intro, bag_addEverywhere v c hc hv']; simp [Finset.insert_comm u v]
    · exact Or.inr (ih hc hv' hY)
  | forget u c ih =>
    obtain ⟨hu, hc⟩ := hw
    have hv' := not_mem_vs_forget hv
    have hne : v ≠ u := fun h => hv' (h ▸ bag_subset_vs c hu)
    simp only [addEverywhere, bs_forget, List.mem_cons] at hY ⊢
    rcases hY with hY | hY
    · left; rw [hY, bag_forget, bag_forget, bag_addEverywhere v c hc hv']; simp [Finset.erase_insert_of_ne hne]
    · exact Or.inr (ih hc hv' hY)
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    simp only [addEverywhere, bs_join, List.mem_cons, List.mem_append] at hY ⊢
    rcases hY with hY | hY | hY
    · left; rw [hY, bag_addEverywhere v a ha hva]
    · exact Or.inr (Or.inl (ih₁ ha hva hY))
    · exact Or.inr (Or.inr (ih₂ hb hvb hY))

theorem nconn_addEverywhere (v : ℕ) (t : NT) (hw : t.Wf) (hv : v ∉ t.vs) (hn : NConn t) :
    NConn (addEverywhere v t) := by
  induction t with
  | leaf => simp [addEverywhere, NConn]
  | intro u c ih =>
    obtain ⟨-, hc⟩ := hw
    obtain ⟨hv', -⟩ := not_mem_vs_intro hv
    obtain ⟨hu, hnc⟩ := hn
    refine ⟨?_, ih hc hv' hnc⟩
    rw [vs_addEverywhere v c hc hv']
    have hne : u ≠ v := by
      intro h; subst h
      exact hv (by simp)
    simp [hne, hu]
  | forget u c ih =>
    obtain ⟨-, hc⟩ := hw
    exact ih hc (not_mem_vs_forget hv) hn
  | join a b ih₁ ih₂ =>
    obtain ⟨-, ha, hb⟩ := hw
    obtain ⟨hva, hvb⟩ := not_mem_vs_join hv
    obtain ⟨hj, hna, hnb⟩ := hn
    refine ⟨?_, ih₁ ha hva hna, ih₂ hb hvb hnb⟩
    intro x hxa hxb
    rw [vs_addEverywhere v a ha hva] at hxa
    rw [vs_addEverywhere v b hb hvb] at hxb
    rw [bag_addEverywhere v a ha hva]
    rcases Finset.mem_insert.1 hxa with rfl | hxa
    · simp
    · rcases Finset.mem_insert.1 hxb with rfl | hxb
      · simp
      · exact Finset.mem_insert_of_mem (hj x hxa hxb)

/-- **The wrapper's step.**  Adding `v` (with arbitrary neighbours among the existing vertices `U`) to every bag of a
nice decomposition of `G[U]` of width `≤ k` gives a nice decomposition of `G[U ∪ {v}]` of width `≤ k + 1`. -/
theorem addEverywhere_isNiceTD {G : SimpleGraph ℕ} {U : Finset ℕ} {t : NT} {k v : ℕ}
    (h : t.IsNiceTD G U k) (hv : v ∉ U) :
    (addEverywhere v t).IsNiceTD G (insert v U) (k + 1) := by
  obtain ⟨hw, hTD, hwd⟩ := h
  have hU : t.vs = U := hTD.verts_eq
  have hv' : v ∉ t.vs := hU ▸ hv
  refine ⟨wf_addEverywhere v t hw hv', ⟨?_, ?_, ?_⟩, ?_⟩
  · show (addEverywhere v t).vs = _
    rw [vs_addEverywhere v t hw hv', hU]
  · intro a b hab ha hb
    have inU : ∀ x, x ∈ U → ∃ X ∈ bs t, x ∈ X := fun x hx => (mem_vs_iff t x).1 (hU ▸ hx)
    rcases Finset.mem_insert.1 ha with h1 | ha'
    · rcases Finset.mem_insert.1 hb with h2 | hb'
      · exact absurd (h1.trans h2.symm ▸ hab) (G.loopless.irrefl _)
      · obtain ⟨X, hX, hbX⟩ := inU b hb'
        exact ⟨_, insert_mem_bs_addEverywhere v t hw hv' hX, h1 ▸ Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem hbX⟩
    · rcases Finset.mem_insert.1 hb with h2 | hb'
      · obtain ⟨X, hX, haX⟩ := inU a ha'
        exact ⟨_, insert_mem_bs_addEverywhere v t hw hv' hX, Finset.mem_insert_of_mem haX,
          h2 ▸ Finset.mem_insert_self _ _⟩
      · obtain ⟨X, hX, haX, hbX⟩ := hTD.edges a b hab ha' hb'
        exact ⟨_, insert_mem_bs_addEverywhere v t hw hv' hX, Finset.mem_insert_of_mem haX,
          Finset.mem_insert_of_mem hbX⟩
  · exact (conn_toRT_iff (wf_addEverywhere v t hw hv')).2
      (nconn_addEverywhere v t hw hv' ((conn_toRT_iff hw).1 hTD.conn))
  · intro X hX
    rcases mem_bs_addEverywhere v t hw hv' hX with rfl | ⟨Y, hY, rfl⟩
    · simp
    · have hYU : Y ⊆ U := hU ▸ vs_subset_of_mem_bs hY
      have hvY : v ∉ Y := fun h => hv (hYU h)
      rw [Finset.card_insert_of_notMem hvY]
      have := hwd Y hY
      omega

end NT

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.Bridge1Root` -/

section

/-!
# Rooted trees given by a parent function

Generic graph theory for `Trees/Bridge1`: a tree is the same thing as a finite type with a root, a parent function
`par` (with `par r = r`) and a depth `d` strictly decreasing along `par`.  This file proves

* `Rooted.isTree`     : the graph `rgraph par` of such data is a tree;
* `exists_rooting`    : every finite tree, rooted at any `r`, is of this form;
* `Desc`, `exit`      : the descendant relation and the "exit lemma" for connected vertex sets.
-/

namespace Lax689794Proofs.Trees.RootedTree

open SimpleGraph

variable {V : Type}

/-- Root, parent function, depth. -/
structure Rooted (r : V) (par : V → V) (d : V → ℕ) : Prop where
  par_root : par r = r
  d_par : ∀ x, x ≠ r → d (par x) + 1 = d x

/-- The graph of a parent function. -/
def rgraph (par : V → V) : SimpleGraph V := SimpleGraph.fromRel (fun a b => par a = b)

theorem rgraph_adj {par : V → V} {a b : V} :
    (rgraph par).Adj a b ↔ a ≠ b ∧ (par a = b ∨ par b = a) := by
  simp [rgraph]

namespace Rooted

variable {r : V} {par : V → V} {d : V → ℕ}

theorem ne_par (h : Rooted r par d) {x : V} (hx : x ≠ r) : par x ≠ x := by
  intro e
  have := h.d_par x hx
  rw [e] at this
  omega

theorem adj_par (h : Rooted r par d) {x : V} (hx : x ≠ r) : (rgraph par).Adj x (par x) :=
  rgraph_adj.2 ⟨(h.ne_par hx).symm, Or.inl rfl⟩

/-- Every vertex is connected to the root. -/
theorem reachable_root (h : Rooted r par d) (x : V) : (rgraph par).Reachable x r := by
  induction hn : d x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = r
    · subst hx; exact Reachable.refl _
    · have hlt := h.d_par x hx
      exact (h.adj_par hx).reachable.trans (ih (d (par x)) (by omega) (par x) rfl)

theorem connected (h : Rooted r par d) : (rgraph par).Connected := by
  have : Nonempty V := ⟨r⟩
  exact ⟨fun a b => (h.reachable_root a).trans (h.reachable_root b).symm⟩

theorem isTree [Finite V] (h : Rooted r par d) : (rgraph par).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨h.connected, ?_⟩
  let f : {x : V // x ≠ r} → (rgraph par).edgeSet := fun x => ⟨s(x.1, par x.1), h.adj_par x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
      have e' : s(x, par x) = s(y, par y) := congrArg Subtype.val e
      rw [Sym2.eq_iff] at e'
      rcases e' with ⟨e1, _⟩ | ⟨e1, e2⟩
      · exact Subtype.ext e1
      · exfalso
        have h1 := h.d_par x hx
        have h2 := h.d_par y hy
        rw [e2] at h1
        rw [← e1] at h2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h a b =>
        rw [mem_edgeSet, rgraph_adj] at he
        rcases he with ⟨hab, e1 | e1⟩
        · have ha : a ≠ r := by
            rintro rfl
            rw [h.par_root] at e1
            exact hab e1
          exact ⟨⟨a, ha⟩, Subtype.ext (by simp [f, e1])⟩
        · have hb : b ≠ r := by
            rintro rfl
            rw [h.par_root] at e1
            exact hab e1.symm
          exact ⟨⟨b, hb⟩, Subtype.ext (by simp [f, e1, Sym2.eq_swap])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have := Fintype.ofFinite V
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
  have h2 := Fintype.card_subtype_compl (fun x : V => x = r)
  rw [Fintype.card_subtype_eq] at h2
  have h3 : Fintype.card { x // x ≠ r } = Fintype.card { x // ¬x = r } := by
    congr
  omega

end Rooted

/-- Every finite tree can be rooted at any vertex: it is the graph of a parent function. -/
theorem exists_rooting [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ (par : V → V) (d : V → ℕ), Rooted r par d ∧ T = rgraph par := by
  classical
  let d : V → ℕ := fun x => T.dist r x
  have hex : ∀ x, x ≠ r → ∃ w, T.Adj x w ∧ d w + 1 = d x := by
    intro x hx
    obtain ⟨p, hp⟩ := (hT.connected x r).exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hx
    | @cons _ w _ hadj q =>
      refine ⟨w, hadj, ?_⟩
      have h1 : T.dist w r ≤ q.length := dist_le q
      have h2 := hT.dist_eq_dist_add_one_of_adj r hadj
      simp only [Walk.length_cons] at hp
      have h3 : T.dist r x = T.dist x r := dist_comm
      have h4 : T.dist r w = T.dist w r := dist_comm
      show T.dist r w + 1 = T.dist r x
      omega
  have huniq : ∀ x w1 w2, T.Adj x w1 → T.Adj x w2 → d w1 + 1 = d x → d w2 + 1 = d x → w1 = w2 := by
    intro x w1 w2 h1 h2 e1 e2
    obtain ⟨p, hp, hpl⟩ := hT.connected.exists_path_of_dist r x
    have key : ∀ w, T.Adj x w → d w + 1 = d x → w = p.penultimate := by
      intro w hw ew
      obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist r w
      have hxq : x ∉ q.support := by
        intro hx
        have h5 := Walk.length_takeUntil_le_length q hx
        have h6 := dist_le (q.takeUntil x hx)
        have : d x = T.dist r x := rfl
        have : d w = T.dist r w := rfl
        omega
      have hwp : w ∈ p.support :=
        hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hw hxq
      exact hT.isAcyclic.eq_penultimate_of_adj_end hp hw hwp
    rw [key w1 h1 e1, key w2 h2 e2]
  let par : V → V := fun x => if h : x = r then r else Classical.choose (hex x h)
  have hpar : ∀ x (h : x ≠ r), T.Adj x (par x) ∧ d (par x) + 1 = d x := by
    intro x h
    simp only [par, dif_neg h]
    exact Classical.choose_spec (hex x h)
  have hpr : par r = r := by simp [par]
  have hroot : Rooted r par d :=
    ⟨hpr, fun x h => (hpar x h).2⟩
  refine ⟨par, d, hroot, ?_⟩
  ext a b
  rw [rgraph_adj]
  constructor
  · intro hab
    refine ⟨hab.ne, ?_⟩
    rcases hT.dist_eq_dist_add_one_of_adj r hab with h | h
    · left
      have ha : a ≠ r := by
        rintro rfl
        simp at h
      exact huniq a _ _ (hpar a ha).1 hab (hpar a ha).2 h.symm
    · right
      have hb : b ≠ r := by
        rintro rfl
        simp at h
      exact huniq b _ _ (hpar b hb).1 hab.symm (hpar b hb).2 h.symm
  · rintro ⟨hne, h | h⟩
    · have ha : a ≠ r := by
        rintro rfl
        rw [hpr] at h
        exact hne h
      rw [← h]
      exact (hpar a ha).1
    · have hb : b ≠ r := by
        rintro rfl
        rw [hpr] at h
        exact hne h.symm
      rw [← h]
      exact (hpar b hb).1.symm

/-! ### descendants -/

/-- `b` is a child of `a`. -/
def Child (r : V) (par : V → V) (a b : V) : Prop := b ≠ r ∧ par b = a

/-- `Desc r par s u`: `u` is a descendant of `s` (possibly `s` itself). -/
def Desc (r : V) (par : V → V) (s u : V) : Prop := Relation.ReflTransGen (Child r par) s u

namespace Desc

variable {r : V} {par : V → V} {d : V → ℕ}

theorem refl (s : V) : Desc r par s s := Relation.ReflTransGen.refl

theorem trans {a b c : V} (h1 : Desc r par a b) (h2 : Desc r par b c) : Desc r par a c :=
  Relation.ReflTransGen.trans h1 h2

theorem child {a b : V} (h : b ≠ r) (e : par b = a) : Desc r par a b :=
  Relation.ReflTransGen.single ⟨h, e⟩

theorem tail {a b c : V} (h1 : Desc r par a b) (h : c ≠ r) (e : par c = b) : Desc r par a c :=
  Relation.ReflTransGen.tail h1 ⟨h, e⟩

theorem d_le (hR : Rooted r par d) {s u : V} (h : Desc r par s u) : d s ≤ d u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih =>
    have := hR.d_par _ hc.1
    rw [hc.2] at this
    omega

theorem d_lt (hR : Rooted r par d) {s u : V} (h : Desc r par s u) (hne : s ≠ u) : d s < d u := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, h1, hc⟩
  · exact absurd e.symm hne
  · have := hR.d_par _ hc.1
    rw [hc.2] at this
    have := d_le hR h1
    omega

/-- Every vertex descends from the root. -/
theorem root (hR : Rooted r par d) (u : V) : Desc r par r u := by
  induction hn : d u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : u = r
    · subst hu; exact refl _
    · have := hR.d_par u hu
      exact (ih (d (par u)) (by omega) (par u) rfl).tail hu rfl

/-- A proper descendant descends from a child. -/
theorem exists_kid {v u : V} (h : Desc r par v u) (hne : v ≠ u) :
    ∃ w, w ≠ r ∧ par w = v ∧ Desc r par w u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | head hc hrest _ => exact ⟨_, hc.1, hc.2, hrest⟩

theorem eq_of_par_not {s a : V} (h : Desc r par s a) (hn : ¬ Desc r par s (par a)) : a = s := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, h1, hc⟩
  · exact e
  · exact absurd (hc.2 ▸ h1) hn

/-- The ancestors of a vertex form a chain. -/
theorem comparable {a b u : V} (ha : Desc r par a u) (hb : Desc r par b u) :
    Desc r par a b ∨ Desc r par b a := by
  induction ha with
  | refl => exact Or.inr hb
  | tail ha' hc ih =>
    rcases Relation.ReflTransGen.cases_tail hb with e | ⟨c', hb', hc'⟩
    · subst e
      exact Or.inl (Relation.ReflTransGen.tail ha' hc)
    · have : c' = _ := hc'.2.symm.trans hc.2
      subst this
      exact ih hb'

end Desc

/-! ### exit lemma and top-connectedness -/

/-- **Exit lemma.**  If a connected set `S` (connected in the induced graph) contains a point `a` of a
child-closed set `A` and a point `b` outside `A`, then it contains a vertex of `A` whose parent lies in `S` but
outside `A`. -/
theorem exit {r : V} {par : V → V} {d : V → ℕ} (hR : Rooted r par d) {S A : Set V}
    (hA : ∀ c, c ≠ r → par c ∈ A → c ∈ A) {a b : V} (ha : a ∈ S) (haA : a ∈ A) (hb : b ∈ S)
    (hbA : b ∉ A) (hr : ((rgraph par).induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ x, x ∈ S ∧ x ∈ A ∧ x ≠ r ∧ par x ∈ S ∧ par x ∉ A := by
  by_contra hne
  push Not at hne
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ y : S, Relation.ReflTransGen ((rgraph par).induce S).Adj ⟨a, ha⟩ y → y.1 ∈ A := by
    intro y hy
    induction hy with
    | refl => exact haA
    | @tail y1 y2 _ hadj ih =>
      have hadj' : (rgraph par).Adj y1.1 y2.1 := hadj
      rcases rgraph_adj.1 hadj' with ⟨hne', e | e⟩
      · have hy1r : y1.1 ≠ r := by
          intro hh
          rw [hh, hR.par_root] at e
          exact hne' (by rw [hh, e])
        have h5 := hne y1.1 y1.2 ih hy1r (by rw [e]; exact y2.2)
        rw [e] at h5
        exact h5
      · have hzr : y2.1 ≠ r := by
          intro hh
          rw [hh, hR.par_root] at e
          exact hne' (by rw [hh, ← e])
        exact hA y2.1 hzr (by rw [e]; exact ih)
  exact hbA (key _ hr)

/-- A set with a top element `t` (every other member has its parent in the set) is connected. -/
theorem reachable_of_top {r : V} {par : V → V} {d : V → ℕ} (hR : Rooted r par d) {S : Set V} {t : V}
    (ht : t ∈ S) (htop : ∀ s ∈ S, s ≠ t → s ≠ r ∧ par s ∈ S) (a : V) (ha : a ∈ S) :
    ((rgraph par).induce S).Reachable ⟨a, ha⟩ ⟨t, ht⟩ := by
  induction hn : d a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hat : a = t
    · subst hat; exact SimpleGraph.Reachable.refl _
    · obtain ⟨har, hpa⟩ := htop a ha hat
      have hlt := hR.d_par a har
      have hadj : ((rgraph par).induce S).Adj ⟨a, ha⟩ ⟨par a, hpa⟩ := hR.adj_par har
      exact hadj.reachable.trans (ih (d (par a)) (by omega) (par a) hpa rfl)

end Lax689794Proofs.Trees.RootedTree

end

/-! ### `Lax689794Proofs.Trees.Bridge1To` -/

section

/-!
# Bridge 1, direction (→): an abstract tree decomposition folds into an `RT`

A rooted tree given by a parent function (`Rooted`) with bags whose occurrence sets are connected folds into an
`RT` with `Conn`; then the concept's `TreeDecomposition` is rooted (`exists_rooting`) and folded.
-/

namespace Lax689794Proofs.Trees

open Lax689794Proofs.Trees.RootedTree Lax228581.Treewidth

section fold

variable {V : Type} [Fintype V] {r : V} {par : V → V} {d : V → ℕ}

/-- Folding: the subtree below `v`. -/
theorem exists_rt_sub (hR : Rooted r par d) (bag : V → Finset ℕ)
    (hconn : ∀ x a b (ha : x ∈ bag a) (hb : x ∈ bag b),
      ((rgraph par).induce {i | x ∈ bag i}).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∀ v : V, ∃ t : RT, t.rootBag = bag v ∧ t.Conn ∧ (∀ X ∈ t.bags, ∃ u, Desc r par v u ∧ bag u = X) ∧
      (∀ u, Desc r par v u → bag u ∈ t.bags) := by
  classical
  have : Inhabited RT := ⟨.node ∅ []⟩
  intro v
  induction hn : (Finset.univ.filter (Desc r par v)).card using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have hkid_d : ∀ w, w ≠ r → par w = v → d w = d v + 1 := by
      intro w hw hp
      have := hR.d_par w hw
      rw [hp] at this
      omega
    have ih' : ∀ w, w ≠ r → par w = v → ∃ t : RT, t.rootBag = bag w ∧ t.Conn ∧
        (∀ X ∈ t.bags, ∃ u, Desc r par w u ∧ bag u = X) ∧ (∀ u, Desc r par w u → bag u ∈ t.bags) := by
      intro w hw hp
      refine ih _ ?_ w rfl
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v, by simp [Desc.refl], ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hv
        have := Desc.d_le hR hv
        have := hkid_d w hw hp
        omega
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact (Desc.child hw hp).trans hu
    choose! f hf using ih'
    let kids : Finset V := Finset.univ.filter (fun w => w ≠ r ∧ par w = v)
    have hkids : ∀ w, w ∈ kids ↔ w ≠ r ∧ par w = v := by
      intro w; simp [kids]
    refine ⟨.node (bag v) (kids.toList.map f), rfl, ?_, ?_, ?_⟩
    · rw [RT.conn_node_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hk
        rw [Finset.mem_toList, hkids] at hw
        exact (hf w hw.1 hw.2).2.1
      · intro k hk x hxv hxk
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hk
        rw [Finset.mem_toList, hkids] at hw
        obtain ⟨hw1, hw2⟩ := hw
        obtain ⟨hr1, hc, hb, hb2⟩ := hf w hw1 hw2
        rw [hr1]
        obtain ⟨X, hX, hxX⟩ := (RT.mem_verts_iff _ _).1 hxk
        obtain ⟨u, hu, rfl⟩ := hb X hX
        by_contra hxw
        have hreach := hconn x u v hxX hxv
        obtain ⟨x', hx'S, hx'A, hx'r, hpS, hpA⟩ :=
          exit (S := {i | x ∈ bag i}) (A := {y | Desc r par w y}) hR
            (fun c hc hp => Desc.tail hp hc rfl) hxX hu hxv
            (by
              intro hv
              have := Desc.d_le hR hv
              have := hkid_d w hw1 hw2
              simp only [Set.mem_ofPred_eq] at hv
              omega) hreach
        have := Desc.eq_of_par_not hx'A hpA
        subst this
        exact hxw hx'S
      · rw [List.pairwise_map]
        apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList kids)
        intro w1 hw1 w2 hw2 hne x hx1 hx2
        rw [Finset.mem_toList, hkids] at hw1 hw2
        obtain ⟨X1, hX1, hxX1⟩ := (RT.mem_verts_iff _ _).1 hx1
        obtain ⟨X2, hX2, hxX2⟩ := (RT.mem_verts_iff _ _).1 hx2
        obtain ⟨u1, hu1, rfl⟩ := (hf w1 hw1.1 hw1.2).2.2.1 X1 hX1
        obtain ⟨u2, hu2, rfl⟩ := (hf w2 hw2.1 hw2.2).2.2.1 X2 hX2
        have hreach := hconn x u1 u2 hxX1 hxX2
        have hd1 := hkid_d w1 hw1.1 hw1.2
        have hd2 := hkid_d w2 hw2.1 hw2.2
        obtain ⟨x', hx'S, hx'A, hx'r, hpS, hpA⟩ :=
          exit (S := {i | x ∈ bag i}) (A := {y | Desc r par w1 y}) hR
            (fun c hc hp => Desc.tail hp hc rfl) hxX1 hu1 hxX2
            (by
              intro hv
              simp only [Set.mem_ofPred_eq] at hv
              rcases Desc.comparable hv hu2 with h | h
              · have := Desc.d_lt hR h hne
                omega
              · have := Desc.d_lt hR h (Ne.symm hne)
                omega) hreach
        have := Desc.eq_of_par_not hx'A hpA
        subst this
        rw [hw1.2] at hpS
        exact hpS
    · intro X hX
      rw [RT.bags_node] at hX
      rcases hX with rfl | ⟨k, hk, hX⟩
      · exact ⟨v, Desc.refl _, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hk
        rw [Finset.mem_toList, hkids] at hw
        obtain ⟨u, hu, e⟩ := (hf w hw.1 hw.2).2.2.1 X hX
        exact ⟨u, (Desc.child hw.1 hw.2).trans hu, e⟩
    · intro u hu
      rw [RT.bags_node]
      by_cases huv : v = u
      · subst huv; exact Or.inl rfl
      · obtain ⟨w, hw1, hw2, hwu⟩ := Desc.exists_kid hu huv
        right
        refine ⟨f w, List.mem_map.2 ⟨w, ?_, rfl⟩, (hf w hw1 hw2).2.2.2 u hwu⟩
        rw [Finset.mem_toList, hkids]
        exact ⟨hw1, hw2⟩

/-- Folding at the root. -/
theorem exists_rt (hR : Rooted r par d) (bag : V → Finset ℕ)
    (hconn : ∀ x a b (ha : x ∈ bag a) (hb : x ∈ bag b),
      ((rgraph par).induce {i | x ∈ bag i}).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    ∃ t : RT, t.rootBag = bag r ∧ t.Conn ∧ (∀ X ∈ t.bags, ∃ i, bag i = X) ∧ (∀ i, bag i ∈ t.bags) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_rt_sub hR bag hconn r
  exact ⟨t, h1, h2, fun X hX => let ⟨u, _, e⟩ := h3 X hX; ⟨u, e⟩, fun i => h4 i (Desc.root hR i)⟩

end fold

theorem reachable_congr {V : Type} {T T' : SimpleGraph V} (hT : T = T') {S S' : Set V} (hS : S = S')
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (h : (T.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (T'.induce S').Reachable ⟨a, hS ▸ ha⟩ ⟨b, hS ▸ hb⟩ := by
  subst hT; subst hS; exact h

/-- **Bridge 1, (→).** -/
theorem rt_of_hasTreewidthAtMost {n : ℕ} {G : SimpleGraph (Fin n)} {w : ℕ}
    (h : HasTreewidthAtMost G w) :
    ∃ t : RT, t.IsTD (liftGraph G) (Finset.range n) ∧ t.Width w := by
  obtain ⟨D, hD⟩ := h
  have := D.nodeFintype
  have hne : Nonempty D.Node := D.isTree.connected.nonempty
  obtain ⟨r⟩ := hne
  obtain ⟨par, d, hR, heq⟩ := exists_rooting D.isTree r
  let bag' : D.Node → Finset ℕ := fun i => (D.bag i).map Fin.valEmbedding
  have hmem : ∀ x i, x ∈ bag' i ↔ ∃ y : Fin n, y ∈ D.bag i ∧ y.val = x := by
    intro x i; simp [bag']
  have hconn : ∀ x a b (ha : x ∈ bag' a) (hb : x ∈ bag' b),
      ((rgraph par).induce {i | x ∈ bag' i}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro x a b ha hb
    obtain ⟨y, hya, rfl⟩ := (hmem x a).1 ha
    obtain ⟨y', hyb, hy'⟩ := (hmem _ b).1 hb
    have hyy : y' = y := Fin.ext hy'
    subst hyy
    have hS : {i | y'.val ∈ bag' i} = {i | y' ∈ D.bag i} := by
      ext i
      simp only [Set.mem_ofPred_eq]
      rw [hmem]
      constructor
      · rintro ⟨z, hz, hzy⟩
        rwa [Fin.ext hzy] at hz
      · intro hy; exact ⟨y', hy, rfl⟩
    have := reachable_congr heq hS.symm (a := a) (b := b) hya hyb
      ((D.bag_indices_connected y').preconnected ⟨a, hya⟩ ⟨b, hyb⟩)
    exact this
  obtain ⟨t, hroot, hconn', hb1, hb2⟩ := exists_rt hR bag' hconn
  refine ⟨t, ⟨?_, ?_, hconn'⟩, ?_⟩
  · ext x
    rw [RT.mem_verts_iff, Finset.mem_range]
    constructor
    · rintro ⟨X, hX, hx⟩
      obtain ⟨i, rfl⟩ := hb1 X hX
      obtain ⟨y, _, rfl⟩ := (hmem x i).1 hx
      exact y.2
    · intro hx
      obtain ⟨i, hi⟩ := D.vertex_mem_bag ⟨x, hx⟩
      exact ⟨bag' i, hb2 i, (hmem x i).2 ⟨⟨x, hx⟩, hi, rfl⟩⟩
  · intro u v huv _ _
    obtain ⟨u', v', hadj, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 huv
    obtain ⟨i, hui, hvi⟩ := D.edge_mem_bag hadj
    exact ⟨bag' i, hb2 i, (hmem _ i).2 ⟨u', hui, rfl⟩, (hmem _ i).2 ⟨v', hvi, rfl⟩⟩
  · intro X hX
    obtain ⟨i, rfl⟩ := hb1 X hX
    simpa [bag'] using hD i

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.Bridge1Paths` -/

section

/-!
# Nodes of an `RT` as paths

`paths t` is the (finite) set of paths (child indices from the root) of an `RT`; `bagAt t p` the bag at a path.
-/

namespace Lax689794Proofs.Trees

namespace RT

mutual
/-- The set of nodes of the tree, as paths of child indices. -/
def paths : RT → Finset (List ℕ)
  | .node _ ks => insert [] (pathsL ks 0)
/-- Paths into a list of trees whose first index is `j`. -/
def pathsL : List RT → ℕ → Finset (List ℕ)
  | [], _ => ∅
  | k :: ks, j => (paths k).image (List.cons j) ∪ pathsL ks (j + 1)
end

mutual
/-- The bag at a path (empty for a non-path). -/
def bagAt : RT → List ℕ → Finset ℕ
  | .node b _, [] => b
  | .node _ ks, i :: p => bagAtL ks i p
/-- The bag below the `i`-th tree of the list. -/
def bagAtL : List RT → ℕ → List ℕ → Finset ℕ
  | [], _, _ => ∅
  | k :: _, 0, p => bagAt k p
  | _ :: ks, i + 1, p => bagAtL ks i p
end

theorem mem_pathsL (ks : List RT) (j : ℕ) (q : List ℕ) :
    q ∈ pathsL ks j ↔ ∃ i k q', ks[i]? = some k ∧ q' ∈ paths k ∧ q = (j + i) :: q' := by
  induction ks generalizing j with
  | nil => simp [pathsL]
  | cons k ks ih =>
    simp only [pathsL, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨q', hq', rfl⟩ | ⟨i, k', q', h1, h2, rfl⟩)
      · exact ⟨0, k, q', by simp, hq', by simp⟩
      · exact ⟨i + 1, k', q', by simpa using h1, h2, by congr 1; omega⟩
    · rintro ⟨i, k', q', h1, h2, rfl⟩
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        exact Or.inl ⟨q', h2, by simp⟩
      · simp only [List.getElem?_cons_succ] at h1
        exact Or.inr ⟨i, k', q', h1, h2, by congr 1; omega⟩

theorem mem_paths_node (b : Finset ℕ) (ks : List RT) (p : List ℕ) :
    p ∈ paths (.node b ks) ↔ p = [] ∨ ∃ i k q', ks[i]? = some k ∧ q' ∈ paths k ∧ p = i :: q' := by
  simp only [paths, Finset.mem_insert, mem_pathsL, zero_add]

theorem bagAtL_of_getElem? : ∀ (ks : List RT) (i : ℕ) (k : RT) (p : List ℕ),
    ks[i]? = some k → bagAtL ks i p = bagAt k p
  | [], i, k, p, h => by simp at h
  | k' :: ks, 0, k, p, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [bagAtL]
  | k' :: ks, i + 1, k, p, h => by
    simp only [List.getElem?_cons_succ] at h
    simp [bagAtL, bagAtL_of_getElem? ks i k p h]

theorem bagAt_nil (b : Finset ℕ) (ks : List RT) : bagAt (.node b ks) [] = b := by simp [bagAt]

theorem bagAt_cons (b : Finset ℕ) (ks : List RT) (i : ℕ) (k : RT) (p : List ℕ) (h : ks[i]? = some k) :
    bagAt (.node b ks) (i :: p) = bagAt k p := by
  simp only [bagAt]; exact bagAtL_of_getElem? ks i k p h

theorem nil_mem_paths (t : RT) : ([] : List ℕ) ∈ paths t := by
  cases t; simp [paths]

/-- Paths are closed under removing the last step. -/
theorem dropLast_mem_paths (t : RT) : ∀ p ∈ paths t, p.dropLast ∈ paths t := by
  induction t using RT.ind with
  | _ b ks ih =>
    intro p hp
    rcases (mem_paths_node b ks p).1 hp with rfl | ⟨i, k, q', hk, hq', rfl⟩
    · simpa using nil_mem_paths _
    · rcases q' with _ | ⟨a, q''⟩
      · simpa using nil_mem_paths _
      · have := ih k (List.mem_of_getElem? hk) _ hq'
        rw [List.dropLast_cons_of_ne_nil (by simp)]
        exact (mem_paths_node b ks _).2 (Or.inr ⟨i, k, _, hk, this, rfl⟩)

/-- Every bag of the tree is the bag at some path. -/
theorem exists_path_of_mem_bags (t : RT) : ∀ X ∈ t.bags, ∃ p ∈ paths t, bagAt t p = X := by
  induction t using RT.ind with
  | _ b ks ih =>
    intro X hX
    rcases (bags_node b ks).1 hX with rfl | ⟨k, hk, hXk⟩
    · exact ⟨[], nil_mem_paths _, bagAt_nil _ _⟩
    · obtain ⟨p, hp, hpX⟩ := ih k hk X hXk
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hk
      exact ⟨i :: p, (mem_paths_node b ks _).2 (Or.inr ⟨i, k, p, hi, hp, rfl⟩),
        by rw [bagAt_cons b ks i k p hi, hpX]⟩

/-- The bag at any path is a bag of the tree. -/
theorem bagAt_mem_bags (t : RT) : ∀ p ∈ paths t, bagAt t p ∈ t.bags := by
  induction t using RT.ind with
  | _ b ks ih =>
    intro p hp
    rcases (mem_paths_node b ks p).1 hp with rfl | ⟨i, k, q', hk, hq', rfl⟩
    · rw [bagAt_nil]; exact (bags_node b ks).2 (Or.inl rfl)
    · rw [bagAt_cons b ks i k q' hk]
      exact (bags_node b ks).2 (Or.inr ⟨k, List.mem_of_getElem? hk, ih k (List.mem_of_getElem? hk) q' hq'⟩)

theorem bagAt_nil_eq (t : RT) : bagAt t [] = t.rootBag := by cases t; simp [bagAt, rootBag]

theorem mem_verts_of_bagAt {t : RT} {q : List ℕ} (hq : q ∈ paths t) {x : ℕ} (h : x ∈ bagAt t q) :
    x ∈ t.verts :=
  (mem_verts_iff _ _).2 ⟨_, bagAt_mem_bags t q hq, h⟩

/-- **Top of an occurrence set.**  In a tree with `Conn`, the paths whose bag contains `x` form a connected
set with a top element: all its other members have their parent in the set. -/
theorem top_exists : ∀ t : RT, t.Conn → ∀ x : ℕ, (∃ p ∈ paths t, x ∈ bagAt t p) →
    ∃ p₀ ∈ paths t, x ∈ bagAt t p₀ ∧
      ∀ q ∈ paths t, x ∈ bagAt t q → q ≠ p₀ → q ≠ [] ∧ x ∈ bagAt t q.dropLast := by
  intro t
  induction t using RT.ind with
  | _ b ks ih =>
    intro hc x hx
    obtain ⟨hks, h2, h3⟩ := (conn_node_iff b ks).1 hc
    by_cases hxb : x ∈ b
    · refine ⟨[], nil_mem_paths _, by rwa [bagAt_nil], ?_⟩
      intro q hq hxq hne
      rcases (mem_paths_node b ks q).1 hq with rfl | ⟨i, k, q', hk, hq', rfl⟩
      · exact absurd rfl hne
      · refine ⟨by simp, ?_⟩
        rw [bagAt_cons b ks i k q' hk] at hxq
        have hkm := List.mem_of_getElem? hk
        have hxv := mem_verts_of_bagAt hq' hxq
        have hroot := h2 k hkm x hxb hxv
        obtain ⟨p₀, hp₀, hxp₀, htop⟩ := ih k hkm (hks k hkm) x ⟨q', hq', hxq⟩
        have hp₀nil : p₀ = [] := by
          by_contra hne'
          have := (htop [] (nil_mem_paths k) (by rw [bagAt_nil_eq]; exact hroot) (Ne.symm hne')).1
          exact absurd rfl this
        subst hp₀nil
        rcases q' with _ | ⟨a, q''⟩
        · simpa [bagAt_nil] using hxb
        · have := (htop (a :: q'') hq' hxq (List.cons_ne_nil _ _)).2
          rw [List.dropLast_cons_of_ne_nil (by simp), bagAt_cons b ks i k _ hk]
          exact this
    · obtain ⟨p, hp, hxp⟩ := hx
      rcases (mem_paths_node b ks p).1 hp with rfl | ⟨i, k, q', hk, hq', rfl⟩
      · rw [bagAt_nil] at hxp; exact absurd hxp hxb
      · rw [bagAt_cons b ks i k q' hk] at hxp
        have hkm := List.mem_of_getElem? hk
        obtain ⟨p₀, hp₀, hxp₀, htop⟩ := ih k hkm (hks k hkm) x ⟨q', hq', hxp⟩
        refine ⟨i :: p₀, (mem_paths_node b ks _).2 (Or.inr ⟨i, k, p₀, hk, hp₀, rfl⟩),
          by rw [bagAt_cons b ks i k p₀ hk]; exact hxp₀, ?_⟩
        intro q hq hxq hne
        rcases (mem_paths_node b ks q).1 hq with rfl | ⟨j, k', q'', hk', hq'', rfl⟩
        · rw [bagAt_nil] at hxq; exact absurd hxq hxb
        · rw [bagAt_cons b ks j k' q'' hk'] at hxq
          have hji : j = i := by
            by_contra hji
            have hxv1 := mem_verts_of_bagAt hq' hxp
            have hxv2 := mem_verts_of_bagAt hq'' hxq
            rw [List.pairwise_iff_getElem] at h3
            obtain ⟨hi1, hk1⟩ := List.getElem?_eq_some_iff.1 hk
            obtain ⟨hj1, hk2⟩ := List.getElem?_eq_some_iff.1 hk'
            rcases lt_or_gt_of_ne hji with h | h
            · exact hxb (h3 j i hj1 hi1 h x (by rw [hk2]; exact hxv2) (by rw [hk1]; exact hxv1))
            · exact hxb (h3 i j hi1 hj1 h x (by rw [hk1]; exact hxv1) (by rw [hk2]; exact hxv2))
          subst hji
          rw [hk] at hk'
          have hkk : k = k' := Option.some.inj hk'
          subst hkk
          have hq_ne : q'' ≠ p₀ := fun e => hne (by rw [e])
          obtain ⟨hne0, hd⟩ := htop q'' hq'' hxq hq_ne
          refine ⟨by simp, ?_⟩
          obtain ⟨a, q3, rfl⟩ := List.exists_cons_of_ne_nil hne0
          rw [List.dropLast_cons_of_ne_nil (by simp), bagAt_cons b ks j k _ hk]
          exact hd

end RT

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.Bridge1From` -/

section

/-!
# Bridge 1, direction (←): an `RT` decomposition is a `TreeDecomposition`

The abstract tree lives on the nodes-as-paths of the `RT` (`RT.paths`); the parent of a path drops its last step.
-/

namespace Lax689794Proofs.Trees

open Lax689794Proofs.Trees.RootedTree Lax228581.Treewidth

theorem hasTreewidthAtMost_of_rt {n : ℕ} {G : SimpleGraph (Fin n)} {w : ℕ} {t : RT}
    (htd : t.IsTD (liftGraph G) (Finset.range n)) (hw : t.Width w) : HasTreewidthAtMost G w := by
  classical
  let N := {p : List ℕ // p ∈ t.paths}
  let r : N := ⟨[], RT.nil_mem_paths t⟩
  let par : N → N := fun p => ⟨p.1.dropLast, RT.dropLast_mem_paths t _ p.2⟩
  let dd : N → ℕ := fun p => p.1.length
  have hR : Rooted r par dd := by
    refine ⟨rfl, ?_⟩
    intro x hx
    have : x.1 ≠ [] := fun e => hx (Subtype.ext e)
    show x.1.dropLast.length + 1 = x.1.length
    rw [List.length_dropLast]
    have := List.length_pos_iff.2 this
    omega
  let bag : N → Finset (Fin n) := fun q => Finset.univ.filter (fun y => y.1 ∈ t.bagAt q.1)
  have hbag : ∀ q y, y ∈ bag q ↔ y.1 ∈ t.bagAt q.1 := by intro q y; simp [bag]
  have hocc : ∀ y : Fin n, ∃ p ∈ t.paths, y.1 ∈ t.bagAt p := by
    intro y
    have : y.1 ∈ t.verts := by rw [htd.verts_eq]; exact Finset.mem_range.2 y.2
    obtain ⟨X, hX, hyX⟩ := (RT.mem_verts_iff _ _).1 this
    obtain ⟨p, hp, rfl⟩ := RT.exists_path_of_mem_bags t X hX
    exact ⟨p, hp, hyX⟩
  refine ⟨{ Node := N, tree := rgraph par, isTree := hR.isTree, bag := bag,
            vertex_mem_bag := ?_, edge_mem_bag := ?_, bag_indices_connected := ?_ }, ?_⟩
  · intro y
    obtain ⟨p, hp, h⟩ := hocc y
    exact ⟨⟨p, hp⟩, (hbag _ _).2 h⟩
  · intro u v huv
    have hadj : (liftGraph G).Adj u.1 v.1 := (SimpleGraph.map_adj _ _ _ _).2 ⟨u, v, huv, rfl, rfl⟩
    obtain ⟨X, hX, hu, hv⟩ := htd.edges u.1 v.1 hadj (Finset.mem_range.2 u.2) (Finset.mem_range.2 v.2)
    obtain ⟨p, hp, rfl⟩ := RT.exists_path_of_mem_bags t X hX
    exact ⟨⟨p, hp⟩, (hbag _ _).2 hu, (hbag _ _).2 hv⟩
  · intro y
    obtain ⟨p, hp, h⟩ := hocc y
    obtain ⟨p₀, hp₀, hyp₀, htop⟩ := RT.top_exists t htd.conn y.1 ⟨p, hp, h⟩
    have ht₀ : (⟨p₀, hp₀⟩ : N) ∈ {i : N | y ∈ bag i} := (hbag _ _).2 hyp₀
    have htop' : ∀ s ∈ {i : N | y ∈ bag i}, s ≠ ⟨p₀, hp₀⟩ → s ≠ r ∧ par s ∈ {i : N | y ∈ bag i} := by
      intro s hs hne
      have hq : s.1 ≠ p₀ := fun e => hne (Subtype.ext e)
      obtain ⟨h1, h2⟩ := htop s.1 s.2 ((hbag _ _).1 hs) hq
      exact ⟨fun e => h1 (congrArg Subtype.val e), (hbag _ _).2 h2⟩
    have : Nonempty ↥{i : N | y ∈ bag i} := ⟨⟨_, ht₀⟩⟩
    exact ⟨fun a b => (reachable_of_top hR ht₀ htop' a.1 a.2).trans
      (reachable_of_top hR ht₀ htop' b.1 b.2).symm⟩
  · intro q
    refine le_trans ?_ (hw _ (RT.bagAt_mem_bags t q.1 q.2))
    apply Finset.card_le_card_of_injOn Fin.val
    · intro y hy
      exact (hbag _ _).1 hy
    · intro a _ b _ e
      exact Fin.ext e

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.Bridge1` -/

section

/-!
# Bridge 1: `RT ↔ Lax228581.Treewidth.TreeDecomposition`

* `hasTreewidthAtMost_iff_rt` : the concept's `HasTreewidthAtMost` in terms of `RT`.
  (→) roots the abstract tree (`exists_rooting`: parent function and depth from the distance to the root) and
  folds it into an `RT` by induction on the descendant sets (`exists_rt_sub`); `Conn` follows from the
  connectedness of the occurrence sets via the *exit lemma*.
  (←) builds the abstract tree on the nodes-as-paths of the `RT` (`RT.paths`), parent = drop the last step;
  connectedness of an occurrence set follows from its top element (`RT.top_exists`).
* `hasTreewidthAtMost_prefix` : monotonicity under induced subgraphs on initial segments, via `RT.restrict`.

Files: `Bridge1Root` (parent-function trees), `Bridge1Rt` (basic `RT` facts), `Bridge1To`, `Bridge1Paths`,
`Bridge1From`, `Bridge1Restrict`.
-/

namespace Lax689794Proofs.Trees

open Lax228581.Treewidth

/-- **Bridge 1 (statement side).**  `HasTreewidthAtMost` of the concept package, in terms of `RT`. -/
theorem hasTreewidthAtMost_iff_rt {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ) :
    HasTreewidthAtMost G w ↔ ∃ t : RT, t.IsTD (liftGraph G) (Finset.range n) ∧ t.Width w :=
  ⟨rt_of_hasTreewidthAtMost, fun ⟨_, h1, h2⟩ => hasTreewidthAtMost_of_rt h1 h2⟩

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.WordLayout` -/

section

/-!
# Nice-decomposition words in arbitrary layout (T2)

`GraphWords.NiceDecomposition` allows *any* topological layout of the nodes (the first child of a node is the node just
before it; the second child of a join is an arbitrary earlier node) and arbitrary junk in the unused fields of a record.
`NT.encode` produces only one canonical layout.  So the word format is read by `ofWord`, which ignores the junk and the
layout, and everything in this file is proved for an *arbitrary* word `D` satisfying `Lay n D` (the graph-independent
half of `NiceDecomposition`).

Notation: `N = nodeCount D`; `bagN n D i` is `bagAt n D i` with vertices as naturals; `ofWord D i` is the nice tree
rooted at node `i`; `desc D i` the set of nodes of that subtree.
-/

namespace Lax689794Proofs.Trees

namespace Word

open Lax689794.GraphWords

/-! ## bags as sets of naturals -/

/-- `bagAt` with the vertices as natural numbers. -/
def bagN (n : ℕ) (D : List ℕ) (i : ℕ) : Finset ℕ := (bagAt n D i).map Fin.valEmbedding

lemma mem_bagN {n : ℕ} {D : List ℕ} {i u : ℕ} :
    u ∈ bagN n D i ↔ ∃ h : u < n, (⟨u, h⟩ : Fin n) ∈ bagAt n D i := by
  unfold bagN
  simp only [Finset.mem_map, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h, hu⟩; exact ⟨⟨u, h⟩, hu, rfl⟩

lemma bagN_zero (n : ℕ) (D : List ℕ) : bagN n D 0 = ∅ := by simp [bagN, bagAt]

lemma bagN_succ_intro {n : ℕ} {D : List ℕ} {i : ℕ} (hk : kind D (i + 1) = 1) (hv : vertex D (i + 1) < n) :
    bagN n D (i + 1) = insert (vertex D (i + 1)) (bagN n D i) := by
  simp [bagN, bagAt, hk, hv, Finset.map_insert]

lemma bagN_succ_forget {n : ℕ} {D : List ℕ} {i : ℕ} (hk : kind D (i + 1) = 2) (hv : vertex D (i + 1) < n) :
    bagN n D (i + 1) = (bagN n D i).erase (vertex D (i + 1)) := by
  simp [bagN, bagAt, hk, hv, Finset.map_erase]

lemma bagN_succ_join {n : ℕ} {D : List ℕ} {i : ℕ} (hk : kind D (i + 1) = 3) :
    bagN n D (i + 1) = bagN n D i := by
  simp [bagN, bagAt, hk]

lemma bagN_succ_leaf {n : ℕ} {D : List ℕ} {i : ℕ} (h1 : kind D (i + 1) ≠ 1) (h2 : kind D (i + 1) ≠ 2)
    (h3 : kind D (i + 1) ≠ 3) : bagN n D (i + 1) = ∅ := by
  simp [bagN, bagAt, h1, h2, h3]

/-! ## the layout conditions -/

/-- The graph-independent half of `NiceDecomposition`: the word is `N` records, every record has the right shape, and
every non-last node has exactly one parent.  (The tree condition follows, `Lay.isTree`.) -/
structure Lay (n : ℕ) (D : List ℕ) : Prop where
  length_eq : D.length = 1 + 3 * nodeCount D
  nonempty : 0 < nodeCount D
  shape : ∀ i, i < nodeCount D →
    kind D i = 0 ∨
    (0 < i ∧ kind D i = 1 ∧ vertex D i < n ∧
      ∀ h : vertex D i < n, (⟨vertex D i, h⟩ : Fin n) ∉ bagAt n D (i - 1)) ∨
    (0 < i ∧ kind D i = 2 ∧ vertex D i < n ∧
      ∀ h : vertex D i < n, (⟨vertex D i, h⟩ : Fin n) ∈ bagAt n D (i - 1)) ∨
    (0 < i ∧ kind D i = 3 ∧ other D i + 1 < i ∧
      bagAt n D (other D i) = bagAt n D (i - 1))
  parent : ∀ c, c + 1 < nodeCount D → ∃! p, IsChild D c p

variable {n : ℕ} {D : List ℕ}

/-- Introduce nodes. -/
lemma Lay.intro_data (L : Lay n D) {i : ℕ} (hi : i < nodeCount D) (hk : kind D i = 1) :
    0 < i ∧ vertex D i < n ∧ vertex D i ∉ bagN n D (i - 1) := by
  rcases L.shape i hi with h | ⟨h0, h1, hv, hb⟩ | ⟨h0, h1, hv, hb⟩ | ⟨h0, h1, hv, hb⟩
  · omega
  · refine ⟨h0, hv, fun hm => ?_⟩
    obtain ⟨h, hm⟩ := mem_bagN.1 hm
    exact hb h hm
  · omega
  · omega

/-- Forget nodes. -/
lemma Lay.forget_data (L : Lay n D) {i : ℕ} (hi : i < nodeCount D) (hk : kind D i = 2) :
    0 < i ∧ vertex D i < n ∧ vertex D i ∈ bagN n D (i - 1) := by
  rcases L.shape i hi with h | ⟨h0, h1, hv, hb⟩ | ⟨h0, h1, hv, hb⟩ | ⟨h0, h1, hv, hb⟩
  · omega
  · omega
  · exact ⟨h0, hv, mem_bagN.2 ⟨hv, hb hv⟩⟩
  · omega

/-- Join nodes. -/
lemma Lay.join_data (L : Lay n D) {i : ℕ} (hi : i < nodeCount D) (hk : kind D i = 3) :
    0 < i ∧ other D i + 1 < i ∧ bagN n D (other D i) = bagN n D (i - 1) := by
  rcases L.shape i hi with h | ⟨h0, h1, hv, hb⟩ | ⟨h0, h1, hv, hb⟩ | ⟨h0, h1, hv, hb⟩
  · omega
  · omega
  · omega
  · exact ⟨h0, hv, by simp only [bagN, hb]⟩

/-- The node after `i` has a parent iff it's not the last. -/
lemma Lay.isChild_lt (L : Lay n D) {c p : ℕ} (h : IsChild D c p) : c < p ∧ p < nodeCount D := by
  obtain ⟨hp, h⟩ := h
  refine ⟨?_, hp⟩
  rcases h with ⟨-, h⟩ | ⟨hk, h | h⟩
  · omega
  · omega
  · have := (L.join_data hp hk).2.1; omega

/-! ## the tree read off a word -/

/-- The nice tree rooted at node `i` (junk fields and the layout are ignored). -/
def ofWord (D : List ℕ) : ℕ → NT
  | 0 => .leaf
  | i + 1 =>
    if kind D (i + 1) = 1 then .intro (vertex D (i + 1)) (ofWord D i)
    else if kind D (i + 1) = 2 then .forget (vertex D (i + 1)) (ofWord D i)
    else if kind D (i + 1) = 3 then
      (if h : other D (i + 1) < i then .join (ofWord D i) (ofWord D (other D (i + 1))) else .leaf)
    else .leaf
termination_by i => i
decreasing_by all_goals omega

/-- The nodes of the subtree rooted at `i`. -/
def desc (D : List ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | i + 1 =>
    if kind D (i + 1) = 1 ∨ kind D (i + 1) = 2 then insert (i + 1) (desc D i)
    else if kind D (i + 1) = 3 then
      (if h : other D (i + 1) < i then insert (i + 1) (desc D i ∪ desc D (other D (i + 1))) else {i + 1})
    else {i + 1}
termination_by i => i
decreasing_by all_goals omega

lemma ofWord_zero : ofWord D 0 = .leaf := by rw [ofWord]

lemma ofWord_intro {i : ℕ} (h : kind D (i + 1) = 1) :
    ofWord D (i + 1) = .intro (vertex D (i + 1)) (ofWord D i) := by
  rw [ofWord]; simp [h]

lemma ofWord_forget {i : ℕ} (h : kind D (i + 1) = 2) :
    ofWord D (i + 1) = .forget (vertex D (i + 1)) (ofWord D i) := by
  rw [ofWord]; simp [h]

lemma ofWord_join {i : ℕ} (h : kind D (i + 1) = 3) (ho : other D (i + 1) < i) :
    ofWord D (i + 1) = .join (ofWord D i) (ofWord D (other D (i + 1))) := by
  rw [ofWord]; simp [h, ho]

lemma ofWord_leaf {i : ℕ} (h1 : kind D (i + 1) ≠ 1) (h2 : kind D (i + 1) ≠ 2) (h3 : kind D (i + 1) ≠ 3) :
    ofWord D (i + 1) = .leaf := by
  rw [ofWord]; simp [h1, h2, h3]

lemma desc_zero : desc D 0 = {0} := by rw [desc]

lemma desc_intro {i : ℕ} (h : kind D (i + 1) = 1) : desc D (i + 1) = insert (i + 1) (desc D i) := by
  rw [desc]; simp [h]

lemma desc_forget {i : ℕ} (h : kind D (i + 1) = 2) : desc D (i + 1) = insert (i + 1) (desc D i) := by
  rw [desc]; simp [h]

lemma desc_join {i : ℕ} (h : kind D (i + 1) = 3) (ho : other D (i + 1) < i) :
    desc D (i + 1) = insert (i + 1) (desc D i ∪ desc D (other D (i + 1))) := by
  rw [desc]; simp [h, ho]

lemma desc_leaf {i : ℕ} (h1 : kind D (i + 1) ≠ 1) (h2 : kind D (i + 1) ≠ 2) (h3 : kind D (i + 1) ≠ 3) :
    desc D (i + 1) = {i + 1} := by
  rw [desc]; simp [h1, h2, h3]

/-- The case analysis at node `i + 1`. -/
inductive Node (n : ℕ) (D : List ℕ) (i : ℕ) : Prop
  | leaf (h1 : kind D (i + 1) ≠ 1) (h2 : kind D (i + 1) ≠ 2) (h3 : kind D (i + 1) ≠ 3)
  | intro (h : kind D (i + 1) = 1) (hv : vertex D (i + 1) < n) (hn : vertex D (i + 1) ∉ bagN n D i)
  | forget (h : kind D (i + 1) = 2) (hv : vertex D (i + 1) < n) (hn : vertex D (i + 1) ∈ bagN n D i)
  | join (h : kind D (i + 1) = 3) (ho : other D (i + 1) < i) (hb : bagN n D (other D (i + 1)) = bagN n D i)

lemma Lay.node (L : Lay n D) {i : ℕ} (hi : i + 1 < nodeCount D) : Node n D i := by
  by_cases h1 : kind D (i + 1) = 1
  · obtain ⟨-, hv, hn⟩ := L.intro_data hi h1
    exact .intro h1 hv (by simpa using hn)
  by_cases h2 : kind D (i + 1) = 2
  · obtain ⟨-, hv, hn⟩ := L.forget_data hi h2
    exact .forget h2 hv (by simpa using hn)
  by_cases h3 : kind D (i + 1) = 3
  · obtain ⟨-, ho, hb⟩ := L.join_data hi h3
    exact .join h3 (by omega) (by simpa using hb)
  exact .leaf h1 h2 h3

end Word

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.WordDesc` -/

section

/-!
# The subtree of a node of a word in arbitrary layout (T2)

`desc D i` (the nodes below `i`) satisfies: it is closed under children, contained in `[0, i]`, transitive, its members
are linearly ordered along parent chains, the two subtrees of a join are disjoint, and `desc D (N-1)` is everything.
All from `Lay` (the unique parent).
-/

namespace Lax689794Proofs.Trees

namespace Word

open Lax689794.GraphWords

variable {n : ℕ} {D : List ℕ}

lemma self_mem_desc (D : List ℕ) (i : ℕ) : i ∈ desc D i := by
  cases i with
  | zero => simp [desc_zero]
  | succ i =>
    rw [desc]
    split_ifs <;> simp

lemma desc_le (D : List ℕ) : ∀ i j, j ∈ desc D i → j ≤ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro j hj
    cases i with
    | zero => simp [desc_zero] at hj; omega
    | succ i =>
      rw [desc] at hj
      split_ifs at hj with h1 h2 h3
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · exact (ih i (by omega) j hj).trans (by omega)
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · rcases Finset.mem_union.1 hj with hj | hj
          · exact (ih i (by omega) j hj).trans (by omega)
          · exact (ih _ (by omega) j hj).trans (by omega)
      · simp at hj; omega
      · simp at hj; omega

lemma kind_zero (L : Lay n D) : kind D 0 = 0 := by
  rcases L.shape 0 L.nonempty with h | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · exact h
  all_goals omega

/-- Children of the node `i + 1`. -/
lemma Lay.isChild_succ_leaf (_L : Lay n D) {i c : ℕ} (_hi : i + 1 < nodeCount D) (h1 : kind D (i + 1) ≠ 1)
    (h2 : kind D (i + 1) ≠ 2) (h3 : kind D (i + 1) ≠ 3) : ¬ IsChild D c (i + 1) := by
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> omega

lemma Lay.isChild_succ_unary (_L : Lay n D) {i c : ℕ} (hk : kind D (i + 1) = 1 ∨ kind D (i + 1) = 2)
    (hi : i + 1 < nodeCount D) : IsChild D c (i + 1) ↔ c = i := by
  constructor
  · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · omega
    · omega
  · rintro rfl; exact ⟨hi, Or.inl ⟨hk, rfl⟩⟩

lemma Lay.isChild_succ_join (_L : Lay n D) {i c : ℕ} (hk : kind D (i + 1) = 3)
    (hi : i + 1 < nodeCount D) : IsChild D c (i + 1) ↔ c = i ∨ c = other D (i + 1) := by
  constructor
  · rintro ⟨-, ⟨h, -⟩ | ⟨-, h | h⟩⟩
    · omega
    · left; omega
    · right; exact h
  · rintro (rfl | rfl)
    · exact ⟨hi, Or.inr ⟨hk, Or.inl rfl⟩⟩
    · exact ⟨hi, Or.inr ⟨hk, Or.inr rfl⟩⟩

lemma Lay.not_isChild_zero (L : Lay n D) {c : ℕ} : ¬ IsChild D c 0 := by
  rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> rw [kind_zero L] at h <;> omega

/-- Descent: a node is below `m` iff it is `m` or below a child. -/
lemma Lay.mem_desc_iff (L : Lay n D) {m x : ℕ} (hm : m < nodeCount D) :
    x ∈ desc D m ↔ x = m ∨ ∃ c, IsChild D c m ∧ x ∈ desc D c := by
  cases m with
  | zero =>
    simp only [desc_zero, Finset.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | ⟨c, hc, -⟩)
      · exact h
      · exact absurd hc L.not_isChild_zero
  | succ i =>
    rcases L.node hm with ⟨h1, h2, h3⟩ | ⟨hkd, -, -⟩ | ⟨hkd, -, -⟩ | ⟨hkd, ho, -⟩
    · rw [desc_leaf h1 h2 h3]
      simp only [Finset.mem_singleton]
      constructor
      · exact Or.inl
      · rintro (h | ⟨c, hc, -⟩)
        · exact h
        · exact absurd hc (L.isChild_succ_leaf hm h1 h2 h3)
    · rw [desc_intro hkd, Finset.mem_insert]
      simp only [L.isChild_succ_unary (Or.inl hkd) hm]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨i, rfl, h⟩
      · rintro (h | ⟨c, rfl, h⟩)
        · exact Or.inl h
        · exact Or.inr h
    · rw [desc_forget hkd, Finset.mem_insert]
      simp only [L.isChild_succ_unary (Or.inr hkd) hm]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨i, rfl, h⟩
      · rintro (h | ⟨c, rfl, h⟩)
        · exact Or.inl h
        · exact Or.inr h
    · rw [desc_join hkd ho, Finset.mem_insert, Finset.mem_union]
      simp only [L.isChild_succ_join hkd hm]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr ⟨i, Or.inl rfl, h⟩
        · exact Or.inr ⟨_, Or.inr rfl, h⟩
      · rintro (h | ⟨c, rfl | rfl, h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-- Children have smaller indices. -/
lemma Lay.child_desc_sub (L : Lay n D) {c p : ℕ} (h : IsChild D c p) : desc D c ⊆ desc D p := by
  intro x hx
  exact (L.mem_desc_iff h.1).2 (Or.inr ⟨c, h, hx⟩)

/-- Transitivity of descent. -/
lemma Lay.desc_trans (L : Lay n D) : ∀ c a b, c < nodeCount D → a ∈ desc D b → b ∈ desc D c → a ∈ desc D c := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro a b hc hab hbc
    rcases (L.mem_desc_iff hc).1 hbc with rfl | ⟨c', hc', hbc'⟩
    · exact hab
    · have hlt := L.isChild_lt hc'
      exact L.child_desc_sub hc' (ih c' hlt.1 a b (by omega) hab hbc')

lemma Lay.desc_sub_of_mem (L : Lay n D) {b c : ℕ} (hc : c < nodeCount D) (h : b ∈ desc D c) :
    desc D b ⊆ desc D c := fun _ ha => L.desc_trans c _ b hc ha h

/-- The parent, unique. -/
lemma Lay.parent_unique (L : Lay n D) {x p q : ℕ} (hp : IsChild D x p) (hq : IsChild D x q) : p = q := by
  have hx : x + 1 < nodeCount D := by
    have := L.isChild_lt hp; omega
  obtain ⟨r, -, hr⟩ := L.parent x hx
  rw [hr p hp, hr q hq]

/-- Every node is below the last one. -/
lemma Lay.desc_full (L : Lay n D) : desc D (nodeCount D - 1) = Finset.range (nodeCount D) := by
  have hN := L.nonempty
  ext x
  simp only [Finset.mem_range]
  constructor
  · intro hx; have := desc_le D _ x hx; omega
  · intro hx
    obtain ⟨k, hk⟩ : ∃ k, nodeCount D - 1 - x = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      by_cases hxl : x = nodeCount D - 1
      · subst hxl; exact self_mem_desc D _
      · have hx1 : x + 1 < nodeCount D := by omega
        obtain ⟨p, hp, -⟩ := L.parent x hx1
        have hlt := L.isChild_lt hp
        have hpm : p ∈ desc D (nodeCount D - 1) := ih (nodeCount D - 1 - p) (by omega) p hlt.2 rfl
        exact L.desc_sub_of_mem (by omega) hpm ((L.mem_desc_iff hlt.2).2 (Or.inr ⟨x, hp, self_mem_desc D x⟩))

end Word

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.WordTree` -/

section

/-!
# The nice tree read off a word (T2)

For a word `D` with `Lay n D`, `ofWord D i` is a well-formed nice tree whose root bag is `bagAt i`, whose nodes
correspond to `desc D i`, and whose `RT.Conn` is the conjunction of the local conditions `Loc` on those nodes.
-/

namespace Lax689794Proofs.Trees

namespace Word

open Lax689794.GraphWords

variable {n : ℕ} {D : List ℕ}

lemma Lay.bag_ofWord (L : Lay n D) : ∀ i, i < nodeCount D → (ofWord D i).bag = bagN n D i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    cases i with
    | zero => simp [ofWord_zero, bagN_zero]
    | succ i =>
      have ih' := ih i (by omega) (by omega)
      rcases L.node hi with ⟨h1, h2, h3⟩ | ⟨hkd, hv, -⟩ | ⟨hkd, hv, -⟩ | ⟨hkd, ho, -⟩
      · rw [ofWord_leaf h1 h2 h3, bagN_succ_leaf h1 h2 h3]; rfl
      · rw [ofWord_intro hkd, bagN_succ_intro hkd hv, NT.bag_intro, ih']
      · rw [ofWord_forget hkd, bagN_succ_forget hkd hv, NT.bag_forget, ih']
      · rw [ofWord_join hkd ho, bagN_succ_join hkd, NT.bag_join, ih']

lemma Lay.mem_vs_ofWord (L : Lay n D) : ∀ i, i < nodeCount D → ∀ u,
    u ∈ (ofWord D i).vs ↔ ∃ j ∈ desc D i, u ∈ bagN n D j := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi u
    cases i with
    | zero => simp [ofWord_zero, desc_zero, bagN_zero]
    | succ i =>
      have ih' := ih i (by omega) (by omega) u
      have hb := L.bag_ofWord (i + 1) hi
      rcases L.node hi with ⟨h1, h2, h3⟩ | ⟨hkd, hv, hn⟩ | ⟨hkd, hv, hn⟩ | ⟨hkd, ho, hbe⟩
      · rw [ofWord_leaf h1 h2 h3] at hb ⊢
        rw [desc_leaf h1 h2 h3]
        simp only [NT.vs_leaf, Finset.notMem_empty, Finset.mem_singleton, exists_eq_left, false_iff]
        rw [← hb]; simp
      · rw [ofWord_intro hkd] at hb ⊢
        rw [desc_intro hkd]
        simp only [NT.vs_intro, Finset.mem_union, ih', hb, Finset.mem_insert, exists_eq_or_imp]
      · rw [ofWord_forget hkd] at hb ⊢
        rw [desc_forget hkd]
        simp only [NT.vs_forget, Finset.mem_union, ih', hb, Finset.mem_insert, exists_eq_or_imp]
      · rw [ofWord_join hkd ho]
        rw [desc_join hkd ho]
        have ih'' := ih (other D (i + 1)) (by omega) (by omega) u
        have hbi := L.bag_ofWord i (by omega)
        simp only [NT.vs_join, Finset.mem_union, ih', ih'', Finset.mem_insert,
          or_and_right, exists_or, exists_eq_left, hbi, ← bagN_succ_join hkd]

lemma Lay.mem_bs_ofWord (L : Lay n D) : ∀ i, i < nodeCount D → ∀ X,
    X ∈ (ofWord D i).bs ↔ ∃ j ∈ desc D i, X = bagN n D j := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi X
    cases i with
    | zero => simp [ofWord_zero, desc_zero, bagN_zero]
    | succ i =>
      have ih' := ih i (by omega) (by omega) X
      have hb := L.bag_ofWord (i + 1) hi
      rcases L.node hi with ⟨h1, h2, h3⟩ | ⟨hkd, hv, hn⟩ | ⟨hkd, hv, hn⟩ | ⟨hkd, ho, hbe⟩
      · rw [ofWord_leaf h1 h2 h3] at hb ⊢
        rw [desc_leaf h1 h2 h3]
        simp only [NT.bs_leaf, List.mem_singleton, Finset.mem_singleton, exists_eq_left]
        rw [← hb]; rfl
      · rw [ofWord_intro hkd] at hb ⊢
        rw [desc_intro hkd]
        simp only [NT.bs_intro, List.mem_cons, ih', hb, Finset.mem_insert, exists_eq_or_imp]
      · rw [ofWord_forget hkd] at hb ⊢
        rw [desc_forget hkd]
        simp only [NT.bs_forget, List.mem_cons, ih', hb, Finset.mem_insert, exists_eq_or_imp]
      · rw [ofWord_join hkd ho]
        rw [desc_join hkd ho]
        have ih'' := ih (other D (i + 1)) (by omega) (by omega) X
        have hbi := L.bag_ofWord i (by omega)
        simp only [NT.bs_join, List.mem_cons, List.mem_append, ih', ih'', Finset.mem_insert,
          Finset.mem_union, or_and_right, exists_or, exists_eq_left, hbi, ← bagN_succ_join hkd]

/-- The local connectedness conditions at node `j`. -/
def Loc (n : ℕ) (D : List ℕ) (j : ℕ) : Prop :=
  (kind D j = 1 → ∀ x ∈ desc D (j - 1), vertex D j ∉ bagN n D x) ∧
  (kind D j = 3 → ∀ x ∈ desc D (j - 1), ∀ y ∈ desc D (other D j), ∀ u,
    u ∈ bagN n D x → u ∈ bagN n D y → u ∈ bagN n D j)

lemma Lay.nconn_ofWord (L : Lay n D) : ∀ i, i < nodeCount D →
    (NT.NConn (ofWord D i) ↔ ∀ j ∈ desc D i, Loc n D j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    cases i with
    | zero =>
      have : Loc n D 0 := by simp [Loc, kind_zero L]
      simp [ofWord_zero, NT.NConn, desc_zero, this]
    | succ i =>
      have ih' := ih i (by omega) (by omega)
      have hv := L.mem_vs_ofWord i (by omega)
      rcases L.node hi with ⟨h1, h2, h3⟩ | ⟨hkd, hv', hn⟩ | ⟨hkd, hv', hn⟩ | ⟨hkd, ho, hbe⟩
      · rw [ofWord_leaf h1 h2 h3, desc_leaf h1 h2 h3]
        simp [NT.NConn, Loc, h1, h3]
      · have hl : Loc n D (i + 1) ↔ ∀ y ∈ desc D i, vertex D (i + 1) ∉ bagN n D y := by
          simp [Loc, hkd]
        rw [ofWord_intro hkd, desc_intro hkd, NT.NConn, Finset.forall_mem_insert, ih', hl, hv]
        simp only [not_exists, not_and]
      · have hl : Loc n D (i + 1) := by simp [Loc, hkd]
        rw [ofWord_forget hkd, desc_forget hkd, NT.NConn, Finset.forall_mem_insert, ih']
        simp [hl]
      · have ih'' := ih (other D (i + 1)) (by omega) (by omega)
        have hv2 := L.mem_vs_ofWord (other D (i + 1)) (by omega)
        have hbi := L.bag_ofWord i (by omega)
        have hl : Loc n D (i + 1) ↔ ∀ x ∈ desc D i, ∀ y ∈ desc D (other D (i + 1)), ∀ u,
            u ∈ bagN n D x → u ∈ bagN n D y → u ∈ bagN n D i := by
          simp [Loc, hkd, bagN_succ_join hkd]
        rw [ofWord_join hkd ho, desc_join hkd ho, NT.NConn, Finset.forall_mem_insert, ih', ih'', hl]
        rw [hbi]
        have hA : (∀ u, u ∈ (ofWord D i).vs → u ∈ (ofWord D (other D (i + 1))).vs → u ∈ bagN n D i) ↔
            (∀ x ∈ desc D i, ∀ y ∈ desc D (other D (i + 1)), ∀ u,
              u ∈ bagN n D x → u ∈ bagN n D y → u ∈ bagN n D i) := by
          constructor
          · intro h x hx y hy u hux huy
            exact h u ((hv u).2 ⟨x, hx, hux⟩) ((hv2 u).2 ⟨y, hy, huy⟩)
          · intro h u hu1 hu2
            obtain ⟨x, hx, hux⟩ := (hv u).1 hu1
            obtain ⟨y, hy, huy⟩ := (hv2 u).1 hu2
            exact h x hx y hy u hux huy
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨hA.1 h1, fun x hx => (Finset.mem_union.1 hx).elim (h2 x) (h3 x)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨hA.2 h1, fun x hx => h2 x (Finset.mem_union_left _ hx),
            fun x hx => h2 x (Finset.mem_union_right _ hx)⟩

end Word

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.WordConn` -/

section

/-!
# Connectedness of occurrence sets in the word tree (T2)

`ConnOn D S`: the set `S` of nodes is nonempty and any two of its members are joined by a chain of tree edges
staying in `S`.  We prove, for a word with `Lay n D`:

* `Lay.loc_of_connOn`: if all the occurrence sets are connected, the local conditions `Loc` hold (a *cut* argument:
  the subtree below a node `c` is left only through `c`);
* `Lay.connOn_of_loc`: conversely, the local conditions give connected occurrence sets (a *gluing* induction).
-/

namespace Lax689794Proofs.Trees

namespace Word

open Lax689794.GraphWords

variable {n : ℕ} {D : List ℕ}

/-- Adjacency of two nodes in the tree. -/
def Adj' (D : List ℕ) (a b : ℕ) : Prop := IsChild D a b ∨ IsChild D b a

lemma Adj'.symm' {a b : ℕ} (h : Adj' D a b) : Adj' D b a := Or.symm h

/-- The tree edges inside `S`. -/
def RelOn (D : List ℕ) (S : Set ℕ) (a b : ℕ) : Prop := a ∈ S ∧ b ∈ S ∧ Adj' D a b

/-- `S` is nonempty and connected by tree edges inside `S`. -/
def ConnOn (D : List ℕ) (S : Set ℕ) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (RelOn D S) x y

/-- The occurrence set of the vertex `v`. -/
def Sv (n : ℕ) (D : List ℕ) (v : ℕ) : Set ℕ := {j | j < nodeCount D ∧ v ∈ bagN n D j}

lemma RelOn.mono {S T : Set ℕ} (h : S ⊆ T) {a b : ℕ} (hab : RelOn D S a b) : RelOn D T a b :=
  ⟨h hab.1, h hab.2.1, hab.2.2⟩

lemma ConnOn.union {A B : Set ℕ} (hA : ConnOn D A) (hB : ConnOn D B) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ B)
    (hxy : Adj' D x y) : ConnOn D (A ∪ B) := by
  have mA : ∀ {a b}, Relation.ReflTransGen (RelOn D A) a b → Relation.ReflTransGen (RelOn D (A ∪ B)) a b :=
    fun h => Relation.ReflTransGen.mono (fun _ _ hab => RelOn.mono Set.subset_union_left hab) _ _ h
  have mB : ∀ {a b}, Relation.ReflTransGen (RelOn D B) a b → Relation.ReflTransGen (RelOn D (A ∪ B)) a b :=
    fun h => Relation.ReflTransGen.mono (fun _ _ hab => RelOn.mono Set.subset_union_right hab) _ _ h
  have step : Relation.ReflTransGen (RelOn D (A ∪ B)) x y :=
    Relation.ReflTransGen.single ⟨Or.inl hx, Or.inr hy, hxy⟩
  have step' : Relation.ReflTransGen (RelOn D (A ∪ B)) y x :=
    Relation.ReflTransGen.single ⟨Or.inr hy, Or.inl hx, hxy.symm'⟩
  refine ⟨⟨x, Or.inl hx⟩, ?_⟩
  rintro p (hp | hp) q (hq | hq)
  · exact mA (hA.2 p hp q hq)
  · exact ((mA (hA.2 p hp x hx)).trans step).trans (mB (hB.2 y hy q hq))
  · exact ((mB (hB.2 p hp y hy)).trans step').trans (mA (hA.2 x hx q hq))
  · exact mB (hB.2 p hp q hq)

lemma ConnOn.singleton (x : ℕ) : ConnOn D {x} := by
  refine ⟨⟨x, rfl⟩, ?_⟩
  rintro p rfl q rfl
  exact Relation.ReflTransGen.refl

lemma ConnOn.insert {A : Set ℕ} (hA : ConnOn D A) {x y : ℕ} (hy : y ∈ A) (hxy : Adj' D x y) :
    ConnOn D (insert x A) := by
  have := (ConnOn.singleton (D := D) x).union hA (Set.mem_singleton x) hy hxy
  rwa [Set.singleton_union] at this

/-! ## the cut argument -/

/-! ## the gluing argument -/

/-- The occurrences of `v` below the node `m`. -/
def Av (n : ℕ) (D : List ℕ) (v m : ℕ) : Set ℕ := {j | j ∈ desc D m ∧ v ∈ bagN n D j}

/-- Empty or connected. -/
def EoC (D : List ℕ) (A : Set ℕ) : Prop := A = ∅ ∨ ConnOn D A

lemma Lay.eoc_unary (_L : Lay n D) {i v : ℕ}
    (hd : desc D (i + 1) = insert (i + 1) (desc D i))
    (hc : IsChild D i (i + 1))
    (hkey : v ∈ bagN n D (i + 1) → v ∈ bagN n D i ∨ ∀ j ∈ desc D i, v ∉ bagN n D j)
    (ih : EoC D (Av n D v i)) : EoC D (Av n D v (i + 1)) := by
  by_cases hv : v ∈ bagN n D (i + 1)
  · rcases hkey hv with hvi | hvi
    · have hA : Av n D v (i + 1) = insert (i + 1) (Av n D v i) := by
        ext j
        simp only [Av, hd, Finset.mem_insert, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | h, hj⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h, hj⟩
        · rintro (rfl | ⟨h, hj⟩)
          · exact ⟨Or.inl rfl, hv⟩
          · exact ⟨Or.inr h, hj⟩
      have hne : i ∈ Av n D v i := ⟨self_mem_desc D i, hvi⟩
      rcases ih with h | h
      · rw [h] at hne; exact absurd hne (Set.notMem_empty _)
      · rw [hA]; exact Or.inr (h.insert hne (Or.inr hc))
    · have hA : Av n D v (i + 1) = {i + 1} := by
        ext j
        simp only [Av, hd, Finset.mem_insert, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | h, hj⟩
          · rfl
          · exact absurd hj (hvi j h)
        · rintro rfl; exact ⟨Or.inl rfl, hv⟩
      rw [hA]; exact Or.inr (ConnOn.singleton _)
  · have hA : Av n D v (i + 1) = Av n D v i := by
      ext j
      simp only [Av, hd, Finset.mem_insert, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | h, hj⟩
        · exact absurd hj hv
        · exact ⟨h, hj⟩
      · rintro ⟨h, hj⟩; exact ⟨Or.inr h, hj⟩
    rw [hA]; exact ih

lemma Lay.eoc_join (_L : Lay n D) {i o v : ℕ}
    (hd : desc D (i + 1) = insert (i + 1) (desc D i ∪ desc D o))
    (hci : IsChild D i (i + 1)) (hco : IsChild D o (i + 1))
    (hbo : bagN n D o = bagN n D i) (hb : bagN n D (i + 1) = bagN n D i)
    (hloc : ∀ x ∈ desc D i, ∀ y ∈ desc D o, ∀ u, u ∈ bagN n D x → u ∈ bagN n D y → u ∈ bagN n D (i + 1))
    (ih1 : EoC D (Av n D v i)) (ih2 : EoC D (Av n D v o)) : EoC D (Av n D v (i + 1)) := by
  by_cases hv : v ∈ bagN n D (i + 1)
  · have hvi : v ∈ bagN n D i := hb ▸ hv
    have hvo : v ∈ bagN n D o := hbo ▸ hvi
    have hA : Av n D v (i + 1) = insert (i + 1) (Av n D v i) ∪ Av n D v o := by
      ext j
      simp only [Av, hd, Finset.mem_insert, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | h | h, hj⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨h, hj⟩)
        · exact Or.inr ⟨h, hj⟩
      · rintro ((rfl | ⟨h, hj⟩) | ⟨h, hj⟩)
        · exact ⟨Or.inl rfl, hv⟩
        · exact ⟨Or.inr (Or.inl h), hj⟩
        · exact ⟨Or.inr (Or.inr h), hj⟩
    have hAi : i ∈ Av n D v i := ⟨self_mem_desc D i, hvi⟩
    have hAo : o ∈ Av n D v o := ⟨self_mem_desc D o, hvo⟩
    have c1 : ConnOn D (Av n D v i) := ih1.resolve_left (fun h => by rw [h] at hAi; exact hAi)
    have c2 : ConnOn D (Av n D v o) := ih2.resolve_left (fun h => by rw [h] at hAo; exact hAo)
    have c3 := c1.insert hAi (Or.inr hci)
    rw [hA]
    exact Or.inr (c3.union c2 (Set.mem_insert _ _) hAo (Or.inr hco))
  · have hA : Av n D v (i + 1) = Av n D v i ∪ Av n D v o := by
      ext j
      simp only [Av, hd, Finset.mem_insert, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨rfl | h | h, hj⟩
        · exact absurd hj hv
        · exact Or.inl ⟨h, hj⟩
        · exact Or.inr ⟨h, hj⟩
      · rintro (⟨h, hj⟩ | ⟨h, hj⟩)
        · exact ⟨Or.inr (Or.inl h), hj⟩
        · exact ⟨Or.inr (Or.inr h), hj⟩
    have hor : Av n D v i = ∅ ∨ Av n D v o = ∅ := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨x, hx, hux⟩, ⟨y, hy, huy⟩⟩ := hcon
      exact hv (hloc x hx y hy v hux huy)
    rw [hA]
    rcases hor with h | h
    · rw [h, Set.empty_union]; exact ih2
    · rw [h, Set.union_empty]; exact ih1

/-- Local conditions give connected occurrence sets. -/
lemma Lay.eoc_of_loc (L : Lay n D) (hloc : ∀ j, j < nodeCount D → Loc n D j) (v : ℕ) :
    ∀ i, i < nodeCount D → EoC D (Av n D v i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    cases i with
    | zero =>
      by_cases hv : v ∈ bagN n D 0
      · right
        have : Av n D v 0 = {0} := by
          ext j; simp only [Av, desc_zero, Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · exact fun h => h.1
          · rintro rfl; exact ⟨rfl, hv⟩
        rw [this]; exact ConnOn.singleton _
      · left
        ext j; simp only [Av, desc_zero, Finset.mem_singleton, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        rintro rfl; exact hv
    | succ i =>
      have ih' := ih i (by omega) (by omega)
      have hl := hloc (i + 1) hi
      rcases L.node hi with ⟨h1, h2, h3⟩ | ⟨hkd, hv, hn⟩ | ⟨hkd, hv, hn⟩ | ⟨hkd, ho, hbe⟩
      · left
        ext j
        simp only [Av, desc_leaf h1 h2 h3, Finset.mem_singleton, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl; rw [bagN_succ_leaf h1 h2 h3]; simp
      · refine L.eoc_unary (desc_intro hkd) ((L.isChild_succ_unary (Or.inl hkd) hi).2 rfl) ?_ ih'
        intro hvm
        rw [bagN_succ_intro hkd hv] at hvm
        rcases Finset.mem_insert.1 hvm with rfl | h
        · right
          have := hl.1 hkd
          simpa using this
        · exact Or.inl h
      · refine L.eoc_unary (desc_forget hkd) ((L.isChild_succ_unary (Or.inr hkd) hi).2 rfl) ?_ ih'
        intro hvm
        rw [bagN_succ_forget hkd hv] at hvm
        exact Or.inl (Finset.mem_of_mem_erase hvm)
      · refine L.eoc_join (desc_join hkd ho) ((L.isChild_succ_join hkd hi).2 (Or.inl rfl))
          ((L.isChild_succ_join hkd hi).2 (Or.inr rfl)) hbe (bagN_succ_join hkd) ?_ ih'
          (ih _ (by omega) (by omega))
        intro x hx y hy u hux huy
        exact (hl.2 hkd) x (by simpa using hx) y hy u hux huy

/-- Connected occurrence sets, given the local conditions and that the vertex occurs. -/
lemma Lay.connOn_of_loc (L : Lay n D) (hloc : ∀ j, j < nodeCount D → Loc n D j) {v : ℕ}
    (hocc : ∃ j, j < nodeCount D ∧ v ∈ bagN n D j) : ConnOn D (Sv n D v) := by
  have hS : Sv n D v = Av n D v (nodeCount D - 1) := by
    ext j
    simp only [Sv, Av, Set.mem_ofPred_eq, L.desc_full, Finset.mem_range]
  rw [hS]
  rcases L.eoc_of_loc hloc v (nodeCount D - 1) (by have := L.nonempty; omega) with h | h
  · obtain ⟨j, hj, hvj⟩ := hocc
    have : j ∈ Av n D v (nodeCount D - 1) := by
      rw [← hS]; exact ⟨hj, hvj⟩
    rw [h] at this; exact absurd this (Set.notMem_empty _)
  · exact h

end Word

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.WordGraph` -/

section

/-!
# The word tree as a `SimpleGraph` (T2)

* `Lay.isTree`: `treeGraph D` is a tree (each node but the last has one parent, which is later; count the edges);
* `Lay.connected_iff`: connectedness of an induced subgraph of `treeGraph D` is `ConnOn`.
-/

namespace Lax689794Proofs.Trees

namespace Word

open Lax689794.GraphWords

variable {n : ℕ} {D : List ℕ}

lemma treeGraph_adj (a b : Fin (nodeCount D)) :
    (treeGraph D).Adj a b ↔ a ≠ b ∧ Adj' D a.val b.val := Iff.rfl

/-- Every node reaches the last one. -/
lemma Lay.reachable_last (L : Lay n D) (x : Fin (nodeCount D)) :
    (treeGraph D).Reachable x ⟨nodeCount D - 1, by have := L.nonempty; omega⟩ := by
  have hN := L.nonempty
  obtain ⟨x, hx⟩ := x
  obtain ⟨k, hk⟩ : ∃ k, nodeCount D - 1 - x = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hxl : x = nodeCount D - 1
    · subst hxl; exact SimpleGraph.Reachable.refl _
    · have hx1 : x + 1 < nodeCount D := by omega
      obtain ⟨p, hp, -⟩ := L.parent x hx1
      have hlt := L.isChild_lt hp
      have hr := ih (nodeCount D - 1 - p) (by omega) p hlt.2 rfl
      have hadj : (treeGraph D).Adj ⟨x, hx⟩ ⟨p, hlt.2⟩ :=
        ⟨fun h => by have := Fin.mk.inj h; omega, Or.inl hp⟩
      exact hadj.reachable.trans hr

lemma Lay.isTree (L : Lay n D) : (treeGraph D).IsTree := by
  classical
  have hN := L.nonempty
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hconn : (treeGraph D).Connected := by
    have : Nonempty (Fin (nodeCount D)) := ⟨⟨0, hN⟩⟩
    exact SimpleGraph.Connected.mk (fun x y => (L.reachable_last x).trans (L.reachable_last y).symm)
  refine ⟨hconn, le_antisymm ?_ ?_⟩
  · -- at most `N - 1` edges: every edge is `{c, parent c}`
    have hpar : ∀ c : Fin (nodeCount D - 1), ∃ p : Fin (nodeCount D), IsChild D c.val p.val := by
      intro c
      obtain ⟨p, hp, -⟩ := L.parent c.val (by omega)
      exact ⟨⟨p, (L.isChild_lt hp).2⟩, hp⟩
    choose par hpar using hpar
    have hsub : (treeGraph D).edgeSet ⊆
        (fun c : Fin (nodeCount D - 1) => s(((⟨c.val, by omega⟩ : Fin (nodeCount D))), par c)) '' Set.univ := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        obtain ⟨-, h | h⟩ := he
        · have hlt := L.isChild_lt h
          refine ⟨⟨a.val, by omega⟩, Set.mem_univ _, ?_⟩
          have := L.parent_unique (hpar ⟨a.val, by omega⟩) h
          have hb : par ⟨a.val, by omega⟩ = b := Fin.ext this
          simp [hb]
        · have hlt := L.isChild_lt h
          refine ⟨⟨b.val, by omega⟩, Set.mem_univ _, ?_⟩
          have := L.parent_unique (hpar ⟨b.val, by omega⟩) h
          have hb : par ⟨b.val, by omega⟩ = a := Fin.ext this
          simp [hb, Sym2.eq_swap]
    have h1 : Set.ncard (treeGraph D).edgeSet ≤ nodeCount D - 1 := by
      calc Set.ncard (treeGraph D).edgeSet
          ≤ Set.ncard ((fun c : Fin (nodeCount D - 1) =>
              s(((⟨c.val, by omega⟩ : Fin (nodeCount D))), par c)) '' Set.univ) :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Set.ncard (Set.univ : Set (Fin (nodeCount D - 1))) := Set.ncard_image_le (Set.toFinite _)
        _ = nodeCount D - 1 := by simp
    have : Nat.card (treeGraph D).edgeSet = Set.ncard (treeGraph D).edgeSet := rfl
    rw [this, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  · have := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card (α := Fin (nodeCount D)), Fintype.card_fin] at this
    simpa using this

lemma mem_bagN_fin {D : List ℕ} {i : ℕ} (v : Fin n) : v.val ∈ bagN n D i ↔ v ∈ bagAt n D i := by
  rw [mem_bagN]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.2, h⟩⟩

lemma Lay.connected_iff (L : Lay n D) (S : Set ℕ) (hS : ∀ j ∈ S, j < nodeCount D) :
    ((treeGraph D).induce {i : Fin (nodeCount D) | i.val ∈ S}).Connected ↔ ConnOn D S := by
  constructor
  · intro h
    refine ⟨?_, fun x hx y hy => ?_⟩
    · obtain ⟨⟨i, hi⟩⟩ := h.nonempty
      exact ⟨i.val, hi⟩
    · have hr := h.preconnected ⟨⟨x, hS x hx⟩, hx⟩ ⟨⟨y, hS y hy⟩, hy⟩
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      exact Relation.ReflTransGen.lift (fun a : {i : Fin (nodeCount D) // i.val ∈ S} => a.1.val)
        (fun a b hab => ⟨a.2, b.2, ((treeGraph_adj a.1 b.1).1 hab).2⟩) _ _ hr
  · rintro ⟨⟨x0, hx0⟩, hc⟩
    have : Nonempty ↥{i : Fin (nodeCount D) | i.val ∈ S} := ⟨⟨⟨x0, hS x0 hx0⟩, hx0⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨⟨x, hxN⟩, hxS⟩ ⟨⟨y, hyN⟩, hyS⟩
    have hpath := hc x hxS y hyS
    have key : ∀ b, Relation.ReflTransGen (RelOn D S) x b →
        ∃ hb : b ∈ S, (SimpleGraph.induce {i : Fin (nodeCount D) | i.val ∈ S} (treeGraph D)).Reachable
          ⟨⟨x, hxN⟩, hxS⟩ ⟨⟨b, hS b hb⟩, hb⟩ := by
      intro b hb
      induction hb with
      | refl => exact ⟨hxS, SimpleGraph.Reachable.refl _⟩
      | tail hab hbc ih =>
        rename_i b c
        obtain ⟨hb, hreach⟩ := ih
        have hne : (⟨b, hS b hb⟩ : Fin (nodeCount D)) ≠ ⟨c, hS c hbc.2.1⟩ := by
          intro h
          have := Fin.mk.inj h
          rcases hbc.2.2 with h' | h' <;> have := (L.isChild_lt h').1 <;> omega
        have hadj : (SimpleGraph.induce {i : Fin (nodeCount D) | i.val ∈ S} (treeGraph D)).Adj
            ⟨⟨b, hS b hb⟩, hb⟩ ⟨⟨c, hS c hbc.2.1⟩, hbc.2.1⟩ := ⟨hne, hbc.2.2⟩
        exact ⟨hbc.2.1, hreach.trans hadj.reachable⟩
    exact (key y hpath).2

lemma Lay.connected_bagAt_iff (L : Lay n D) (v : Fin n) :
    ((treeGraph D).induce {i : Fin (nodeCount D) | v ∈ bagAt n D i}).Connected ↔
      ConnOn D (Sv n D v.val) := by
  have hset : {i : Fin (nodeCount D) | v ∈ bagAt n D i} =
      {i : Fin (nodeCount D) | i.val ∈ Sv n D v.val} := by
    ext i
    simp [Sv, mem_bagN_fin]
  rw [hset]
  exact L.connected_iff _ (fun j hj => hj.1)

end Word

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.WordBridge` -/

section

/-!
# `NiceDecomposition` of a word in arbitrary layout ↔ `IsNiceTD` of the tree it reads (T2)

For a word with `Lay n D` (this is the layout half of `NiceDecomposition`), the remaining fields of
`NiceDecomposition G w D` hold iff `ofWord D (N - 1)` is a nice tree decomposition of `G` of width `≤ w`.
-/

namespace Lax689794Proofs.Trees

namespace Word

open Lax689794.GraphWords

variable {n : ℕ} {D : List ℕ}

/-- Vertices of the tree are the vertices of the bags. -/
lemma Lay.mem_vs_iff (L : Lay n D) (u : ℕ) :
    u ∈ (ofWord D (nodeCount D - 1)).vs ↔ ∃ j, j < nodeCount D ∧ u ∈ bagN n D j := by
  have hN := L.nonempty
  rw [L.mem_vs_ofWord _ (by omega), L.desc_full]
  simp only [Finset.mem_range]

/-- The bags of the tree are the bags `bagN` of the nodes. -/
lemma Lay.mem_bs_iff (L : Lay n D) (X : Finset ℕ) :
    X ∈ (ofWord D (nodeCount D - 1)).bs ↔ ∃ j, j < nodeCount D ∧ X = bagN n D j := by
  have hN := L.nonempty
  rw [L.mem_bs_ofWord _ (by omega), L.desc_full]
  simp only [Finset.mem_range]

lemma card_bagN (n : ℕ) (D : List ℕ) (i : ℕ) : (bagN n D i).card = (bagAt n D i).card := by
  simp [bagN]

/-- **A word with the layout conditions whose tree is a nice tree decomposition is a `NiceDecomposition`.** -/
theorem Lay.niceDecomposition_of_isNiceTD (L : Lay n D) {G : SimpleGraph (Fin n)} {w : ℕ}
    (h : (ofWord D (nodeCount D - 1)).IsNiceTD (liftGraph G) (Finset.range n) w) :
    NiceDecomposition G w D := by
  have hN := L.nonempty
  obtain ⟨hwf, hTD, hwd⟩ := h
  have hverts : (ofWord D (nodeCount D - 1)).vs = Finset.range n := hTD.verts_eq
  have hcov : ∀ v : Fin n, ∃ i, i < nodeCount D ∧ v ∈ bagAt n D i := by
    intro v
    have : v.val ∈ (ofWord D (nodeCount D - 1)).vs := by rw [hverts]; exact Finset.mem_range.2 v.2
    obtain ⟨j, hj, hv⟩ := (L.mem_vs_iff _).1 this
    exact ⟨j, hj, (mem_bagN_fin v).1 hv⟩
  have hloc : ∀ j, j < nodeCount D → Loc n D j := by
    have hn := (NT.conn_toRT_iff hwf).1 hTD.conn
    rw [L.nconn_ofWord _ (by omega), L.desc_full] at hn
    exact fun j hj => hn j (Finset.mem_range.2 hj)
  refine ⟨L.length_eq, L.nonempty, L.shape, L.parent, L.isTree, hcov, ?_, ?_, ?_⟩
  · intro u v huv
    have hadj : (liftGraph (n := n) G).Adj u.val v.val :=
      ⟨fun h => G.ne_of_adj huv (Fin.ext h), u, v, huv, rfl, rfl⟩
    obtain ⟨X, hX, hu, hv⟩ := hTD.edges u.val v.val hadj (Finset.mem_range.2 u.2) (Finset.mem_range.2 v.2)
    obtain ⟨j, hj, rfl⟩ := (L.mem_bs_iff X).1 hX
    exact ⟨j, hj, (mem_bagN_fin u).1 hu, (mem_bagN_fin v).1 hv⟩
  · intro v
    obtain ⟨j, hj, hvj⟩ := hcov v
    exact (L.connected_bagAt_iff v).2
      (L.connOn_of_loc hloc ⟨j, hj, (mem_bagN_fin v).2 hvj⟩)
  · intro i hi
    have := hwd (bagN n D i) ((L.mem_bs_iff _).2 ⟨i, hi, rfl⟩)
    rwa [card_bagN] at this

end Word

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.EncodeReads` -/

section

/-!
# The canonical word `NT.encode` (T2)

`Reads D b t`: the records of `D` from node `b` on are `NT.recs b t`.  `NT.encode t` reads `t` at `0`.
-/

namespace Lax689794Proofs.Trees

namespace Word

open Lax689794.GraphWords

/-- The record of node `i`. -/
def recAt (D : List ℕ) (i : ℕ) : ℕ × ℕ × ℕ := (kind D i, vertex D i, other D i)

/-- The records of `D` from node `b` on are those of `t`. -/
def Reads (D : List ℕ) (b : ℕ) (t : NT) : Prop :=
  ∀ j, j < t.size → recAt D (b + j) = (NT.recs b t).getD j (0, 0, 0)

lemma length_recs (t : NT) : ∀ b, (NT.recs b t).length = t.size := by
  induction t with
  | leaf => intro b; simp [NT.recs, NT.size]
  | intro v c ih => intro b; simp [NT.recs, NT.size, ih]
  | forget v c ih => intro b; simp [NT.recs, NT.size, ih]
  | join x y ihx ihy => intro b; simp [NT.recs, NT.size, ihx, ihy]; omega

lemma recs_join (b : ℕ) (x y : NT) :
    NT.recs b (NT.join x y) = NT.recs b y ++ NT.recs (b + y.size) x ++ [(3, 0, b + y.size - 1)] := by
  simp only [NT.recs, length_recs]

lemma size_pos (t : NT) : 0 < t.size := by
  cases t <;> simp [NT.size]

lemma Reads.leaf {D : List ℕ} {b : ℕ} (h : Reads D b NT.leaf) : recAt D b = (0, 0, 0) := by
  simpa [NT.recs, NT.size] using h 0 (by simp [NT.size])

lemma Reads.intro {D : List ℕ} {b v : ℕ} {c : NT} (h : Reads D b (NT.intro v c)) :
    Reads D b c ∧ recAt D (b + c.size) = (1, v, 0) := by
  constructor
  · intro j hj
    have := h j (by simp [NT.size]; omega)
    rw [this]
    simp only [NT.recs]
    rw [List.getD_append _ _ _ _ (by rw [length_recs]; exact hj)]
  · have := h c.size (by simp [NT.size])
    rw [this]
    simp only [NT.recs]
    rw [List.getD_append_right _ _ _ _ (by rw [length_recs])]
    simp [length_recs]

lemma Reads.forget {D : List ℕ} {b v : ℕ} {c : NT} (h : Reads D b (NT.forget v c)) :
    Reads D b c ∧ recAt D (b + c.size) = (2, v, 0) := by
  constructor
  · intro j hj
    have := h j (by simp [NT.size]; omega)
    rw [this]
    simp only [NT.recs]
    rw [List.getD_append _ _ _ _ (by rw [length_recs]; exact hj)]
  · have := h c.size (by simp [NT.size])
    rw [this]
    simp only [NT.recs]
    rw [List.getD_append_right _ _ _ _ (by rw [length_recs])]
    simp [length_recs]

lemma Reads.join {D : List ℕ} {b : ℕ} {x y : NT} (h : Reads D b (NT.join x y)) :
    Reads D b y ∧ Reads D (b + y.size) x ∧
      recAt D (b + y.size + x.size) = (3, 0, b + y.size - 1) := by
  have hx := size_pos x
  have hy := size_pos y
  have hly := length_recs y b
  have hlx := length_recs x (b + y.size)
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have := h j (by simp [NT.size]; omega)
    rw [this, recs_join, List.append_assoc, List.getD_append _ _ _ _ (by omega)]
  · intro j hj
    have := h (y.size + j) (by simp [NT.size]; omega)
    rw [← Nat.add_assoc] at this
    rw [this, recs_join, List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega)]
    congr 2
    omega
  · have := h (y.size + x.size) (by simp [NT.size]; omega)
    rw [← Nat.add_assoc] at this
    rw [this, recs_join, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    have : y.size + x.size - (NT.recs b y).length - (NT.recs (b + y.size) x).length = 0 := by omega
    rw [this]; rfl

lemma flat_get (rs : List (ℕ × ℕ × ℕ)) : ∀ i, i < rs.length →
    (rs.flatMap (fun r => [r.1, r.2.1, r.2.2])).getD (3 * i) 0 = (rs.getD i (0, 0, 0)).1 ∧
    (rs.flatMap (fun r => [r.1, r.2.1, r.2.2])).getD (3 * i + 1) 0 = (rs.getD i (0, 0, 0)).2.1 ∧
    (rs.flatMap (fun r => [r.1, r.2.1, r.2.2])).getD (3 * i + 2) 0 = (rs.getD i (0, 0, 0)).2.2 := by
  induction rs with
  | nil => intro i hi; simp at hi
  | cons r rs ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      have e0 : 3 * (i + 1) = (3 * i) + 1 + 1 + 1 := by omega
      simp only [List.flatMap_cons, e0, List.cons_append, List.nil_append,
        Nat.add_assoc, List.getD_eq_getElem?_getD] at this ⊢
      simpa [Nat.add_assoc] using this

lemma nodeCount_encode (t : NT) : nodeCount t.encode = t.size := by
  simp [nodeCount, NT.encode, length_recs]

lemma length_encode (t : NT) : t.encode.length = 1 + 3 * t.size := by
  simp [NT.encode, length_recs]; omega

lemma reads_encode (t : NT) : Reads t.encode 0 t := by
  intro j hj
  have hlen : j < (NT.recs 0 t).length := by rw [length_recs]; exact hj
  obtain ⟨h0, h1, h2⟩ := flat_get (NT.recs 0 t) j hlen
  simp only [recAt, kind, vertex, other, NT.encode, Nat.zero_add]
  have e1 : 1 + 3 * j = 3 * j + 1 := by omega
  have e2 : 2 + 3 * j = 3 * j + 1 + 1 := by omega
  have e3 : 3 + 3 * j = 3 * j + 1 + 1 + 1 := by omega
  rw [e1, e2, e3]
  simp only [List.getD_cons_succ]
  rw [h0, h1, h2]

end Word

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Trees.Bridge2` -/

section

/-!
# Bridge 2: nice trees and `GraphWords.NiceDecomposition` (T2)
-/

namespace Lax689794Proofs.Trees

namespace Word

open Lax689794.GraphWords

variable {n : ℕ} {D : List ℕ}

lemma recAt_eq {D : List ℕ} {i k v o : ℕ} (h : recAt D i = (k, v, o)) :
    kind D i = k ∧ vertex D i = v ∧ other D i = o := by
  simp only [recAt, Prod.mk.injEq] at h; exact h

/-- The bag at the root of the block of `t` is the bag of `t`. -/
lemma bagN_root {n : ℕ} {D : List ℕ} : ∀ (t : NT) (b : ℕ), Reads D b t → t.Wf →
    (∀ u ∈ t.vs, u < n) → bagN n D (b + t.size - 1) = t.bag := by
  intro t
  induction t with
  | leaf =>
    intro b h _ _
    obtain ⟨hk, -, -⟩ := recAt_eq h.leaf
    simp only [NT.size, NT.bag_leaf]
    cases b with
    | zero => simp [bagN_zero]
    | succ b =>
      have : b + 1 + 1 - 1 = b + 1 := by omega
      rw [this]
      exact bagN_succ_leaf (by omega) (by omega) (by omega)
  | intro v c ih =>
    intro b h hw hlt
    obtain ⟨hc, hrec⟩ := h.intro
    obtain ⟨i, hi⟩ : ∃ i, b + c.size = i + 1 := ⟨b + c.size - 1, by have := size_pos c; omega⟩
    rw [hi] at hrec
    obtain ⟨hk, hv, -⟩ := recAt_eq hrec
    have hvn : v < n := hlt v (by simp [NT.vs_intro])
    have hcl : ∀ u ∈ c.vs, u < n := fun u hu => hlt u (by simp [NT.vs_intro, hu])
    have := ih b hc hw.2 hcl
    have hidx : b + (NT.intro v c).size - 1 = i + 1 := by simp [NT.size]; omega
    have hi' : b + c.size - 1 = i := by omega
    rw [hi'] at this
    rw [hidx, bagN_succ_intro hk (hv ▸ hvn), this, hv, NT.bag_intro]
  | forget v c ih =>
    intro b h hw hlt
    obtain ⟨hc, hrec⟩ := h.forget
    obtain ⟨i, hi⟩ : ∃ i, b + c.size = i + 1 := ⟨b + c.size - 1, by have := size_pos c; omega⟩
    rw [hi] at hrec
    obtain ⟨hk, hv, -⟩ := recAt_eq hrec
    have hvn : v < n := hlt v (by
      have := hw.1
      have := NT.bag_subset_vs c this
      simp [NT.vs_forget, this])
    have hcl : ∀ u ∈ c.vs, u < n := fun u hu => hlt u (by simp [NT.vs_forget, hu])
    have := ih b hc hw.2 hcl
    have hidx : b + (NT.forget v c).size - 1 = i + 1 := by simp [NT.size]; omega
    have hi' : b + c.size - 1 = i := by omega
    rw [hi'] at this
    rw [hidx, bagN_succ_forget hk (hv ▸ hvn), this, hv, NT.bag_forget]
  | join x y ihx ihy =>
    intro b h hw hlt
    obtain ⟨hy, hx, hrec⟩ := h.join
    have hxs := size_pos x
    have hys := size_pos y
    obtain ⟨i, hi⟩ : ∃ i, b + y.size + x.size = i + 1 := ⟨b + y.size + x.size - 1, by omega⟩
    rw [hi] at hrec
    obtain ⟨hk, -, -⟩ := recAt_eq hrec
    have hxl : ∀ u ∈ x.vs, u < n := fun u hu => hlt u (by simp [NT.vs_join, hu])
    have := ihx (b + y.size) hx hw.2.1 hxl
    have hidx : b + (NT.join x y).size - 1 = i + 1 := by simp [NT.size]; omega
    have hi' : b + y.size + x.size - 1 = i := by omega
    rw [hi'] at this
    rw [hidx, bagN_succ_join hk, this, NT.bag_join]

/-- The shape condition at node `i` (as in `NiceDecomposition.shape`). -/
abbrev ShapeAt (n : ℕ) (D : List ℕ) (i : ℕ) : Prop :=
  kind D i = 0 ∨
  (0 < i ∧ kind D i = 1 ∧ vertex D i < n ∧
    ∀ h : vertex D i < n, (⟨vertex D i, h⟩ : Fin n) ∉ bagAt n D (i - 1)) ∨
  (0 < i ∧ kind D i = 2 ∧ vertex D i < n ∧
    ∀ h : vertex D i < n, (⟨vertex D i, h⟩ : Fin n) ∈ bagAt n D (i - 1)) ∨
  (0 < i ∧ kind D i = 3 ∧ other D i + 1 < i ∧
    bagAt n D (other D i) = bagAt n D (i - 1))

lemma fin_mem_bagAt {D : List ℕ} {i u : ℕ} (h : u < n) :
    (⟨u, h⟩ : Fin n) ∈ bagAt n D i ↔ u ∈ bagN n D i := (mem_bagN_fin (⟨u, h⟩ : Fin n)).symm

lemma bagAt_eq_of_bagN_eq {D : List ℕ} {i j : ℕ} (h : bagN n D i = bagN n D j) :
    bagAt n D i = bagAt n D j :=
  Finset.map_injective Fin.valEmbedding h

lemma shape_of_reads {n : ℕ} {D : List ℕ} : ∀ (t : NT) (b : ℕ), Reads D b t → t.Wf →
    (∀ u ∈ t.vs, u < n) → ∀ j, b ≤ j → j < b + t.size → ShapeAt n D j := by
  intro t
  induction t with
  | leaf =>
    intro b h _ _ j hj1 hj2
    have hjb : j = b := by simp [NT.size] at hj2; omega
    subst hjb
    exact Or.inl (recAt_eq h.leaf).1
  | intro v c ih =>
    intro b h hw hlt j hj1 hj2
    obtain ⟨hc, hrec⟩ := h.intro
    have hcl : ∀ u ∈ c.vs, u < n := fun u hu => hlt u (by simp [NT.vs_intro, hu])
    simp only [NT.size] at hj2
    by_cases hjc : j < b + c.size
    · exact ih b hc hw.2 hcl j hj1 hjc
    · have hjeq : j = b + c.size := by omega
      subst hjeq
      obtain ⟨hk, hv, -⟩ := recAt_eq hrec
      have hvn : v < n := hlt v (by simp [NT.vs_intro])
      have hroot := bagN_root c b hc hw.2 hcl
      right; left
      refine ⟨by have := size_pos c; omega, hk, hv ▸ hvn, fun h hmem => ?_⟩
      rw [fin_mem_bagAt h, hv] at hmem
      rw [hroot] at hmem
      exact hw.1 hmem
  | forget v c ih =>
    intro b h hw hlt j hj1 hj2
    obtain ⟨hc, hrec⟩ := h.forget
    have hcl : ∀ u ∈ c.vs, u < n := fun u hu => hlt u (by simp [NT.vs_forget, hu])
    simp only [NT.size] at hj2
    by_cases hjc : j < b + c.size
    · exact ih b hc hw.2 hcl j hj1 hjc
    · have hjeq : j = b + c.size := by omega
      subst hjeq
      obtain ⟨hk, hv, -⟩ := recAt_eq hrec
      have hvn : v < n := hcl v (NT.bag_subset_vs c hw.1)
      have hroot := bagN_root c b hc hw.2 hcl
      right; right; left
      refine ⟨by have := size_pos c; omega, hk, hv ▸ hvn, fun h => ?_⟩
      rw [fin_mem_bagAt h, hv, hroot]
      exact hw.1
  | join x y ihx ihy =>
    intro b h hw hlt j hj1 hj2
    obtain ⟨hy, hx, hrec⟩ := h.join
    have hxs := size_pos x
    have hys := size_pos y
    have hxl : ∀ u ∈ x.vs, u < n := fun u hu => hlt u (by simp [NT.vs_join, hu])
    have hyl : ∀ u ∈ y.vs, u < n := fun u hu => hlt u (by simp [NT.vs_join, hu])
    simp only [NT.size] at hj2
    by_cases hjy : j < b + y.size
    · exact ihy b hy hw.2.2 hyl j hj1 hjy
    · by_cases hjx : j < b + y.size + x.size
      · exact ihx (b + y.size) hx hw.2.1 hxl j (by omega) hjx
      · have hjeq : j = b + y.size + x.size := by omega
        subst hjeq
        obtain ⟨hk, -, ho⟩ := recAt_eq hrec
        have hrx := bagN_root x (b + y.size) hx hw.2.1 hxl
        have hry := bagN_root y b hy hw.2.2 hyl
        right; right; right
        refine ⟨by omega, hk, by omega, ?_⟩
        apply bagAt_eq_of_bagN_eq
        rw [ho, hry, show b + y.size + x.size - 1 = (b + y.size) + x.size - 1 by omega, hrx]
        exact hw.1.symm

/-! ### parents in the canonical layout -/

/-- The parent relation of the block of `t` placed at `b` (child, parent). -/
def PC : ℕ → NT → ℕ → ℕ → Prop
  | _, NT.leaf, _, _ => False
  | b, NT.intro _ c, x, p => PC b c x p ∨ (p = b + c.size ∧ x + 1 = p)
  | b, NT.forget _ c, x, p => PC b c x p ∨ (p = b + c.size ∧ x + 1 = p)
  | b, NT.join x y, c, p => PC b y c p ∨ PC (b + y.size) x c p ∨
      (p = b + y.size + x.size ∧ (c + 1 = p ∨ c = b + y.size - 1))

lemma PC_bounds : ∀ (t : NT) (b c p : ℕ), PC b t c p → b ≤ c ∧ c < p ∧ p < b + t.size := by
  intro t
  induction t with
  | leaf => intro b c p h; exact h.elim
  | intro v c' ih =>
    intro b c p h
    have := size_pos c'
    simp only [PC] at h
    simp only [NT.size]
    rcases h with h | ⟨h1, h2⟩
    · have := ih b c p h; omega
    · omega
  | forget v c' ih =>
    intro b c p h
    have := size_pos c'
    simp only [PC] at h
    simp only [NT.size]
    rcases h with h | ⟨h1, h2⟩
    · have := ih b c p h; omega
    · omega
  | join x y ihx ihy =>
    intro b c p h
    have := size_pos x
    have := size_pos y
    simp only [PC] at h
    simp only [NT.size]
    rcases h with h | h | ⟨h1, h2 | h2⟩
    · have := ihy b c p h; omega
    · have := ihx (b + y.size) c p h; omega
    · omega
    · omega

lemma PC_existsUnique : ∀ (t : NT) (b c : ℕ), b ≤ c → c + 1 < b + t.size → ∃! p, PC b t c p := by
  intro t
  induction t with
  | leaf => intro b c h1 h2; simp [NT.size] at h2; omega
  | intro v c' ih =>
    intro b c h1 h2
    have := size_pos c'
    simp only [NT.size] at h2
    by_cases hc : c + 1 < b + c'.size
    · obtain ⟨p, hp, hu⟩ := ih b c h1 hc
      refine ⟨p, Or.inl hp, fun q hq => ?_⟩
      rcases hq with hq | ⟨hq1, hq2⟩
      · exact hu q hq
      · omega
    · refine ⟨b + c'.size, Or.inr ⟨rfl, by omega⟩, fun q hq => ?_⟩
      rcases hq with hq | ⟨hq1, -⟩
      · have := PC_bounds c' b c q hq; omega
      · exact hq1
  | forget v c' ih =>
    intro b c h1 h2
    have := size_pos c'
    simp only [NT.size] at h2
    by_cases hc : c + 1 < b + c'.size
    · obtain ⟨p, hp, hu⟩ := ih b c h1 hc
      refine ⟨p, Or.inl hp, fun q hq => ?_⟩
      rcases hq with hq | ⟨hq1, hq2⟩
      · exact hu q hq
      · omega
    · refine ⟨b + c'.size, Or.inr ⟨rfl, by omega⟩, fun q hq => ?_⟩
      rcases hq with hq | ⟨hq1, -⟩
      · have := PC_bounds c' b c q hq; omega
      · exact hq1
  | join x y ihx ihy =>
    intro b c h1 h2
    have hxs := size_pos x
    have hys := size_pos y
    simp only [NT.size] at h2
    by_cases hcy : c + 1 < b + y.size
    · obtain ⟨p, hp, hu⟩ := ihy b c h1 hcy
      refine ⟨p, Or.inl hp, fun q hq => ?_⟩
      rcases hq with hq | hq | ⟨hq1, hq2 | hq2⟩
      · exact hu q hq
      · have := PC_bounds x (b + y.size) c q hq; omega
      · omega
      · omega
    · by_cases hcx : c + 1 < b + y.size + x.size
      · by_cases hcy' : c + 1 = b + y.size
        · refine ⟨b + y.size + x.size, Or.inr (Or.inr ⟨rfl, Or.inr (by omega)⟩), fun q hq => ?_⟩
          rcases hq with hq | hq | ⟨hq1, -⟩
          · have := PC_bounds y b c q hq; omega
          · have := PC_bounds x (b + y.size) c q hq; omega
          · exact hq1
        · obtain ⟨p, hp, hu⟩ := ihx (b + y.size) c (by omega) (by omega)
          refine ⟨p, Or.inr (Or.inl hp), fun q hq => ?_⟩
          rcases hq with hq | hq | ⟨hq1, hq2 | hq2⟩
          · have := PC_bounds y b c q hq; omega
          · exact hu q hq
          · omega
          · omega
      · refine ⟨b + y.size + x.size, Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩), fun q hq => ?_⟩
        rcases hq with hq | hq | ⟨hq1, -⟩
        · have := PC_bounds y b c q hq; omega
        · have := PC_bounds x (b + y.size) c q hq; omega
        · exact hq1

lemma isChild_iff_PC {D : List ℕ} : ∀ (t : NT) (b : ℕ), Reads D b t → b + t.size ≤ nodeCount D →
    ∀ c p, b ≤ p → p < b + t.size → (IsChild D c p ↔ PC b t c p) := by
  intro t
  induction t with
  | leaf =>
    intro b h hN c p hp1 hp2
    have hpb : p = b := by simp [NT.size] at hp2; omega
    subst hpb
    obtain ⟨hk, -, -⟩ := recAt_eq h.leaf
    simp only [PC, iff_false]
    rintro ⟨-, ⟨h', -⟩ | ⟨h', -⟩⟩ <;> omega
  | intro v c' ih =>
    intro b h hN c p hp1 hp2
    obtain ⟨hc, hrec⟩ := h.intro
    have hs := size_pos c'
    simp only [NT.size] at hp2 hN
    by_cases hpc : p < b + c'.size
    · rw [ih b hc (by omega) c p hp1 hpc]
      rw [PC]
      constructor
      · exact Or.inl
      · rintro (h' | ⟨h', -⟩)
        · exact h'
        · omega
    · have hpeq : p = b + c'.size := by omega
      subst hpeq
      obtain ⟨hk, -, -⟩ := recAt_eq hrec
      rw [PC]
      constructor
      · rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩
        · exact Or.inr ⟨rfl, h'⟩
        · omega
      · rintro (h' | ⟨-, h'⟩)
        · have := (PC_bounds c' b c _ h'); omega
        · exact ⟨by omega, Or.inl ⟨Or.inl hk, h'⟩⟩
  | forget v c' ih =>
    intro b h hN c p hp1 hp2
    obtain ⟨hc, hrec⟩ := h.forget
    have hs := size_pos c'
    simp only [NT.size] at hp2 hN
    by_cases hpc : p < b + c'.size
    · rw [ih b hc (by omega) c p hp1 hpc]
      rw [PC]
      constructor
      · exact Or.inl
      · rintro (h' | ⟨h', -⟩)
        · exact h'
        · omega
    · have hpeq : p = b + c'.size := by omega
      subst hpeq
      obtain ⟨hk, -, -⟩ := recAt_eq hrec
      rw [PC]
      constructor
      · rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩
        · exact Or.inr ⟨rfl, h'⟩
        · omega
      · rintro (h' | ⟨-, h'⟩)
        · have := (PC_bounds c' b c _ h'); omega
        · exact ⟨by omega, Or.inl ⟨Or.inr hk, h'⟩⟩
  | join x y ihx ihy =>
    intro b h hN c p hp1 hp2
    obtain ⟨hy, hx, hrec⟩ := h.join
    have hxs := size_pos x
    have hys := size_pos y
    simp only [NT.size] at hp2 hN
    by_cases hpy : p < b + y.size
    · rw [ihy b hy (by omega) c p hp1 hpy]
      rw [PC]
      constructor
      · exact Or.inl
      · rintro (h' | h' | ⟨h', -⟩)
        · exact h'
        · have := PC_bounds x (b + y.size) c p h'; omega
        · omega
    · by_cases hpx : p < b + y.size + x.size
      · rw [ihx (b + y.size) hx (by omega) c p (by omega) hpx]
        rw [PC]
        constructor
        · exact fun h' => Or.inr (Or.inl h')
        · rintro (h' | h' | ⟨h', -⟩)
          · have := PC_bounds y b c p h'; omega
          · exact h'
          · omega
      · have hpeq : p = b + y.size + x.size := by omega
        subst hpeq
        obtain ⟨hk, -, ho⟩ := recAt_eq hrec
        rw [PC]
        constructor
        · rintro ⟨-, ⟨h', -⟩ | ⟨-, h'⟩⟩
          · omega
          · exact Or.inr (Or.inr ⟨rfl, by rw [ho] at h'; exact h'⟩)
        · rintro (h' | h' | ⟨-, h'⟩)
          · have := PC_bounds y b c _ h'; omega
          · have := PC_bounds x (b + y.size) c _ h'; omega
          · exact ⟨by omega, Or.inr ⟨hk, by rw [ho]; exact h'⟩⟩

/-- Reading the canonical layout back gives the tree. -/
lemma ofWord_of_reads {D : List ℕ} : ∀ (t : NT) (b : ℕ), Reads D b t → ofWord D (b + t.size - 1) = t := by
  intro t
  induction t with
  | leaf =>
    intro b h
    obtain ⟨hk, -, -⟩ := recAt_eq h.leaf
    cases b with
    | zero => simp [NT.size, ofWord_zero]
    | succ b =>
      have : b + 1 + NT.leaf.size - 1 = b + 1 := by simp [NT.size]
      rw [this]
      exact ofWord_leaf (by omega) (by omega) (by omega)
  | intro v c ih =>
    intro b h
    obtain ⟨hc, hrec⟩ := h.intro
    obtain ⟨i, hi⟩ : ∃ i, b + c.size = i + 1 := ⟨b + c.size - 1, by have := size_pos c; omega⟩
    rw [hi] at hrec
    obtain ⟨hk, hv, -⟩ := recAt_eq hrec
    have hidx : b + (NT.intro v c).size - 1 = i + 1 := by simp [NT.size]; omega
    have hi' : b + c.size - 1 = i := by omega
    have := ih b hc
    rw [hi'] at this
    rw [hidx, ofWord_intro hk, hv, this]
  | forget v c ih =>
    intro b h
    obtain ⟨hc, hrec⟩ := h.forget
    obtain ⟨i, hi⟩ : ∃ i, b + c.size = i + 1 := ⟨b + c.size - 1, by have := size_pos c; omega⟩
    rw [hi] at hrec
    obtain ⟨hk, hv, -⟩ := recAt_eq hrec
    have hidx : b + (NT.forget v c).size - 1 = i + 1 := by simp [NT.size]; omega
    have hi' : b + c.size - 1 = i := by omega
    have := ih b hc
    rw [hi'] at this
    rw [hidx, ofWord_forget hk, hv, this]
  | join x y ihx ihy =>
    intro b h
    obtain ⟨hy, hx, hrec⟩ := h.join
    have hxs := size_pos x
    have hys := size_pos y
    obtain ⟨i, hi⟩ : ∃ i, b + y.size + x.size = i + 1 := ⟨b + y.size + x.size - 1, by omega⟩
    rw [hi] at hrec
    obtain ⟨hk, -, ho⟩ := recAt_eq hrec
    have hidx : b + (NT.join x y).size - 1 = i + 1 := by simp [NT.size]; omega
    have hi' : b + y.size + x.size - 1 = i := by omega
    have h1 := ihx (b + y.size) hx
    rw [hi'] at h1
    have h2 := ihy b hy
    rw [hidx, ofWord_join hk (by omega), ho, h1, h2]

/-- The layout half of `NiceDecomposition` for the canonical word. -/
theorem lay_encode {n : ℕ} {t : NT} (hw : t.Wf) (hlt : ∀ u ∈ t.vs, u < n) : Lay n t.encode where
  length_eq := by rw [nodeCount_encode]; exact length_encode t
  nonempty := by rw [nodeCount_encode]; exact size_pos t
  shape := fun i hi => by
    rw [nodeCount_encode] at hi
    exact shape_of_reads t 0 (reads_encode t) hw hlt i (Nat.zero_le _) (by omega)
  parent := fun c hc => by
    rw [nodeCount_encode] at hc
    obtain ⟨p, hp, hu⟩ := PC_existsUnique t 0 c (Nat.zero_le _) (by omega)
    have hN : 0 + t.size ≤ nodeCount t.encode := by rw [nodeCount_encode]; omega
    have hpb := PC_bounds t 0 c p hp
    refine ⟨p, (isChild_iff_PC t 0 (reads_encode t) hN c p (Nat.zero_le _) hpb.2.2).2 hp, fun q hq => ?_⟩
    have hqN := hq.1
    rw [nodeCount_encode] at hqN
    exact hu q ((isChild_iff_PC t 0 (reads_encode t) hN c q (Nat.zero_le _) (by omega)).1 hq)

theorem ofWord_encode (t : NT) : ofWord t.encode (nodeCount t.encode - 1) = t := by
  rw [nodeCount_encode]
  simpa using ofWord_of_reads t 0 (reads_encode t)

end Word

open Word Lax689794.GraphWords in
/-- **Bridge 2 (word side), encode.**  A nice tree decomposition of `G` of width `≤ w` is written as a
`NiceDecomposition` word.  (Used for the *output* of the algorithm.) -/
theorem niceDecomposition_encode {n : ℕ} {G : SimpleGraph (Fin n)} {w : ℕ} {t : NT}
    (h : t.IsNiceTD (liftGraph G) (Finset.range n) w) : NiceDecomposition G w t.encode := by
  have hlt : ∀ u ∈ t.vs, u < n := fun u hu => by
    have : t.vs = Finset.range n := h.2.1.verts_eq
    rw [this] at hu; exact Finset.mem_range.1 hu
  have L := lay_encode h.1 hlt
  refine L.niceDecomposition_of_isNiceTD ?_
  rw [ofWord_encode]
  exact h

end Lax689794Proofs.Trees

end

/-! ### `Lax689794Proofs.Wrap.Decompose` -/

section

/-!
# The vertex-by-vertex wrapper (C8a)

* `hasTW_mono`  : `HasTW` is monotone under induced subgraphs;
* `Adj.SymmOn`  : the symmetry hypothesis on adjacency that the tables need (see `Wrap/NOTES.md`);
* `ImproveSpec adj W` : the conclusion of `improve_correct` for all vertex sets `U ⊆ W` (an explicit hypothesis, so
  that the wrapper is proved independently of the tables);
* `decompose_correct`, `decompose_words` : the wrapper's specification on `Adj` / on graphs on `Fin n`.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

theorem hasTW_mono {adj : Adj} {U U' : Finset ℕ} {k : ℕ} (h : U' ⊆ U) : HasTW adj U k → HasTW adj U' k := by
  rintro ⟨t, htd, hw⟩
  refine ⟨t.restrict U', ?_, hw.restrict U'⟩
  have := htd.restrict U'
  rwa [Finset.inter_eq_right.2 h] at this

theorem hasTW_of_isNiceTD {adj : Adj} {U : Finset ℕ} {nt : NT} {k : ℕ} (h : nt.IsNiceTD adj.graph U k) :
    HasTW adj U k := ⟨nt.toRT, h.2.1, h.2.2⟩

theorem hasTW_empty (adj : Adj) (k : ℕ) : HasTW adj ∅ k :=
  hasTW_of_isNiceTD (nt := .leaf) (k := k)
    ⟨trivial, ⟨rfl, fun u v _ hu _ => absurd hu (by simp), by simp [NT.toRT, RT.Conn, RT.ConnL]⟩,
      by intro X hX; simp [NT.toRT, RT.bags, RT.bagsL] at hX; simp [hX]⟩

/-- The graph `adj.graph` restricted to `range n` is the graph of `G` when `adj` encodes `G`. -/
theorem isTD_congr {G G' : SimpleGraph ℕ} {U : Finset ℕ} {t : RT} (h : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v ↔ G'.Adj u v) :
    t.IsTD G U ↔ t.IsTD G' U :=
  ⟨fun ht => ⟨ht.verts_eq, fun u v huv hu hv => ht.edges u v ((h u hu v hv).2 huv) hu hv, ht.conn⟩,
   fun ht => ⟨ht.verts_eq, fun u v huv hu hv => ht.edges u v ((h u hu v hv).1 huv) hu hv, ht.conn⟩⟩

theorem graph_adj_of_encodes {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Adj}
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ G.Adj u v ∨ G.Adj v u) {u v : ℕ} (hu : u < n) (hv : v < n) :
    adj.graph.Adj u v ↔ (liftGraph G).Adj u v := by
  rw [Adj.graph, SimpleGraph.fromRel_adj, liftGraph, SimpleGraph.map_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases (hadj ⟨u, hu⟩ ⟨v, hv⟩).1 h with h' | h'
      · exact ⟨_, _, h', rfl, rfl⟩
      · exact ⟨_, _, h'.symm, rfl, rfl⟩
    · rcases (hadj ⟨v, hv⟩ ⟨u, hu⟩).1 h with h' | h'
      · exact ⟨_, _, h'.symm, rfl, rfl⟩
      · exact ⟨_, _, h', rfl, rfl⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩
    exact ⟨fun e => hab.ne (Fin.ext e), Or.inl ((hadj a b).2 (Or.inl hab))⟩

/-- **The adjacency function obtained from the word of a graph is symmetric on `range n`.** -/
theorem symmOn_of_encodes {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Adj}
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ G.Adj u v ∨ G.Adj v u) : adj.SymmOn (Finset.range n) := by
  intro u hu v hv
  have hu' := Finset.mem_range.1 hu
  have hv' := Finset.mem_range.1 hv
  have := hadj ⟨u, hu'⟩ ⟨v, hv'⟩
  have := hadj ⟨v, hv'⟩ ⟨u, hu'⟩
  rw [Bool.eq_iff_iff]
  simp only at *
  rw [hadj ⟨u, hu'⟩ ⟨v, hv'⟩, hadj ⟨v, hv'⟩ ⟨u, hu'⟩]
  exact or_comm

theorem hasTW_iff_hasTreewidthAtMost {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Adj}
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ G.Adj u v ∨ G.Adj v u) (k : ℕ) :
    HasTW adj (Finset.range n) k ↔ Lax228581.Treewidth.HasTreewidthAtMost G k := by
  rw [hasTreewidthAtMost_iff_rt]
  have hcong : ∀ u ∈ Finset.range n, ∀ v ∈ Finset.range n, adj.graph.Adj u v ↔ (liftGraph G).Adj u v :=
    fun u hu v hv => graph_adj_of_encodes hadj (Finset.mem_range.1 hu) (Finset.mem_range.1 hv)
  constructor
  · rintro ⟨t, ht, hw⟩; exact ⟨t, (isTD_congr hcong).1 ht, hw⟩
  · rintro ⟨t, ht, hw⟩; exact ⟨t, (isTD_congr hcong).2 ht, hw⟩

end Lax689794Proofs.Chars

end

end SourceModule41

-- Lax689794Proofs.Chars.Extract
section SourceModule42

/-! ### `Lax689794Proofs.Chars.RealizeBranch` -/

/-!
# The new branch of an attach plan (work package C5, part 11)

`branchRT v chain M` (a chain of nested bags ending in the leaf `M ∪ {v}`) versus `pathSubtree v chain M`: profile,
vertices, tops, entries.  `Nest chain M top` says the chain is nested inside `top` and ends above `M`.
-/

/-! ## tops -/

/-! ## vertices and bags -/

/-! ### `Lax689794Proofs.Chars.RealizeAttChain` -/

/-!
# Attaching the branch to a chain (work package C5, part 12)

Lemmas about `addJunk` and the topology `TI` of a chain with an attached branch.
-/

/-! ### `Lax689794Proofs.Chars.RealizeAtt` -/

/-!
# The attach step realises `attachPlans` (work package C5, part 13)
-/

/-! ### `Lax689794Proofs.Chars.RealizeIR` -/

/-!
# The realisation of an introduce plan along a path (work package C5, part 14)

`ir_claim`: every plan of `introPlans v N (charF x)` is realised by `applyRun v plan path x`.
-/

/-! ## descending through a kid -/

/-! ### `Lax689794Proofs.Chars.RealizeFinal` -/

/-!
# `applyPlan_spec`, `realIntro_spec`, `realize_intro` (work package C5)

The realisation of an introduce plan.  **Repair**: all three statements get the hypothesis
`hs : ∀ u ∈ c.under, adj u v = true → adj v u = true` (the neighbours of `v` below are read through `adj v ·` in
`NT.Good`, but the graph of the tree decomposition is the *symmetric* closure `Adj.graph`; without `hs` an edge
`{v, w}` present only as `adj w v` would need a bag containing `v` and `w ∉ c.bag`, which no realisation provides).
-/

/-! ### `Lax689794Proofs.Chars.TablesSound` -/

section

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

/-- `under` is exactly the vertex set of the underlying tree. -/
theorem NT.under_eq_vs : ∀ t : NT, t.under = t.vs := by
  intro t
  refine Finset.Subset.antisymm (NT.under_subset_vs t) ?_
  induction t with
  | leaf => simp
  | intro v c ih =>
    rw [NT.vs_intro]
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact NT.bag_subset_under (NT.intro v c) h
    · exact Finset.mem_insert_of_mem (ih h)
  | forget v c ih =>
    rw [NT.vs_forget]
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact NT.bag_subset_under (NT.forget v c) h
    · exact ih h
  | join a b iha ihb =>
    rw [NT.vs_join]
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact Finset.mem_union_left _ (NT.bag_subset_under a h)
    · rcases Finset.mem_union.1 h with h | h
      · exact Finset.mem_union_left _ (iha h)
      · exact Finset.mem_union_right _ (ihb h)

end Lax689794Proofs.Chars

end

/-! ### `Lax689794Proofs.Chars.Extract` -/

end SourceModule42

-- Lax689794Proofs.Fun.ToVal
section SourceModule45

/-!
# typed views of values (`ToVal`), sizes `sz`, and maximal naturals `mx`

`toVal : α → Val` is injective.  Conventions: lists end in `nat 0`; `Bool` is `nat 0/1`; `Option`: `none = nat 0`,
`some a = cons (nat 1) (toVal a)`; products are `cons`; `Finset ℕ` is the strictly sorted list of its elements.
-/

namespace Lax689794Proofs.Fun

open ToVal

/-! ### the `simp` set for `toVal` -/

section simps

variable {α β : Type} [ToVal α] [ToVal β]

@[simp] theorem toVal_nat (n : ℕ) : toVal n = Val.nat n := by rfl

theorem toVal_list (l : List α) : toVal l = listVal l := rfl

end simps

/-! ### sizes and maximal naturals -/

end Lax689794Proofs.Fun

end SourceModule45

-- Lax689794Proofs.Wrap.ImproveC
section SourceModule59

/-! ### `Lax689794Proofs.Wrap.Improve` -/

/-! ### `Lax689794Proofs.Wrap.ImproveC` -/

section

/-!
# `improveC`, `decomposeC`: the polynomial-size wrapper (work package P0)

`improveC` is `improve` with a `compress` between `extract` and `niceOf`.  The machine layer runs
`improveC` / `decomposeC` (not `improve` / `decompose`): the latter feed an arbitrary extracted tree to the
next round, so the nice trees grow by a factor ≈ 2.2 per round.

* `improveC_correct`       : as `improve_correct`, plus the size bound `(|U| + 2)²` of the result;
* `decomposeC_correct_final`, `decomposeC_words_final` : as for `decompose` (same conclusions);
* `decomposeC_size_le`     : after round `i` the nice tree has at most `(i + 2)²` nodes.
-/

namespace Lax689794Proofs.Chars

open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

/-- Correctness and the size bound of `decomposeC`, on `range i ⊆ W`. -/
theorem decomposeC_correct_final (adj : Adj) (W : Finset ℕ) (hs : adj.SymmOn W) (k : ℕ) :
    ∀ i, Finset.range i ⊆ W →
    (decomposeC adj k i = none ↔ ¬ HasTW adj (Finset.range i) k) ∧
    (∀ t, decomposeC adj k i = some t → t.IsNiceTD adj.graph (Finset.range i) k ∧
      t.size ≤ (i + 2) * (i + 2)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [decomposeC, hasTW_empty], ?_⟩
    intro t ht
    simp only [decomposeC, Option.some.injEq] at ht
    subst ht
    refine ⟨⟨trivial, ⟨rfl, fun u v _ hu _ => absurd hu (by simp), by simp [NT.toRT, RT.Conn, RT.ConnL]⟩,
      by intro X hX; simp [NT.toRT, RT.bags, RT.bagsL] at hX; simp [hX]⟩, by simp [NT.size]⟩
  | succ i ih =>
    intro hW
    have hWi : Finset.range i ⊆ W := (Finset.range_subset_range.2 (Nat.le_succ i)).trans hW
    obtain ⟨ih1, ih2⟩ := ih hWi
    cases hd : decomposeC adj k i with
    | none =>
      have hn : ¬ HasTW adj (Finset.range i) k := ih1.1 hd
      refine ⟨by simp [decomposeC, hd]; exact fun h => hn (hasTW_mono (Finset.range_subset_range.2 (Nat.le_succ i)) h),
        by simp [decomposeC, hd]⟩
    | some t =>
      have ht := (ih2 t hd).1
      have hadd := addEverywhere_isNiceTD (v := i) ht (by simp)
      rw [← Finset.range_add_one] at hadd
      obtain ⟨j1, j2⟩ := improveC_correct hs hW hadd k
      simp only [decomposeC, hd, Option.bind_some]
      refine ⟨j1, fun t' ht' => ?_⟩
      obtain ⟨a, b⟩ := j2 t' ht'
      refine ⟨a, ?_⟩
      simpa using b

/-- **The word-level statement of `decomposeC`**: the same conclusion as `decompose_words_final`. -/
theorem decomposeC_words_final {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Adj)
    (hadj : ∀ u v : Fin n, adj u.val v.val = true ↔ G.Adj u v ∨ G.Adj v u) (k : ℕ) :
    (decomposeC adj k n = none ↔ ¬ Lax228581.Treewidth.HasTreewidthAtMost G k) ∧
    (∀ t, decomposeC adj k n = some t → Lax689794.GraphWords.NiceDecomposition G k t.encode) := by
  obtain ⟨h1, h2⟩ := decomposeC_correct_final adj (Finset.range n) (symmOn_of_encodes hadj) k n
    (Finset.Subset.refl _)
  refine ⟨by rw [h1, hasTW_iff_hasTreewidthAtMost hadj], fun t ht => ?_⟩
  have := (h2 t ht).1
  have hcong : ∀ u ∈ Finset.range n, ∀ v ∈ Finset.range n, adj.graph.Adj u v ↔ (liftGraph G).Adj u v :=
    fun u hu v hv => graph_adj_of_encodes hadj (Finset.mem_range.1 hu) (Finset.mem_range.1 hv)
  exact niceDecomposition_encode ⟨this.1, (isTD_congr hcong).1 this.2.1, this.2.2⟩

end Lax689794Proofs.Chars

end

end SourceModule59

-- Lax689794Proofs.Fun.ToValAlgSize
section SourceModule67

/-!
# the size bridge — `sz` and `mx` of the algorithm's data types

* **exact cell counts**: `sz c = c.vsz` (`CT`), `sz t = rvsz t` (`RT`), `sz nt = 4·nt.inner + 1` (`NT`), hence
  `2·nt.size ≤ sz nt + 1` and `sz nt + 3 ≤ 4·nt.size`; `sz w + 3 ≤ 8·CT.wsz w` for region plans;
* **lower bounds** in terms of the node counts (`count c ≤ sz c`, `t.size ≤ sz t`, `nt.size ≤ sz nt`);
* **P1 consequences in cell form** (`Wf.sz_le`, `tables_sz_le`, `sz_tables_le`, `extract_sz_le`);
* **`mx`** (largest natural in the view): `mx c ≤ M ↔ (all vertices ≤ M) ∧ maxEntry ≤ M`, `mx t ≤ M ↔ all vertices ≤ M`,
  and for `NT` the vertices mentioned by `intro`/`forget` plus the constructor tags `≤ 3`.
-/

namespace Lax689794Proofs.Fun

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees

/-! ## generic -/

/-! ## `CT` -/

/-! ## `RT` -/

/-! ## `NT` -/

/-- Number of non-leaf nodes. -/
def _root_.Lax689794Proofs.Trees.NT.inner : NT → ℕ
  | .leaf => 0
  | .intro _ c => c.inner + 1
  | .forget _ c => c.inner + 1
  | .join a b => a.inner + b.inner + 1

/-! ## region plans (`CT.wsz` of P1) -/

/-! ## `mx` -/

/-- The vertices named by `intro`/`forget` constructors of a nice tree. -/
def _root_.Lax689794Proofs.Trees.NT.mentioned : NT → Finset ℕ
  | .leaf => ∅
  | .intro v c => insert v c.mentioned
  | .forget v c => insert v c.mentioned
  | .join a b => a.mentioned ∪ b.mentioned

theorem mentioned_subset_under_of_wf : ∀ nt : NT, nt.Wf → nt.mentioned ⊆ nt.under
  | .leaf, _ => by simp [NT.mentioned]
  | .intro v c, h => by
    intro x hx
    simp only [NT.mentioned, Finset.mem_insert] at hx
    simp only [NT.under, Finset.mem_insert]
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · exact Or.inr (mentioned_subset_under_of_wf c h.2 hx)
  | .forget v c, h => by
    intro x hx
    simp only [NT.mentioned, Finset.mem_insert] at hx
    simp only [NT.under]
    rcases hx with rfl | hx
    · exact NT.bag_subset_under c h.1
    · exact mentioned_subset_under_of_wf c h.2 hx
  | .join a b, h => by
    intro x hx
    simp only [NT.mentioned, Finset.mem_union] at hx
    simp only [NT.under, Finset.mem_union]
    rcases hx with hx | hx
    · exact Or.inl (mentioned_subset_under_of_wf a h.2.1 hx)
    · exact Or.inr (mentioned_subset_under_of_wf b h.2.2 hx)

end Lax689794Proofs.Fun

end SourceModule67

-- Lax808846.RamComputes
section SourceModule75

/-!
---
title: Computing a function within a time bound
type: definition
---
A word RAM program computes a function of words within a time bound *T*
on a set *D* of admissible inputs if, started on any input *x* in *D* at
word length *w*, it halts after at most *T(x)* instructions having written the
value of the function at *x* to its output tape. The bound is a function
of the input, so that bounds like "linear in the length of the input"
are stated by instantiating *T*.

# Formalization notes

The count includes explicit `halt` and exhausted `read`, but charges
nothing for an out-of-range program counter. Input is the supplied raw
list: there is no implicit header or marker. EOF testing and indexed
read-only input access, with original length metadata, are available
at unit cost, as specified in `Ram`. No initial input-loading scan is
charged. The complete append-only output must equal the function value.

The number of instructions comes from the machine semantics, so a time bound is
a statement about the *program*: nothing is annotated onto the program
and then trusted. Only inputs in `D` are constrained; a program is free
to do anything at all on malformed input, which is what a statement
about an algorithm on encoded objects should say.

The bound is stated elementarily — an explicit `T` that the step count
does not exceed — rather than through asymptotic notation. Asymptotics
would require a filter on inputs and would obscure, rather than clarify,
a statement that quantifies over encodings of every graph; a linear
bound is spelled out at the point of use as `c * (x.length + 1)` with an
explicit constant, a fixed-parameter bound as
`c * 2 ^ k * (x.length + 1)` with the parameter dependence written in,
the `+ 1` making both meaningful for the empty input as well.

The word length `w` is an explicit argument, and statements built on
this notion quantify it visibly, in the order
`∃ p, ∀ …, ∀ w, (word-length hypothesis) → ComputesInTime w p D f T`.
The program is quantified *before* the word length: one program that
works at every sufficiently large word length, so that `w` cannot
smuggle advice into the machine — a program chosen after `w` could hide
an arbitrary amount of information in its literals. This is the same
uniformity discipline the quantifier order enforces for the parameter of
a fixed-parameter bound.

Word-length hypotheses are written as explicit inequalities against
`2 ^ w` — `c * (x.length + 1) ≤ 2 ^ w`, or "every entry of `x` is less
than `2 ^ w`" — never through logarithms. This keeps the no-asymptotics
style of the surrounding statements and says exactly what a proof needs:
that the quantities the program manipulates fit into a word. Where
honesty requires it, the same fitting conditions appear in the
admissible set `D` itself, alongside the well-formedness conditions of
the encoding, since the machine reduces oversized input entries modulo
`2 ^ w` rather than rejecting them.

Only the timed notion is defined: every statement built on this machine
carries a bound, and plain computability is the special case in which
`T` is unconstrained.
-/

namespace Lax808846.RamComputes

open Lax808846.Ram

/-- At word length `w`, on every admissible input `x`, the program halts
within `T x` executed instructions with output `f x`. -/
def ComputesInTime (w : ℕ) (p : Program) (D : Set (List ℕ))
    (f : List ℕ → List ℕ) (T : List ℕ → ℕ) : Prop :=
  ∀ x ∈ D, ∃ t ≤ T x, RunsTo w p x (f x) t

end Lax808846.RamComputes

end SourceModule75

-- Lax808846Proofs.Imp
section SourceModule76

/-!
IMP+: a structured while-language with scalar variables and named
arrays, given a big-step semantics indexed by a cost. It is the layer
at which the flatness of the machine is dealt with once and for all:
the compiler to machine programs lowers control flow to jumps and array
indexing to indirect addressing, and everything above IMP+ reasons
structurally.

IMP+ is the *unbounded* reference semantics: its values are natural
numbers, nothing is ever reduced modulo `2 ^ w`, and the word length
does not occur in this file at all. That is the whole point of the
pipeline — functional correctness and cost are proved on clean
natural-number arithmetic, and the word length enters exactly once, at
the boundary, through the value bound of `Bounds` and the simulation
theorem. The operators are the standard word-RAM operations at the
level of numbers: subtraction is truncated, division rounds down with
`x / 0 = 0`, the bitwise operations are those of `Nat`, and the shifts
are multiplication and division by a power of two. Six of them are
machine instructions; the other three — `or`, `xor` and `shiftr` — are
lowered by the compiler to fixed blocks of three or four instructions,
so the choice of operators here is not a choice about the machine.

Three design points carry the weight.

*Aliasing is impossible by construction.* An environment maps names to
values and names to arrays, so distinct names denote disjoint objects
and no statement anywhere in the pipeline has to reason about overlap.
This is what replaces separation logic.

*Out-of-bounds access is stuck, not defaulted.* Expression evaluation
is `Option`-valued and an out-of-range array read has no value; an
out-of-range store has no derivation. A semantics that defaulted to
zero would diverge from what the flat machine memory returns, and the
layout simulation would then be false.

*Input and output are commands.* The environment carries the two tapes
and `read`/`write` are ordinary constructs, so their cost is part of
the cost of the run and the compiled program needs neither a prologue
that copies the input into memory nor an epilogue that writes the
output out. Array lengths are not declared anywhere: they belong to the
initial environment, because the compiled machine program never
represents them — memory starts zeroed, so an array of any length is
there for free, and its length exists only to make an out-of-range
access stuck.

The cost of a derivation is the number of executed constructs, each
weighted by the size of the expressions it evaluates. Constants are
never tight anywhere in this development; this measure is chosen only
so that it is bounded below by the number of steps of the compiled
machine program divided by a program-dependent constant.

The binary operators are collected into one type `Bop` rather than
given one `Expr` constructor each: they all evaluate the same way and
compile to one block each, so a single `bin` node turns nine cases into
one everywhere downstream, and the six that are machine instructions
are told apart from the three that are lowered in exactly one place,
the compiler's `binCode`.
The nine familiar names are available as abbreviations, so `.add e f`
still writes a sum.
-/

namespace Lax808846Proofs.Imp

@[simp] theorem Bop.apply_add (m n : ℕ) : Bop.add.apply m n = m + n := rfl

@[simp] theorem Bop.apply_sub (m n : ℕ) : Bop.sub.apply m n = m - n := rfl

@[simp] theorem Bop.apply_mul (m n : ℕ) : Bop.mul.apply m n = m * n := rfl

@[simp] theorem Bop.apply_div (m n : ℕ) : Bop.div.apply m n = m / n := rfl

@[simp] theorem Bop.apply_and (m n : ℕ) : Bop.and.apply m n = Nat.land m n := rfl

@[simp] theorem Bop.apply_or (m n : ℕ) : Bop.or.apply m n = Nat.lor m n := rfl

@[simp] theorem Bop.apply_xor (m n : ℕ) : Bop.xor.apply m n = Nat.xor m n := rfl

@[simp] theorem Bop.apply_shiftl (m n : ℕ) : Bop.shiftl.apply m n = m * 2 ^ n := rfl

@[simp] theorem Bop.apply_shiftr (m n : ℕ) : Bop.shiftr.apply m n = m / 2 ^ n := rfl

@[simp] theorem Expr.add_def (e f : Expr) : Expr.add e f = .bin .add e f := rfl

@[simp] theorem Expr.sub_def (e f : Expr) : Expr.sub e f = .bin .sub e f := rfl

@[simp] theorem Expr.mul_def (e f : Expr) : Expr.mul e f = .bin .mul e f := rfl

@[simp] theorem Expr.div_def (e f : Expr) : Expr.div e f = .bin .div e f := rfl

@[simp] theorem Expr.and_def (e f : Expr) : Expr.and e f = .bin .and e f := rfl

@[simp] theorem Expr.or_def (e f : Expr) : Expr.or e f = .bin .or e f := rfl

@[simp] theorem Expr.xor_def (e f : Expr) : Expr.xor e f = .bin .xor e f := rfl

@[simp] theorem Expr.shiftl_def (e f : Expr) : Expr.shiftl e f = .bin .shiftl e f := rfl

@[simp] theorem Expr.shiftr_def (e f : Expr) : Expr.shiftr e f = .bin .shiftr e f := rfl

/-- The value of an expression, or `none` if an array is read out of
range. -/
def Expr.eval : Expr → Env → Option ℕ
  | lit n, _ => some n
  | var x, σ => some (σ.vars x)
  | get a i, σ => (i.eval σ).bind fun k => (σ.arrs a)[k]?
  | bin op e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => op.apply m n

/-- Whether a condition holds, or `none` if an array is read out of
range. -/
def Cond.eval : Cond → Env → Option Bool
  | eq e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => m == n
  | lt e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => decide (m < n)

/-- `BigStep c σ σ' k`: running `c` in `σ` terminates in `σ'` at cost
`k`. There is no derivation when an array is accessed out of range, so
such a program is stuck rather than continuing with a default value. -/
inductive BigStep : Com → Env → Env → ℕ → Prop
  /-- `skip` changes nothing. -/
  | skip {σ : Env} : BigStep .skip σ σ 1
  /-- An assignment evaluates its expression and updates the
  variable. -/
  | assign {σ : Env} {x : String} {e : Expr} {v : ℕ} (h : e.eval σ = some v) :
      BigStep (.assign x e) σ (σ.setVar x v) (1 + e.size)
  /-- A store evaluates position and value and updates the array; it
  requires the position to be in range. -/
  | store {σ : Env} {a : String} {i e : Expr} {k v : ℕ}
      (hi : i.eval σ = some k) (he : e.eval σ = some v)
      (hk : k < (σ.arrs a).length) :
      BigStep (.store a i e) σ (σ.setArr a k v) (1 + i.size + e.size)
  /-- Costs of a sequence add up. -/
  | seq {c d : Com} {σ σ' σ'' : Env} {k k' : ℕ} :
      BigStep c σ σ' k → BigStep d σ' σ'' k' →
      BigStep (.seq c d) σ σ'' (k + k')
  /-- A conditional whose condition holds runs its first branch. -/
  | ite_true {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.eval σ = some true) (hc : BigStep c σ σ' k) :
      BigStep (.ite b c d) σ σ' (1 + b.size + k)
  /-- A conditional whose condition fails runs its second branch. -/
  | ite_false {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.eval σ = some false) (hd : BigStep d σ σ' k) :
      BigStep (.ite b c d) σ σ' (1 + b.size + k)
  /-- A loop whose condition holds runs its body once and then again. -/
  | while_true {b : Cond} {c : Com} {σ σ' σ'' : Env} {k k' : ℕ}
      (hb : b.eval σ = some true) (hc : BigStep c σ σ' k)
      (hw : BigStep (.while b c) σ' σ'' k') :
      BigStep (.while b c) σ σ'' (1 + b.size + k + k')
  /-- A loop whose condition fails does nothing. -/
  | while_false {b : Cond} {c : Com} {σ : Env} (hb : b.eval σ = some false) :
      BigStep (.while b c) σ σ (1 + b.size)
  /-- A read takes the next number off the input; there is no
  derivation once the input is exhausted, just as the machine halts on
  a read from an exhausted tape. -/
  | read {σ : Env} {x : String} {v : ℕ} {rest : List ℕ} (h : σ.inp = v :: rest) :
      BigStep (.read x) σ { σ.setVar x v with inp := rest } 1
  /-- A write appends the value of its expression to the output. -/
  | write {σ : Env} {e : Expr} {v : ℕ} (h : e.eval σ = some v) :
      BigStep (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size)

end Lax808846Proofs.Imp

end SourceModule76

-- Lax808846Proofs.Bounds
section SourceModule77

/-!
The no-overflow side of the pipeline.

The machine reduces every value it produces modulo `2 ^ w`; IMP+ does
not. The two therefore agree exactly when no value of the IMP+ run
reaches `2 ^ w`, and that is the only extra obligation the pipeline
asks of its users. This file says what "no value of the run reaches
`B`" means, in the form the simulation consumes and the reasoning layer
can compose.

The bound is threaded through the big-step derivation. `Expr.evalB B`
is expression evaluation that additionally gets stuck as soon as some
value it produces reaches `B` — not only the value of the whole
expression, but the value of every subexpression, since `sub`, `div`,
the bitwise operators and the right shift can all return a small value
from large arguments, and the machine truncates the arguments too.
`BigStepB B` is then the big-step semantics driven by `Expr.evalB B`,
with the same constructors, the same costs and the same shape; it is a
refinement of `BigStep`, not a competitor to it, and `BigStepB.bigStep`
projects one to the other.

This is one derivation carrying two facts, which is what makes the
reasoning layer cheap: a Hoare-style rule proved for `BigStepB`
establishes cost and boundedness at once, and the plain semantics is
recovered by projection wherever functional correctness is argued.

Values that enter the run from the input tape are not produced by any
expression, so they are bounded separately, by `Env.InpBounded`; this
is the hypothesis that becomes "every entry of the input fits into a
word" at the boundary, where the concept's admissible sets already
carry conditions of that shape.
-/

namespace Lax808846Proofs.Imp

theorem fit_eq_some {B v u : ℕ} : fit B v = some u ↔ u = v ∧ v < B := by
  constructor
  · intro h
    by_cases hv : v < B
    · rw [fit, if_pos hv] at h
      exact ⟨(Option.some.inj h).symm, hv⟩
    · rw [fit, if_neg hv] at h; exact absurd h (by simp)
  · rintro ⟨rfl, h⟩; rw [fit, if_pos h]

theorem fit_self {B v : ℕ} (h : v < B) : fit B v = some v := by rw [fit, if_pos h]

/-! ### Bounded evaluation -/

/-- Bounded evaluation is evaluation, and its value is below `B`. The
two halves are used separately and are stated separately below; they
are proved together because the induction needs both. -/
theorem Expr.eval_and_lt_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : e.eval σ = some v ∧ v < B := by
  induction e generalizing v with
  | lit n =>
      rw [Expr.evalB, fit_eq_some] at h
      obtain ⟨rfl, hn⟩ := h
      exact ⟨rfl, hn⟩
  | var x =>
      rw [Expr.evalB, fit_eq_some] at h
      obtain ⟨rfl, hn⟩ := h
      exact ⟨rfl, hn⟩
  | get a i ih =>
      rw [Expr.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      rw [fit_eq_some] at h
      obtain ⟨rfl, hlt⟩ := h
      exact ⟨by rw [Expr.eval, (ih hk).1]; exact hu, hlt⟩
  | bin op e f ihe ihf =>
      rw [Expr.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨n, hn, h⟩ := h
      rw [fit_eq_some] at h
      obtain ⟨rfl, hlt⟩ := h
      exact ⟨by rw [Expr.eval, (ihe hm).1, (ihf hn).1]; rfl, hlt⟩

/-- Bounded evaluation is evaluation. -/
theorem Expr.eval_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : e.eval σ = some v := (eval_and_lt_of_evalB h).1

theorem Cond.eval_of_evalB {B : ℕ} {σ : Env} {b : Cond} {r : Bool}
    (h : b.evalB B σ = some r) : b.eval σ = some r := by
  cases b with
  | eq e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [Cond.eval, Expr.eval_of_evalB hm, Expr.eval_of_evalB hn]; rfl
  | lt e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [Cond.eval, Expr.eval_of_evalB hm, Expr.eval_of_evalB hn]; rfl

/-! ### The input tape -/

/-! ### The bounded big-step semantics -/

/-- A bounded derivation is a derivation: same final environment, same
cost. This is how functional correctness and cost, proved once against
the unbounded reference semantics, are available to a user who works
with the bounded one. -/
theorem BigStepB.bigStep {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStepB B c σ σ' k) : BigStep c σ σ' k := by
  induction h with
  | skip => exact .skip
  | assign h => exact .assign (Expr.eval_of_evalB h)
  | store hi he hk => exact .store (Expr.eval_of_evalB hi) (Expr.eval_of_evalB he) hk
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true hb _ ih => exact .ite_true (Cond.eval_of_evalB hb) ih
  | ite_false hb _ ih => exact .ite_false (Cond.eval_of_evalB hb) ih
  | while_true hb _ _ ih ih' => exact .while_true (Cond.eval_of_evalB hb) ih ih'
  | while_false hb => exact .while_false (Cond.eval_of_evalB hb)
  | read h => exact .read h
  | write h => exact .write (Expr.eval_of_evalB h)

end Lax808846Proofs.Imp

end SourceModule77

-- Lax808846Proofs.Compile
section SourceModule78

/-!
The compiler from IMP+ to word-machine programs.

Its whole content is the memory layout, because the machine has no
structure at all: cells addressed by number, an instruction per cell
transfer, absolute jumps. Three regions, all at statically known
addresses since the machine's memory starts empty
(`Lax808846.Ram.initState`):

* cells `0 … temps+1` hold temporaries, one per nesting depth of the
  expression being evaluated plus the two the deepest one needs beside
  it;
* cell `temps + 2 + i` holds the `i`-th scalar variable;
* cell `temps + 2 + p + j + q * i` holds entry `i` of the `j`-th array,
  where `p` is the number of scalars and `q` the number of arrays.

The arrays are *interleaved* rather than laid out in blocks. Their
lengths are not known to the compiler, so blocks would start at
addresses known only at run time; striding by the number of arrays keeps
every address an affine function of the index with statically known
coefficients, at the price of one multiplication per access and a factor
`q` of address space. Address space is nearly free: there is no space
measure, and the only cost is that the word length has to be large
enough to address the last cell, which is what `Layout.span` measures.

Jump targets are absolute, so the compiler takes the address at which
the block it emits will be placed, and the length of a block has to be
known before it is emitted. `size` computes it, and `compile_length`
says the two agree.

### Depths

An expression compiled at depth `d` leaves its value *in cell `d`*, and
may use the cells from `d` upwards. It uses `d + 1` for whichever
operand it compiles second, and the three operators that are not machine
instructions use `d + 2` as well, because both operands have to stay
live while the intermediate `b ∧ c` or `2 ^ c` is formed. `Expr.Ok`
demands `d < L.temps` of every node that has a subexpression, so a
compiled expression writes only cells `d … L.temps + 1` — which is why
the layout reserves `L.temps + 2` cells rather than `L.temps`, and why
every layout literal downstream keeps the `temps` it always had.

The operands of a binary operator are compiled at consecutive depths,
the second operand first: `f` into cell `d`, then `e` into cell `d + 1`,
which cannot disturb cell `d`, and then one block reading `d + 1` and
`d`. Six of the nine operators are machine instructions and their block
is that one instruction; `or`, `xor` and `shiftr` are lowered to the
three- and four-instruction blocks the concept's notes tabulate, whose
correctness is the three identities of `Machine.lean`. This is what
`binCode` is, and it is the only place in the pipeline where the difference
between the reference language's operators and the machine's shows.

Conditions leave *zero exactly when they hold* in cell `0`, so both are
followed by the same `jzero 0`; truncated subtraction is what makes this
possible without a comparison instruction, and it is the reason the
model keeps monus.
-/

namespace Lax808846Proofs.Compile

open Lax808846.Ram Lax808846Proofs.Imp

/-! ### Layouts -/

/-! ### The block of a binary operator

Six of the nine operators are machine instructions; the other three are
the blocks of the concept's notes. All of them read the second operand
from cell `d + 1` and the first from cell `d`, and leave the result in
cell `d`; the lowered ones use cell `d + 2` as scratch, and `xor` uses
cell `d` itself for the intermediate `b ∨ c`, which is why it needs no
further cell. -/

@[simp] theorem binCode_length (op : Bop) (d : ℕ) : (binCode op d).length = binLen op := by
  cases op <;> rfl

/-! ### Code -/

/-! ### Compilability -/

/-! ### The equations of `Ok`

A definition written by pattern matching gets its equation lemmas —
and, with them, the `splitter` of its match — only when something first
asks for them, and they are created *in the module that asks*. Checking
a concrete program against `Ok` is `simp [Com.Ok, Cond.Ok, Expr.Ok]`,
and every consumer of this kit does it, so without the three lemmas
below the first consumer creates the equations; a consumer in another
package then holds declarations named under `Lax808846Proofs`, which the
archive's namespace rule rejects. Asking here, where the definitions
live, is enough: a later `simp [Com.Ok]` anywhere finds the equations
among its imports and creates nothing.

The splitters carry the names `compileExpr.match_1` and `size.match_1`
rather than `Expr.Ok`'s and `Com.Ok`'s, because Lean shares one matcher
between all matches of the same shape and those two came first.

The statements themselves are the trivial cases of `Ok`, which is all
that is wanted from them; only the `simp` in the proof matters. -/

theorem Expr.ok_lit (L : Layout) (n d : ℕ) : Expr.Ok L (.lit n) d := by
  simp [Expr.Ok]

theorem Com.ok_skip (L : Layout) : Com.Ok L .skip := by
  simp [Com.Ok]

/-! ### Code lengths

Block lengths are what the absolute jump targets are computed from, so
the emitted code has to have the length `size` predicted, whatever
address it is emitted at. -/

@[simp] theorem idxCode_length (L : Layout) (a : String) (d : ℕ) :
    (L.idxCode a d).length = L.idxLen := by
  simp [Layout.idxCode, Layout.idxLen]

@[simp] theorem compileExpr_length (L : Layout) (e : Expr) (d : ℕ) :
    (compileExpr L e d).length = esize L e := by
  induction e generalizing d with
  | lit n => simp [compileExpr, esize]
  | var x => simp [compileExpr, esize]
  | get a i ih => simp [compileExpr, esize, ih]; omega
  | bin op e f ihe ihf => simp [compileExpr, esize, ihe, ihf]; omega

@[simp] theorem compileCond_length (L : Layout) (b : Cond) (d : ℕ) :
    (compileCond L b d).length = bsize L b := by
  simp [compileCond, bsize]

@[simp] theorem compile_length (L : Layout) (c : Com) (a : ℕ) :
    (compile L c a).length = size L c := by
  induction c generalizing a with
  | skip => simp [compile, size]
  | assign x e => simp [compile, size]
  | store x i e => simp [compile, size]; omega
  | seq c d ihc ihd => simp [compile, size, ihc, ihd]
  | ite b c d ihc ihd => simp [compile, size, ihc, ihd]; omega
  | «while» b c ih => simp [compile, size, ih]; omega
  | read x => simp [compile, size]
  | write e => simp [compile, size]

/-! ### The layout is injective

Distinct names, and distinct entries of an array, get distinct cells;
temporaries are below everything else. This is the only place where the
interleaving of the arrays has to be argued: the entry `i` of the `j`-th
array sits at `j + q * i`, and `j < q` recovers both `j` and `i` from
that number as its remainder and quotient. -/

/-! ### Conditions under the bound

`condExpr` computes with differences of the two operands only, so it
stays below the bound as soon as the operands do — with the single
exception of the literal `1` of `lt`, which is why `FitsWords` asks for
`1 < B`. -/

end Lax808846Proofs.Compile

end SourceModule78

-- Lax808846Proofs.Reasoning
section SourceModule81

/-!
The reasoning kit: how an algorithm is actually proved in this stack.

A big-step derivation is the wrong object to hand a user. It fixes the
cost *on the nose* — the constructors produce sums like
`1 + b.size + k + k'`, which no bound is definitionally equal to — and
it forces every loop to be re-proved by hand from the two `while`
constructors. This layer fixes both, and nothing else:

`Run B c σ σ' K` says that `c`, started in `σ`, terminates in `σ'` at a
cost of **at most** `K`, with every value it produces below `B`. Every
construct gets a rule, the rules compose by adding bounds, and slack can
be introduced at any point (`Run.mono`) instead of being pushed to the
end.

The judgment is built on `BigStepB`, not on `BigStep`: one derivation
carries functional correctness, cost and the value bound together, so a
user proves one thing where the alternative — a `BigStep` derivation
plus a separately established bound on the values of the same run —
would have them build the same derivation twice and then argue that the
two are the same. Where a plain-semantics fact is wanted, it is
projected out by `BigStepB.bigStep` (`Run.bigStep` here); that is how
`Run.out_eq` is proved.

The bound is not an extra hypothesis on any rule. Every rule already
asks for the value of the expression it evaluates, and it asks for it in
the bounded form `e.evalB B σ = some v`; the `simp` lemmas of the first
sections turn such a goal, on concrete syntax, into arithmetic — the
value of the expression and of each of its subexpressions is below `B` —
which is exactly the obligation the design intends and no more.

The loop rule is the only one with content. It takes an invariant `I`
and a **potential** `Φ : Env → ℕ`, and asks that one iteration —
condition test included — pay for itself out of the potential:
`1 + b.size + K + Φ σ' ≤ Φ σ`. Termination and the cost bound then come
out together, because a potential that pays for a nonzero cost is also
a variant; the loop costs at most `Φ σ + 1 + b.size`, the extra term
being the test that fails. Amortized arguments are the reason for the
potential form: a graph scan cannot bound the cost of one outer
iteration by a constant, but it can pay for it out of "queue entries
left plus adjacency slots left". `Run.while_count` is the uniform-cost
special case, an invariant and a variant, for the loops where that
suffices.
-/

namespace Lax808846Proofs.Reasoning

open Lax808846Proofs.Imp Lax808846Proofs.Compile

/-! ### Reading an updated environment

Every rule below produces an environment written as a chain of updates,
and every use reads a variable back out of such a chain. These are the
lemmas that collapse the chain; they are `simp` lemmas, so the reader
of an algorithm proof sees `simp` where a proof against the raw
semantics had explicit `Env.setVar` unfolding at every step. -/

@[simp] theorem vars_setVar (σ : Env) (x : String) (v : ℕ) (y : String) :
    (σ.setVar x v).vars y = if y = x then v else σ.vars y := rfl

@[simp] theorem arrs_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).arrs = σ.arrs := rfl

@[simp] theorem inp_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).inp = σ.inp := rfl

@[simp] theorem out_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).out = σ.out := rfl

@[simp] theorem vars_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).vars = σ.vars := rfl

@[simp] theorem arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    (σ.setArr a i v).arrs b = if b = a then (σ.arrs a).set i v else σ.arrs b := rfl

@[simp] theorem inp_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).inp = σ.inp := rfl

@[simp] theorem out_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).out = σ.out := rfl

/-- A store never changes the length of any array, which is what the
range condition of the next store is about. -/
@[simp] theorem length_arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    ((σ.setArr a i v).arrs b).length = (σ.arrs b).length := by
  rw [arrs_setArr]; split
  · subst_vars; exact List.length_set ..
  · rfl

/-! ### Arrays as functions

An IMP+ array is a list, but an invariant wants to say what is *at*
each position, not what the list is. `arrOf n f` is the array of length
`n` whose entry `i` is `f i`; an invariant then names the function, a
store updates the function at a point, and a read is a function
application. -/

/-- The array of length `n` whose `i`-th entry is `f i`. -/
def arrOf (n : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range n).map f

@[simp] theorem length_arrOf (n : ℕ) (f : ℕ → ℕ) : (arrOf n f).length = n := by
  simp [arrOf]

@[simp] theorem getElem?_arrOf {n i : ℕ} (f : ℕ → ℕ) (h : i < n) :
    (arrOf n f)[i]? = some (f i) := by
  simp [arrOf, h]

/-- An array that has just been created is the constant function: this
is the shape in which `initEnv` hands its arrays over. -/
theorem replicate_eq_arrOf (n v : ℕ) : List.replicate n v = arrOf n (fun _ => v) := by
  simp [arrOf, List.map_const']

/-- Two functions that agree below `n` give the same array: what an
array holds above its own length is not a question. This is what lets a
phase lemma state its result as a *named* function rather than as an
existential over functions that agree where it matters. -/
theorem arrOf_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    arrOf n f = arrOf n g := by
  refine List.ext_getElem (by simp) fun k h₁ _ => ?_
  simp only [arrOf, List.length_map, List.length_range] at h₁
  simp [arrOf, h k h₁]

/-- Reading an entry back out of the list an array is. -/
@[simp] theorem getD_arrOf {n i : ℕ} (f : ℕ → ℕ) (h : i < n) :
    (arrOf n f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, getElem?_arrOf f h]

/-- Storing into an array updates the function it comes from. -/
theorem set_arrOf {n i : ℕ} (f : ℕ → ℕ) (v : ℕ) :
    (arrOf n f).set i v = arrOf n (fun k => if k = i then v else f k) := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  rw [List.getElem_set]
  by_cases hk : k = i
  · subst hk; simp [arrOf]
  · simp [arrOf, hk, Ne.symm hk]

/-! ### Bounded evaluation of concrete syntax

The side condition of every rule below is a bounded evaluation
`e.evalB B σ = some v`. On the concrete syntax of an actual program
these lemmas reduce such a goal to arithmetic: the value of every
subexpression is exhibited, and what is left to prove is that each of
them is below `B`. This is the whole of the value-bound obligation the
pipeline asks for, and it arrives one expression at a time, where the
values are in front of the reader, rather than as a separate pass over
the program. -/

@[simp] theorem evalB_lit_iff {B n v : ℕ} {σ : Env} :
    (Expr.lit n).evalB B σ = some v ↔ v = n ∧ n < B := by
  rw [Expr.evalB, fit_eq_some]

@[simp] theorem evalB_var_iff {B : ℕ} {x : String} {σ : Env} {v : ℕ} :
    (Expr.var x).evalB B σ = some v ↔ v = σ.vars x ∧ σ.vars x < B := by
  rw [Expr.evalB, fit_eq_some]

@[simp] theorem evalB_get_iff {B : ℕ} {a : String} {i : Expr} {σ : Env} {v : ℕ} :
    (Expr.get a i).evalB B σ = some v ↔
      ∃ k, i.evalB B σ = some k ∧ (σ.arrs a)[k]? = some v ∧ v < B := by
  rw [Expr.evalB]
  simp only [Option.bind_eq_some_iff, fit_eq_some]
  constructor
  · rintro ⟨k, hk, u, hu, rfl, hlt⟩; exact ⟨k, hk, hu, hlt⟩
  · rintro ⟨k, hk, hu, hlt⟩; exact ⟨k, hk, v, hu, rfl, hlt⟩

@[simp] theorem evalB_bin_iff {B : ℕ} {op : Bop} {e f : Expr} {σ : Env} {v : ℕ} :
    (Expr.bin op e f).evalB B σ = some v ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ v = op.apply m n ∧ v < B := by
  rw [Expr.evalB]
  simp only [Option.bind_eq_some_iff, fit_eq_some]
  constructor
  · rintro ⟨m, hm, n, hn, rfl, hlt⟩; exact ⟨m, n, hm, hn, rfl, hlt⟩
  · rintro ⟨m, n, hm, hn, rfl, hlt⟩; exact ⟨m, hm, n, hn, rfl, hlt⟩

@[simp] theorem evalB_condEq_iff {B : ℕ} {e f : Expr} {σ : Env} {r : Bool} :
    (Cond.eq e f).evalB B σ = some r ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ r = (m == n) := by
  rw [Cond.evalB]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, n, hm, hn, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩

@[simp] theorem evalB_condLt_iff {B : ℕ} {e f : Expr} {σ : Env} {r : Bool} :
    (Cond.lt e f).evalB B σ = some r ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ r = decide (m < n) := by
  rw [Cond.evalB]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, n, hm, hn, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩

/-! ### Introducing a bounded evaluation

The lemmas above are what `simp` needs; these are what `exact` needs.
The side condition of a rule is `e.evalB B σ = some v` with `v` already
named by the caller, and the side condition of the loop rule is the
weaker `∃ v, b.evalB B σ = some v` — a condition whose two operands
have values has one too, whichever it is. Stated as introduction rules
these are discharged by naming the value of each subexpression and its
bound, which is what a caller has in hand, instead of by first guessing
the truth value of the condition and then unfolding it again. -/

theorem evalB_lit {B n : ℕ} {σ : Env} (h : n < B) : (Expr.lit n).evalB B σ = some n :=
  fit_self h

theorem evalB_var {B : ℕ} {x : String} {σ : Env} (h : σ.vars x < B) :
    (Expr.var x).evalB B σ = some (σ.vars x) := fit_self h

theorem evalB_get {B : ℕ} {a : String} {i : Expr} {σ : Env} {k v : ℕ}
    (hi : i.evalB B σ = some k) (hk : (σ.arrs a)[k]? = some v) (hv : v < B) :
    (Expr.get a i).evalB B σ = some v := by
  rw [Expr.evalB, hi, Option.bind_some, hk, Option.bind_some, fit_self hv]

theorem evalB_bin {B : ℕ} {op : Bop} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : op.apply m n < B) :
    (Expr.bin op e f).evalB B σ = some (op.apply m n) := by
  rw [Expr.evalB, he, Option.bind_some, hf, Option.bind_some, fit_self h]

theorem evalB_condEq {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.eq e f).evalB B σ = some (m == n) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]

theorem evalB_condLt {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.lt e f).evalB B σ = some (decide (m < n)) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]

/-- The `hdef` obligation for the commonest loop condition of all, two
scalars compared: nothing is asked but that both are below the bound. -/
theorem evalB_condLt_vars {B : ℕ} {x y : String} {σ : Env}
    (hx : σ.vars x < B) (hy : σ.vars y < B) :
    ∃ v, (Cond.lt (.var x) (.var y)).evalB B σ = some v :=
  ⟨_, evalB_condLt (evalB_var hx) (evalB_var hy)⟩

/-! ### Counting the size of concrete syntax

An algorithm proof should never be told what a concrete expression
costs; with these the cost of a straight-line block is arithmetic on
numerals. The nine named operators get a lemma each alongside the one
for `bin`, so that a cost computation on a program written with the
abbreviations is simplified by lemmas carrying the same names. -/

@[simp] theorem size_lit (n : ℕ) : (Expr.lit n).size = 1 := rfl

@[simp] theorem size_var (x : String) : (Expr.var x).size = 1 := rfl

@[simp] theorem size_get (a : String) (i : Expr) : (Expr.get a i).size = i.size + 1 := rfl

@[simp] theorem size_bin (op : Bop) (e f : Expr) :
    (Expr.bin op e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_add (e f : Expr) : (Expr.add e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_sub (e f : Expr) : (Expr.sub e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_mul (e f : Expr) : (Expr.mul e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_div (e f : Expr) : (Expr.div e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_and (e f : Expr) : (Expr.and e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_or (e f : Expr) : (Expr.or e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_xor (e f : Expr) : (Expr.xor e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_shiftl (e f : Expr) : (Expr.shiftl e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_shiftr (e f : Expr) : (Expr.shiftr e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_condEq (e f : Expr) : (Cond.eq e f).size = e.size + f.size + 1 := rfl

@[simp] theorem size_condLt (e f : Expr) : (Cond.lt e f).size = e.size + f.size + 1 := rfl

/-! ### The bounded judgment -/

theorem Run.of_bigStepB {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ} (h : BigStepB B c σ σ' k) :
    Run B c σ σ' k := ⟨k, le_rfl, h⟩

/-- The plain semantics underneath a `Run`, for the facts that are
about the run and not about the bound. -/
theorem Run.bigStep {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K) :
    ∃ k ≤ K, BigStep c σ σ' k := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk, hbs.bigStep⟩

/-- Slack may be taken at any point in a proof, not only at the end. -/
theorem Run.mono {B : ℕ} {c : Com} {σ σ' : Env} {K K' : ℕ} (h : Run B c σ σ' K) (hK : K ≤ K') :
    Run B c σ σ' K' := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk.trans hK, hbs⟩

theorem Run.skip {B : ℕ} {σ : Env} : Run B .skip σ σ 1 := .of_bigStepB .skip

theorem Run.assign {B : ℕ} {σ : Env} {x : String} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) :
    Run B (.assign x e) σ (σ.setVar x v) (1 + e.size) := .of_bigStepB (.assign h)

theorem Run.store {B : ℕ} {σ : Env} {a : String} {i e : Expr} {idx v : ℕ}
    (hi : i.evalB B σ = some idx) (he : e.evalB B σ = some v)
    (hidx : idx < (σ.arrs a).length) :
    Run B (.store a i e) σ (σ.setArr a idx v) (1 + i.size + e.size) :=
  .of_bigStepB (.store hi he hidx)

theorem Run.read {B : ℕ} {σ : Env} {x : String} {v : ℕ} {rest : List ℕ}
    (h : σ.inp = v :: rest) :
    Run B (.read x) σ { σ.setVar x v with inp := rest } 1 := .of_bigStepB (.read h)

theorem Run.write {B : ℕ} {σ : Env} {e : Expr} {v : ℕ} (h : e.evalB B σ = some v) :
    Run B (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size) := .of_bigStepB (.write h)

theorem Run.seq {B : ℕ} {c d : Com} {σ σ' σ'' : Env} {K K' : ℕ}
    (h : Run B c σ σ' K) (h' : Run B d σ' σ'' K') : Run B (.seq c d) σ σ'' (K + K') := by
  obtain ⟨k, hk, hbs⟩ := h
  obtain ⟨k', hk', hbs'⟩ := h'
  exact ⟨k + k', by omega, .seq hbs hbs'⟩

theorem Run.ite_true {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some true) (h : Run B c σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_true hb hbs⟩

theorem Run.ite_false {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some false) (h : Run B d σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_false hb hbs⟩

theorem Run.while_false {B : ℕ} {b : Cond} {c : Com} {σ : Env}
    (hb : b.evalB B σ = some false) : Run B (.while b c) σ σ (1 + b.size) :=
  .of_bigStepB (.while_false hb)

/-! ### The loop rule -/

/-- **The while rule.** Given an invariant `I` whose condition always
evaluates below the bound, and a potential `Φ` out of which one
iteration — the condition test included — pays for itself, the loop
terminates in a state that still satisfies `I` and fails the condition,
at a cost of at most `Φ σ + 1 + b.size`.

Termination is not a separate obligation: an iteration costs at least
one unit, so a potential that pays for it strictly decreases. The
potential form is what makes amortized bounds direct — the cost of a
single iteration need not be bounded at all, only the total.

The conclusion bounds the cost by the potential *drop*, not by the
potential at entry. That is what lets one loop's leftover potential pay
for what happens after it: a nested search whose outer sweep and inner
searches draw on the same budget could not be assembled from the weaker
form, since the outer proof would have to count the inner potential
twice. -/
theorem Run.while_potential {B : ℕ} {b : Cond} {c : Com} (I : Env → Prop) (Φ : Env → ℕ)
    (hdef : ∀ σ, I σ → ∃ v, b.evalB B σ = some v)
    (hstep : ∀ σ, I σ → b.evalB B σ = some true →
      ∃ σ' K, Run B c σ σ' K ∧ I σ' ∧ 1 + b.size + K + Φ σ' ≤ Φ σ)
    {σ : Env} (hI : I σ) :
    ∃ σ' K, Run B (.while b c) σ σ' K ∧ I σ' ∧ b.evalB B σ' = some false ∧
      K + Φ σ' ≤ Φ σ + 1 + b.size := by
  suffices H : ∀ n σ, I σ → Φ σ ≤ n →
      ∃ σ' K, Run B (.while b c) σ σ' K ∧ I σ' ∧ b.evalB B σ' = some false ∧
        K + Φ σ' ≤ Φ σ + 1 + b.size from H (Φ σ) σ hI le_rfl
  clear hI σ
  intro n
  induction n with
  | zero =>
      intro σ hI hΦ
      obtain ⟨v, hv⟩ := hdef σ hI
      cases v with
      | false => exact ⟨σ, _, Run.while_false hv, hI, hv, by omega⟩
      | true =>
          obtain ⟨σ₁, K, hrun, _, hpay⟩ := hstep σ hI hv
          omega
  | succ n ih =>
      intro σ hI hΦ
      obtain ⟨v, hv⟩ := hdef σ hI
      cases v with
      | false => exact ⟨σ, _, Run.while_false hv, hI, hv, by omega⟩
      | true =>
          obtain ⟨σ₁, K, hrun, hI₁, hpay⟩ := hstep σ hI hv
          obtain ⟨σ', K', hrun', hI', hfalse, hpay'⟩ := ih σ₁ hI₁ (by omega)
          obtain ⟨k, hk, hbs⟩ := hrun
          obtain ⟨k', hk', hbs'⟩ := hrun'
          exact ⟨σ', 1 + b.size + k + k', ⟨1 + b.size + k + k', le_rfl,
            .while_true hv hbs hbs'⟩, hI', hfalse, by omega⟩

/-! ### The one frame condition that is worth having generically

A phase lemma states its own frame conditions on the variables and
arrays it touches, because those differ from phase to phase. The output
tape is the exception: almost every phase leaves it alone, and it is
syntactically evident which ones do. So it is stated once, for all
commands that contain no `write`, and no invariant has to carry it. -/

/-- The command contains no `write`. -/
def _root_.Lax808846Proofs.Imp.Com.NoWrite : Com → Prop
  | .skip => True
  | .assign _ _ => True
  | .store _ _ _ => True
  | .read _ => True
  | .write _ => False
  | .seq c d => c.NoWrite ∧ d.NoWrite
  | .ite _ c d => c.NoWrite ∧ d.NoWrite
  | .while _ c => c.NoWrite

/-- `skip` contains no `write`.

The statement is the trivial case and is not what the lemma is for: the
`simp` in its proof creates the equation lemmas of `NoWrite` — and the
splitter of its match — *in this package*. They are created on first
use, in the module that uses them, and the use is `simp [Com.NoWrite]`
in whatever algorithm proof invokes `BigStep.out_eq`; done there, in
another package, it leaves that package holding declarations named
under `Lax808846Proofs`, which the archive's namespace rule rejects. Asking
here is enough: every later `simp [Com.NoWrite]` finds the equations
among its imports and creates nothing. -/
theorem _root_.Lax808846Proofs.Imp.Com.noWrite_skip : Com.skip.NoWrite := by
  simp [Com.NoWrite]

/-- A command that contains no `write` leaves the output tape alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.out_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) : c.NoWrite → σ'.out = σ.out := by
  induction h with
  | skip => intro _; rfl
  | assign _ => intro _; rfl
  | store _ _ _ => intro _; rfl
  | seq _ _ ih ih' => intro hc; rw [ih' hc.2, ih hc.1]
  | ite_true _ _ ih => intro hc; exact ih hc.1
  | ite_false _ _ ih => intro hc; exact ih hc.2
  | while_true _ _ _ ih ih' => intro hc; rw [ih' hc, ih hc]
  | while_false _ => intro _; rfl
  | read _ => intro _; rfl
  | write _ => intro hc; exact absurd hc not_false

theorem Run.out_eq {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hc : c.NoWrite) : σ'.out = σ.out := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.out_eq hc

end Lax808846Proofs.Reasoning

end SourceModule81

-- Lax808846Proofs.Transfer
section SourceModule82

/-!
The boundary: from an IMP+ run to a statement about the machine.

This is the one theorem an algorithm proof ends with, and the only
place where the word length appears. Everything below it — the value
bound, the compiler, the layout invariant, the machine — has been
discharged once and for all; what a user brings is a single predicate
about their own program.

`Solves L c D f B K` is that predicate: the command `c` compiles under
the layout `L`, every entry of an admissible input is below the bound,
and on every admissible input the command runs to an environment whose
output tape is the value of `f`, at a cost of at most `K`, every value
it produces staying below the bound. Nothing in it mentions `w`, the
machine, or the compiler.

The bound `B` and the cost `K` are functions of the input, and that is
what makes the word-length hypothesis of the conclusion sayable in the
style of the concept: an algorithm's values are bounded in terms of what
it read — `c * (n + 1)` for a graph on `n` vertices — so the hypothesis
that comes out is `∀ x ∈ D, L.span (B x) ≤ 2 ^ w`, an explicit
inequality against `2 ^ w` with the constant written in. A program whose
values are bounded outright uses a constant function and loses nothing.

The cost is separated from the conclusion's time bound by one
inequality, `L.const * K x + 1 ≤ T x`, so that a statement may be made at a
round constant instead of at whatever the cost model happens to add up
to; `Solves.computesInTime` is the version that takes the product plus the final `halt` as it comes.
-/

namespace Lax808846Proofs.Transfer

open Lax808846.Ram Lax808846.RamComputes Lax808846Proofs.Imp Lax808846Proofs.Compile

open Lax808846Proofs.Simulation Lax808846Proofs.Reasoning

/-- The obligation the pipeline asks of one program: `c` compiles under
`L`, admissible inputs have entries below `B`, and on an admissible
input `c` runs to output `f x` at cost at most `K x` with every value
below `B x`. This is stated entirely in IMP+; the word length, the
machine and the compiler do not occur. -/
structure Solves (L : Layout) (c : Com) (D : Set (List ℕ)) (f : List ℕ → List ℕ)
    (B K : List ℕ → ℕ) : Prop where
  /-- Every name the command mentions is in the layout. -/
  ok : Com.Ok L c
  /-- Admissible inputs fit under the bound. -/
  inp : ∀ x ∈ D, ∀ v ∈ x, v < B x
  /-- On an admissible input the command computes `f`, within the cost
  and under the bound. The declared array lengths are chosen per input:
  an algorithm sizes its arrays by what it reads, and the compiled
  program does not represent them at all. -/
  run : ∀ x ∈ D, ∃ (ext : String → ℕ) (σ' : Env),
    Run (B x) c (initEnv ext x) σ' (K x) ∧ σ'.out = f x

/-- **The transfer theorem.** A program that solves a problem in IMP+
within cost `K` and values below `B` compiles to a machine program that
computes the same function within `T`, at every word length at which the
layout and the bound fit — provided `L.const` machine steps per unit of
IMP+ cost, plus the final `halt`, stay within `T`. -/
theorem computesInTime_of_solves {L : Layout} {c : Com} {D : Set (List ℕ)}
    {f : List ℕ → List ℕ} {B K T : List ℕ → ℕ} {w : ℕ}
    (h : Solves L c D f B K) (hfit : ∀ x ∈ D, L.FitsWords (B x) w)
    (hT : ∀ x ∈ D, L.const * K x + 1 ≤ T x) :
    ComputesInTime w (compileProgram L c) D f T := by
  intro x hx
  obtain ⟨ext, σ', ⟨k, hk, hbs⟩, hout⟩ := h.run x hx
  obtain ⟨t, ht, hrun⟩ := compileProgram_runsTo (hfit x hx) h.ok (h.inp x hx) hbs
  exact ⟨t, ht.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) 1).trans (hT x hx)), hout ▸ hrun⟩

end Lax808846Proofs.Transfer

end SourceModule82

-- Lax808846Proofs.Frame
section SourceModule83

/-!
The frame rule: what a run *cannot* have changed, read off its syntax.

Almost every statement about a phase of an algorithm is half functional
and half negative. The functional half says what the phase computed; the
negative half says that everything else is where it was. Written by
hand, the negative half is a universally quantified conjunct per lemma —
`∀ y, y ≠ "ro" → y ≠ "cnted" → ρ'.vars y = ρ.vars y` — which the caller
then has to destructure again at every use, and which has to be
re-established by hand every time two phases are composed.

It need not be written at all. Which scalars a command may assign to,
which arrays it may store into, and whether it touches the input tape
are all *syntactic*, and the environment of `Imp` is aliasing-free, so
the syntactic answer is the true one. This file computes the three
answers as `Com.wvars`, `Com.warrs` and `Com.reads`, and proves the
three frame theorems by the induction that `BigStep.out_eq` already
does for the output tape.

A call site then pays `by decide` — or `by simp`, which is faster on
long lists of string literals — against the concrete syntax of its own
program, in place of carrying and destructuring a quantified hypothesis.
The four `Env` fields are covered uniformly: `vars` by `Run.frame_var`,
`arrs` by `Run.frame_arr`, `inp` by `Run.frame_inp` and `out` by
`Run.out_eq` of `Reasoning`, whose `Com.NoWrite` is the same idea
predating this file.

The lists are over-approximations, deliberately: `wvars` of an `ite`
unions both branches rather than asking which one runs, and `while`
takes its body's whether or not the loop turns at all. A frame condition
is wanted for names the command never mentions, and for those the crude
answer is already exact.
-/

namespace Lax808846Proofs.Imp

/-- The command contains a `read`, so it may consume the input tape. -/
def Com.reads : Com → Prop
  | .skip => False
  | .assign _ _ => False
  | .store _ _ _ => False
  | .seq c d => c.reads ∨ d.reads
  | .ite _ c d => c.reads ∨ d.reads
  | .while _ c => c.reads
  | .read _ => True
  | .write _ => False

/-- `Com.reads` is decided by the same recursion that defines it, so a
call site discharges `¬ c.reads` on concrete syntax by `decide`. -/
def Com.decReads : (c : Com) → Decidable c.reads
  | .skip => decidable_of_iff False (by rw [Com.reads])
  | .assign _ _ => decidable_of_iff False (by rw [Com.reads])
  | .store _ _ _ => decidable_of_iff False (by rw [Com.reads])
  | .seq c d =>
      have := c.decReads
      have := d.decReads
      decidable_of_iff (c.reads ∨ d.reads) (by rw [Com.reads])
  | .ite _ c d =>
      have := c.decReads
      have := d.decReads
      decidable_of_iff (c.reads ∨ d.reads) (by rw [Com.reads])
  | .while _ c =>
      have := c.decReads
      decidable_of_iff c.reads (by rw [Com.reads])
  | .read _ => decidable_of_iff True (by rw [Com.reads])
  | .write _ => decidable_of_iff False (by rw [Com.reads])

/-! ### Equation lemmas, materialized here

`Com.wvars`, `Com.warrs` and `Com.reads` are defined by `match`, so
their equation lemmas and match splitters are created on first use.
Downstream a first use is `simp [Com.wvars]` inside some algorithm
proof, and creating them there leaves *that* package holding
declarations named under `Lax808846Proofs`, which the archive's namespace
rule rejects. These three trivial statements ask for them here; every
later `simp` finds them among its imports and creates nothing. This is
the standing kit rule, and it applies to every match-defined function
this kit ever exports. -/

@[simp] theorem Com.wvars_skip : Com.skip.wvars = [] := by simp [Com.wvars]

@[simp] theorem Com.warrs_skip : Com.skip.warrs = [] := by simp [Com.warrs]

@[simp] theorem Com.not_reads_skip : ¬ Com.skip.reads := by simp [Com.reads]

end Lax808846Proofs.Imp

namespace Lax808846Proofs.Reasoning

open Lax808846Proofs.Imp

/-! ### The three frame theorems

Each is the induction of `BigStep.out_eq`, driven by the syntactic
over-approximation instead of by a hand-written predicate. They are
stated on `BigStep` — where the induction lives — and then on `Run`,
which is what an algorithm proof has in hand. -/

/-- A run leaves every scalar the command cannot assign to alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.vars_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) {y : String} (hy : y ∉ c.wvars) : σ'.vars y = σ.vars y := by
  induction h with
  | skip => rfl
  | assign _ => simp only [Com.wvars, List.mem_singleton] at hy; simp [Env.setVar, hy]
  | store _ _ _ => rfl
  | seq _ _ ih ih' =>
      simp only [Com.wvars, List.mem_append, not_or] at hy
      rw [ih' hy.2, ih hy.1]
  | ite_true _ _ ih => simp only [Com.wvars, List.mem_append, not_or] at hy; exact ih hy.1
  | ite_false _ _ ih => simp only [Com.wvars, List.mem_append, not_or] at hy; exact ih hy.2
  | while_true _ _ _ ih ih' =>
      simp only [Com.wvars] at hy
      rw [ih' (by simpa [Com.wvars] using hy), ih hy]
  | while_false _ => rfl
  | read _ => simp only [Com.wvars, List.mem_singleton] at hy; simp [Env.setVar, hy]
  | write _ => rfl

/-- A run leaves every array the command cannot store into alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.arrs_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) {a : String} (ha : a ∉ c.warrs) : σ'.arrs a = σ.arrs a := by
  induction h with
  | skip => rfl
  | assign _ => rfl
  | store _ _ _ => simp only [Com.warrs, List.mem_singleton] at ha; simp [Env.setArr, ha]
  | seq _ _ ih ih' =>
      simp only [Com.warrs, List.mem_append, not_or] at ha
      rw [ih' ha.2, ih ha.1]
  | ite_true _ _ ih => simp only [Com.warrs, List.mem_append, not_or] at ha; exact ih ha.1
  | ite_false _ _ ih => simp only [Com.warrs, List.mem_append, not_or] at ha; exact ih ha.2
  | while_true _ _ _ ih ih' =>
      simp only [Com.warrs] at ha
      rw [ih' (by simpa [Com.warrs] using ha), ih ha]
  | while_false _ => rfl
  | read _ => rfl
  | write _ => rfl

/-- A run of a command containing no `read` leaves the input tape
alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.inp_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) (hr : ¬ c.reads) : σ'.inp = σ.inp := by
  induction h with
  | skip => rfl
  | assign _ => rfl
  | store _ _ _ => rfl
  | seq _ _ ih ih' =>
      simp only [Com.reads, not_or] at hr
      rw [ih' hr.2, ih hr.1]
  | ite_true _ _ ih => simp only [Com.reads, not_or] at hr; exact ih hr.1
  | ite_false _ _ ih => simp only [Com.reads, not_or] at hr; exact ih hr.2
  | while_true _ _ _ ih ih' =>
      simp only [Com.reads] at hr
      rw [ih' (by simpa [Com.reads] using hr), ih hr]
  | while_false _ => rfl
  | read _ => exact absurd (by rw [Com.reads]; trivial) hr
  | write _ => rfl

/-- **The frame rule for scalars.** A name outside `c.wvars` has the
value it had. On concrete syntax the hypothesis is `by decide`.

The name is explicit: these are used inside `rw` chains, where the
alternative is an `(y := _)` at every step. -/
theorem Run.frame_var {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (y : String) (hy : y ∉ c.wvars) : σ'.vars y = σ.vars y := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.vars_eq hy

/-- **The frame rule for arrays.** -/
theorem Run.frame_arr {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (a : String) (ha : a ∉ c.warrs) : σ'.arrs a = σ.arrs a := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.arrs_eq ha

/-- **The frame rule for the input tape.** -/
theorem Run.frame_inp {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (hr : ¬ c.reads) : σ'.inp = σ.inp := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.inp_eq hr

end Lax808846Proofs.Reasoning

end SourceModule83

-- Lax808846Proofs.Spec
section SourceModule84

/-!
Specifications: what a phase of a program does, as an object that
composes.

`Run` is a judgment about *one* pair of environments. A phase lemma
written directly in it has to be stated as an existential — "there are
`ρ'` and `K` with `Run B c ρ ρ' K` and `K ≤ 30` and these frame
conditions and this disjunction of cases" — and composing two of them is
`obtain` on the first, `obtain` on the second, and a hand-assembled
`refine` for the result. Every phase lemma in the repo has that shape,
and every use of one pays for it twice: once to take the existential
apart, once to put the successor back together.

`Spec B P c Q K` packages the same content as a *predicate on the
program*: from any state satisfying `P`, the command `c` runs to a state
standing in relation `Q` to it, at a cost of at most `K`. The
existential moves inside the definition, and with it the `obtain`s: two
phases compose by `Spec.seq`, which is a term, not a tactic block.

Three decisions are worth stating, since they are what make the
interface fit this repo rather than a textbook.

* **`Q` is relational.** A phase lemma says `ρ'.vars "ro" = ρ.vars "ro"
  + 1`, not `ρ'.vars "ro" = 7`; a postcondition that could not mention
  the initial environment would force every such statement through an
  auxiliary variable. So `Q : Env → Env → Prop`, initial environment
  first.
* **The cost is one number, an upper bound.** It rides in the `Run`,
  where it is already an upper bound, so `Spec.mono` is slack-taking and
  nothing else. Loops whose cost is amortized state their potential in
  the loop rule and export a constant, which is what the phase lemmas of
  the repo already do.
* **`B` is a parameter of the whole interface**, not an implicit
  argument recovered from the goal. `B` occurs in no hypothesis that
  determines it — a phase lemma with no `< B` side condition left it
  entirely undetermined and the caller had to write `(B := B)` by
  hand. In a `Spec` it is the first explicit argument.

The frame rule of `Frame.lean` enters through `Spec.frame`, which
strengthens any specification with the four frame conditions its command
allows, read off the syntax. A composed phase therefore never
re-establishes a frame condition: it inherits one for the `seq` it is.
-/

namespace Lax808846Proofs.Reasoning

open Lax808846Proofs.Imp

variable {B : ℕ} {P P' : Env → Prop} {Q Q' R : Env → Env → Prop} {c d : Com} {K K' : ℕ}

/-- Using a specification: it is a function, so this is definitional,
but naming it keeps `Spec` opaque at the call sites that do not need to
know how it is built. -/
theorem Spec.run (h : Spec B P c Q K) {σ : Env} (hσ : P σ) :
    ∃ σ', Run B c σ σ' K ∧ Q σ σ' := h σ hσ

/-! ### The structural rules -/

/-- Slack in the cost. -/
theorem Spec.mono (h : Spec B P c Q K) (hK : K ≤ K') : Spec B P c Q K' := by
  intro σ hσ
  obtain ⟨σ', hr, hq⟩ := h σ hσ
  exact ⟨σ', hr.mono hK, hq⟩

/-- **The rule of consequence**: strengthen the precondition, weaken the
postcondition, loosen the cost. The postcondition may be weakened using
the precondition, which is what a relational `Q` usually needs. -/
theorem Spec.conseq (h : Spec B P c Q K) (hP : ∀ σ, P' σ → P σ)
    (hQ : ∀ σ σ', P' σ → Q σ σ' → Q' σ σ') (hK : K ≤ K') : Spec B P' c Q' K' := by
  intro σ hσ
  obtain ⟨σ', hr, hq⟩ := h σ (hP σ hσ)
  exact ⟨σ', hr.mono hK, hQ σ σ' hσ hq⟩

/-- Strengthening the precondition alone. -/
theorem Spec.pre (h : Spec B P c Q K) (hP : ∀ σ, P' σ → P σ) : Spec B P' c Q K :=
  h.conseq hP (fun _ _ _ hq => hq) le_rfl

/-- Weakening the postcondition alone. -/
theorem Spec.post (h : Spec B P c Q K) (hQ : ∀ σ σ', P σ → Q σ σ' → Q' σ σ') :
    Spec B P c Q' K :=
  h.conseq (fun _ hσ => hσ) hQ le_rfl

/-- **The frame rule.** Any specification also says that the command
left alone every scalar it cannot assign to, every array it cannot store
into, the input tape if it contains no `read`, and the output tape if it
contains no `write`. Nothing is asked of the caller: the four facts are
read off the syntax of `c` by `Frame.lean`, and a call site discharges
`y ∉ c.wvars` by `decide`.

This is what makes composition cheap. The `seq` of two phases inherits
the frame of the `seq`, so a phase that touches only the marks does not
have to re-establish anything about the stack. -/
theorem Spec.frame (h : Spec B P c Q K) :
    Spec B P c (fun σ σ' => Q σ σ' ∧
      (∀ y, y ∉ c.wvars → σ'.vars y = σ.vars y) ∧
      (∀ a, a ∉ c.warrs → σ'.arrs a = σ.arrs a) ∧
      (¬ c.reads → σ'.inp = σ.inp) ∧
      (c.NoWrite → σ'.out = σ.out)) K := by
  intro σ hσ
  obtain ⟨σ', hr, hq⟩ := h σ hσ
  exact ⟨σ', hr, hq, fun y hy => hr.frame_var y hy, fun a ha => hr.frame_arr a ha,
    fun hc => hr.frame_inp hc, fun hc => hr.out_eq hc⟩

/-! ### The rules of the language -/

/-- An assignment, with the value named as a function of the state the
caller is in. -/
theorem Spec.assign {x : String} {e : Expr} {f : Env → ℕ}
    (h : ∀ σ, P σ → e.evalB B σ = some (f σ)) :
    Spec B P (.assign x e) (fun σ σ' => σ' = σ.setVar x (f σ)) (1 + e.size) :=
  fun σ hσ => ⟨_, Run.assign (h σ hσ), rfl⟩

/-! The two tape operations. Both are stated the way `assign` and
`store` are — the caller names what the operation moves as a function of
the state it is in — and both are relational in the tape they touch,
since a phase says how the tape it was handed *changed*, never what it
is. -/

/-- **Sequencing**, the rule the interface exists for. `hmid` says the
first phase lands in the second's precondition, `hpost` composes the two
relations into the one wanted; neither mentions a `Run`, and the result
is a term. -/
theorem Spec.seq (h : Spec B P c Q K) (h' : Spec B P' d Q' K')
    (hmid : ∀ σ σ', P σ → Q σ σ' → P' σ')
    (hpost : ∀ σ σ' σ'', P σ → Q σ σ' → Q' σ' σ'' → R σ σ'') :
    Spec B P (.seq c d) R (K + K') := by
  intro σ hσ
  obtain ⟨σ', hr, hq⟩ := h σ hσ
  obtain ⟨σ'', hr', hq'⟩ := h' σ' (hmid σ σ' hσ hq)
  exact ⟨σ'', hr.seq hr', hpost σ σ' σ'' hσ hq hq'⟩

/-! ### The loop rules

`Run.while_potential` stays the primitive: its step obligation carries
an existential cost, which is exactly what an amortized loop needs and
what a `Spec`'s fixed `K` cannot express. What the rules here add is the
packaging — the loop's own cost, which depends on the state it starts
in, is discharged against `K` once, by the caller, at the top. -/

/-- **The loop, with a potential.** The step obligation is
`Run.while_potential`'s, unchanged. The conclusion is a `Spec`: the
caller bounds the potential at entry by `K` and never mentions it
again. -/
theorem Spec.while_potential {b : Cond} (I : Env → Prop) (Φ : Env → ℕ)
    (hdef : ∀ σ, I σ → ∃ v, b.evalB B σ = some v)
    (hstep : ∀ σ, I σ → b.evalB B σ = some true →
      ∃ σ' K, Run B c σ σ' K ∧ I σ' ∧ 1 + b.size + K + Φ σ' ≤ Φ σ)
    (hPI : ∀ σ, P σ → I σ) (hK : ∀ σ, P σ → Φ σ + 1 + b.size ≤ K) :
    Spec B P (.while b c) (fun _ σ' => I σ' ∧ b.evalB B σ' = some false) K := by
  intro σ hσ
  obtain ⟨σ', K₀, hr, hI, hfalse, hpay⟩ := Run.while_potential I Φ hdef hstep (hPI σ hσ)
  exact ⟨σ', hr.mono (by have := hK σ hσ; omega), hI, hfalse⟩

/-! ### Reading a comparison of two scalars

The loop condition of every scan in the repo is `x < m` on two scalars.
These say what its truth and its falsity mean, which `Spec.forRange`
needs and which every hand-written loop proof was re-deriving. -/

/-- What the truth of `x < y` says. -/
theorem lt_of_condLt_true {B : ℕ} {x y : String} {ρ : Env}
    (h : (Cond.lt (.var x) (.var y)).evalB B ρ = some true) : ρ.vars x < ρ.vars y := by
  simp only [evalB_condLt_iff, evalB_var_iff] at h
  obtain ⟨a, b, ⟨rfl, -⟩, ⟨rfl, -⟩, hr⟩ := h
  simpa using hr.symm

/-- And what its falsity says. -/
theorem le_of_condLt_false {B : ℕ} {x y : String} {ρ : Env}
    (h : (Cond.lt (.var x) (.var y)).evalB B ρ = some false) : ρ.vars y ≤ ρ.vars x := by
  simp only [evalB_condLt_iff, evalB_var_iff] at h
  obtain ⟨a, b, ⟨rfl, -⟩, ⟨rfl, -⟩, hr⟩ := h
  have := hr.symm
  simp only [decide_eq_false_iff_not, not_lt] at this
  exact this

/-- **The counted scan**, `while x < m do c` where the body moves `x` up
by one and `m` holds `N` throughout. This is the shape of every flat
pass in the repo, and here it costs neither a potential nor a variant:
the caller owes a body specification and the two bounds `x ≤ N` and
`x, m < B` that the invariant already carries.

The postcondition is the one the caller wants after a scan — the
invariant, with the counter *at* the bound, rather than a failed
condition to be read again.

The two counter names and the cost are **explicit**, because nothing but
the conclusion determines them: a use whose result is consumed by an
`obtain` has no expected type, so with `x` and `m` implicit the
invariant's own hypotheses — `∀ σ, I σ → σ.vars x < B` — are asked to
elaborate against a metavariable and fail. `B`, `P` and `c` stay
implicit; the body specification determines all three. -/
theorem Spec.forRange (x m : String) (I : Env → Prop) (N Kb K : ℕ)
    (hxB : ∀ σ, I σ → σ.vars x < B) (hmB : ∀ σ, I σ → σ.vars m < B)
    (hm : ∀ σ, I σ → σ.vars m = N) (hxN : ∀ σ, I σ → σ.vars x ≤ N)
    (hbody : Spec B (fun σ => I σ ∧ σ.vars x < N) c
      (fun σ σ' => I σ' ∧ σ'.vars x = σ.vars x + 1) Kb)
    (hPI : ∀ σ, P σ → I σ) (hK : ∀ σ, P σ → (Kb + 4) * (N - σ.vars x) + 4 ≤ K) :
    Spec B P (.while (.lt (.var x) (.var m)) c) (fun _ σ' => I σ' ∧ σ'.vars x = N) K := by
  have hsize : (Cond.lt (Expr.var x) (Expr.var m)).size = 3 := by simp
  refine ((Spec.while_potential (b := .lt (.var x) (.var m)) (c := c) I
    (fun σ => (Kb + 4) * (N - σ.vars x))
    (fun σ hI => evalB_condLt_vars (hxB σ hI) (hmB σ hI)) ?_ hPI ?_).post ?_)
  · intro σ hI hv
    have hlt : σ.vars x < N := by
      have := lt_of_condLt_true hv
      rw [hm σ hI] at this
      exact this
    obtain ⟨σ', hr, hI', hx'⟩ := hbody σ ⟨hI, hlt⟩
    refine ⟨σ', Kb, hr, hI', ?_⟩
    show 1 + 3 + Kb + (Kb + 4) * (N - σ'.vars x) ≤ (Kb + 4) * (N - σ.vars x)
    have hdrop : N - σ'.vars x + 1 = N - σ.vars x := by rw [hx']; omega
    exact le_of_eq (by rw [← hdrop]; ring)
  · intro σ hσ
    show (Kb + 4) * (N - σ.vars x) + 1 + 3 ≤ K
    have h := hK σ hσ
    have hre : (Kb + 4) * (N - σ.vars x) + 1 + 3 = (Kb + 4) * (N - σ.vars x) + 4 := by ring
    rw [hre]
    exact h
  · intro σ σ' _ hq
    refine ⟨hq.1, ?_⟩
    have := le_of_condLt_false hq.2
    have h₁ := hm σ' hq.1
    have h₂ := hxN σ' hq.1
    omega

/-- **The counted scan from zero**, `x := 0; while x < m do c`, which is
what a flat pass over an array is actually written as: `Spec.forRange`
starts wherever the counter happens to stand, and every site in the repo
starts it at zero on the line before.

Nothing is asked about the initial state but that the invariant holds
once the counter has been zeroed — which is where a caller's "the array
is the right length and nothing of it is filled in yet" goes. The two
bounds `Spec.forRange` wants of the counter follow from `N < B` and the
invariant's own `x ≤ N` and `m = N`, so a counter phase owes neither;
and the cost is not a parameter but a *result*, `(Kb + 4) · N + 6`, the
loop's `(Kb + 4) · N + 4` plus the two the initialisation costs.

A caller whose precondition is not literally this one composes with
`Spec.pre`; there is deliberately no `P` and no `K` to be left
undetermined here. -/
theorem Spec.forRangeZero (x m : String) (I : Env → Prop) (N Kb : ℕ) (hNB : N < B)
    (hxN : ∀ σ, I σ → σ.vars x ≤ N) (hm : ∀ σ, I σ → σ.vars m = N)
    (hbody : Spec B (fun σ => I σ ∧ σ.vars x < N) c
      (fun σ σ' => I σ' ∧ σ'.vars x = σ.vars x + 1) Kb) :
    Spec B (fun σ => I (σ.setVar x 0))
      (.seq (.assign x (.lit 0)) (.while (.lt (.var x) (.var m)) c))
      (fun _ σ' => I σ' ∧ σ'.vars x = N) ((Kb + 4) * N + 6) := by
  intro σ hσ
  obtain ⟨σ', hrun, hI', hxN'⟩ :=
    (Spec.forRange x m I N Kb ((Kb + 4) * N + 4)
      (fun _ hτ => lt_of_le_of_lt (hxN _ hτ) hNB) (fun _ hτ => hm _ hτ ▸ hNB) hm hxN hbody
      (fun _ h => h)
      (fun _ _ => Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) 4)).run hσ
  exact ⟨σ', (Run.seq (Run.assign (v := 0) (by simp; omega)) hrun).mono (by simp; omega),
    hI', hxN'⟩

end Lax808846Proofs.Reasoning

end SourceModule84

-- Lax808846Proofs.Tactic
section SourceModule85

/-!
`run_vcg`: symbolic execution of a concrete `Com`, as a tactic.

A straight-line block of IMP+ is proved by hand the same way every time.
Apply `Run.assign` or `Run.store`, exhibit the value of the expression
one subexpression at a time, prove each of those values below `B`, chain
the pieces with `Run.seq`, split on every `ite`, and finish with
`Run.mono` against the cost the statement announces. Done by hand, a
five-line block costs twenty lines of proof and a seven-line block
fifty. None of it is mathematics.

`run_vcg` does the walk. What is left for the reader is exactly the two
things the walk cannot know: what the block *computed* — one goal per
control-flow path, in the environment the path ends in — and, where the
precondition is not literally a hypothesis, why each value stayed below
the bound.

Three implementation decisions are what make it usable.

* **The derivation is a `have` chain, not one term.** Every atomic run
  and every combination is `assert`ed as a named hypothesis and the
  consumed pieces are cleared. A single nested `Run.seq`/`Run.ite`
  application over a chain of `setVar`-bound environments blows the whnf
  heartbeat limit — this was learned the hard way — and the chain also
  keeps the local context of the goals the user sees down to a single
  `Run`.
* **The value bound is discharged where it arises, or deferred.** Each
  `_ < B` obligation is tried with `omega`, then with `simp` followed by
  `omega`, against the precondition as it stands at that point of the
  walk. What neither closes is handed back as a goal, in the branch it
  came from, with that branch's case hypotheses in scope — which is what
  a bound like `ρ.vars "cnted" = 0 → ρ.vars "u" < ρ.vars "w" →
  ρ.vars "ro" + 1 < B` needs.
* **A branch's case hypothesis is inaccessible.** Splitting `ite`s
  generate `ρ.vars "cnted" = 0` and its negation; naming them would
  invent names the user has to guess and that shift when the program
  does. They are in scope for `simp_all`, `omega` and `‹_›`, and that is
  the whole interface.

The two tape operations are walked like the rest. A `write` is an
`assign` whose value lands on the output tape, and asks nothing beyond
the value bound evaluating its expression already owes. A `read` is the
one command that can fail to have a derivation at all — the tape may be
exhausted — so it owes `σ.inp ≠ []`, taken from the precondition the way
an array's range condition is, and names what it read by `headD` and
`tail` the way an array read is named by `getD`.

Loops are deliberately not walked: `Spec.while_potential`,
`Spec.while_count` and `Spec.forRange` want an invariant and a potential,
which is content and not bookkeeping. A loop enters a block the way any
already-proved phase does — `run_vcg [my_loop_spec]` steps over the
command the specification is about, owing its precondition and giving
back its postcondition. Handed nothing, the tactic stops at the loop
with an error naming it, rather than guessing.
-/

namespace Lax808846Proofs.Reasoning

open Lax808846Proofs.Imp

/-! ### The rules the walk emits

The kit's own rules take their arguments implicitly, which is right for
a human and wrong for a metaprogram: an implicit that the premises do
not determine — the assigned variable of `Run.assign`, the untaken
branch of `Run.ite_true` — comes back as an unassigned metavariable. So
the walk emits these instead. They are the same rules with every
argument explicit and in a fixed order, plus the two conveniences a
symbolic execution wants: an operator's value in normal form (`m + n`,
not `Bop.add.apply m n`) and a condition's truth already decided. -/

namespace RunStep

/-! #### Evaluating an expression -/

theorem eval_lit (B n : ℕ) (σ : Env) (h : n < B) :
    (Expr.lit n).evalB B σ = some n := evalB_lit h

theorem eval_var (B : ℕ) (σ : Env) (x : String) (h : σ.vars x < B) :
    (Expr.var x).evalB B σ = some (σ.vars x) := evalB_var h

/-- An array read, with the value named by `getD` rather than left as an
existential: the walk owes the range condition anyway, and `getD` is the
form every invariant in the repo reads an array in. -/
theorem eval_get (B : ℕ) (σ : Env) (a : String) (i : Expr) (k : ℕ)
    (hi : i.evalB B σ = some k) (hk : k < (σ.arrs a).length)
    (h : (σ.arrs a).getD k 0 < B) :
    (Expr.get a i).evalB B σ = some ((σ.arrs a).getD k 0) := by
  refine evalB_get hi ?_ h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem eval_add (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m + n < B) :
    (Expr.bin .add e f).evalB B σ = some (m + n) := evalB_bin he hf h

theorem eval_sub (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m - n < B) :
    (Expr.bin .sub e f).evalB B σ = some (m - n) := evalB_bin he hf h

theorem eval_mul (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m * n < B) :
    (Expr.bin .mul e f).evalB B σ = some (m * n) := evalB_bin he hf h

theorem eval_shiftl (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m * 2 ^ n < B) :
    (Expr.bin .shiftl e f).evalB B σ = some (m * 2 ^ n) := evalB_bin he hf h

/-! #### Deciding a condition

The walk splits on the *arithmetic* proposition, not on the `Bool` the
semantics returns, so that the hypothesis the user is left with is
`ρ.vars "cnted" = 0` and not `(Cond.eq _ _).evalB B ρ = some true`. -/

theorem cond_eq_true (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m = n) :
    (Cond.eq e f).evalB B σ = some true := by
  rw [evalB_condEq he hf, h]; simp

theorem cond_eq_false (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : ¬ m = n) :
    (Cond.eq e f).evalB B σ = some false := by
  rw [evalB_condEq he hf]; simp [h]

theorem cond_lt_true (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : m < n) :
    (Cond.lt e f).evalB B σ = some true := by
  rw [evalB_condLt he hf]; simp [h]

theorem cond_lt_false (B : ℕ) (σ : Env) (e f : Expr) (m n : ℕ)
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : ¬ m < n) :
    (Cond.lt e f).evalB B σ = some false := by
  rw [evalB_condLt he hf]; simp [h]

/-! #### Running a command -/

theorem skip (B : ℕ) (σ : Env) : Run B .skip σ σ 1 := Run.skip

theorem assign (B : ℕ) (σ : Env) (x : String) (e : Expr) (v : ℕ)
    (h : e.evalB B σ = some v) :
    Run B (.assign x e) σ (σ.setVar x v) (1 + e.size) := Run.assign h

theorem store (B : ℕ) (σ : Env) (a : String) (i e : Expr) (idx v : ℕ)
    (hi : i.evalB B σ = some idx) (he : e.evalB B σ = some v)
    (hidx : idx < (σ.arrs a).length) :
    Run B (.store a i e) σ (σ.setArr a idx v) (1 + i.size + e.size) := Run.store hi he hidx

/-- **A read**, with the head of the tape and what is left of it named
by `headD` and `tail` rather than left as an existential — the same
choice `eval_get` makes, and for the same reason: the walk owes the side
condition anyway, and a hypothesis about the tape is then an equation
between two concrete lists. The side condition is that the tape is not
exhausted; a read from an exhausted tape has no derivation at all, so
this is the one command whose *definedness* the precondition has to
carry. -/
theorem read (B : ℕ) (σ : Env) (x : String) (h : σ.inp ≠ []) :
    Run B (.read x) σ { σ.setVar x (σ.inp.headD 0) with inp := σ.inp.tail } 1 := by
  refine Run.read (v := σ.inp.headD 0) (rest := σ.inp.tail) ?_
  cases hl : σ.inp with
  | nil => exact absurd hl h
  | cons v rest => simp

theorem seq (B : ℕ) (c d : Com) (σ σ' σ'' : Env) (K K' : ℕ)
    (h : Run B c σ σ' K) (h' : Run B d σ' σ'' K') :
    Run B (.seq c d) σ σ'' (K + K') := h.seq h'

/-! #### A specification that covers a prefix of a block

Program text is right-nested: `a; (b; (c; d))`. So a specification about
*two* commands is about no node of a three-command block — it is about
`.seq a b`, which the block does not contain — and a walk that can only
match a whole node or a suffix cannot use it. `Csr.loadRow_spec` is
exactly that specification, and the block it was written for opens with
a command of its own.

`SeqSplit p r w` says that the block `w` runs the commands of `p`, in
order, and then `r`; `seq_split` is the `seq` rule for that
decomposition. Inverting a `seq` is what makes it work, and `Run` is not
an inductive — it is a cost bound over `BigStepB` — so the inversion
happens at the level the semantics is defined on. -/

theorem ite_true (B : ℕ) (b : Cond) (c d : Com) (σ σ' : Env) (K : ℕ)
    (hb : b.evalB B σ = some true) (h : Run B c σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := Run.ite_true hb h

theorem ite_false (B : ℕ) (b : Cond) (c d : Com) (σ σ' : Env) (K : ℕ)
    (hb : b.evalB B σ = some false) (h : Run B d σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := Run.ite_false hb h

theorem mono (B : ℕ) (c : Com) (σ σ' : Env) (K K' : ℕ)
    (h : Run B c σ σ' K) (hK : K ≤ K') : Run B c σ σ' K' := h.mono hK

end RunStep

/-! ### The walk -/

/-! #### Blocks as lists of commands

What a prefix match needs: the commands of a right-nested block in
order, the block back from a nonempty list of them, and the `SeqSplit`
derivation that says a given prefix of the list is followed by the rest.
All three are syntax, so they are `Lean.Expr` surgery and no `MVarId` is
involved beyond reading the local context. -/

/-! ### Recognizing the goal

Two shapes are accepted. `Spec B P c Q K` is the interface of `Spec.lean`
and is what a new phase lemma is stated in; the walk introduces the
initial state and takes the precondition apart, so that its conjuncts are
in scope for the value-bound obligations. `∃ σ' K', Run B c σ σ' K' ∧
K' ≤ K ∧ Q σ σ'` is the shape every phase lemma written before `Spec.lean`
has, and is accepted so that the tactic can be pointed at one without
restating it. -/

/-! ### Worked examples

Small kit-local programs, so that the kit documents its own tactic. Each
is the whole proof: the tactic, and one combinator for what it leaves. -/

/-! A sub-program the walk must not unfold — a loop, or a phase already
proved — enters as one step, by handing `run_vcg` its specification. The
precondition of the specification becomes an obligation and its
postcondition a hypothesis; the walk resumes in the state it leaves. -/

end Lax808846Proofs.Reasoning

end SourceModule85

-- Lax689794Proofs.Fun.VMRamTop
section SourceModule86

/-! ### `Lax689794Proofs.Fun.VMDefs` -/

section

/-!
# the virtual machine for the fragment F — instruction set, pure small-step semantics

A stack machine over a cons-cell heap.  Everything here is *pure* (lists and naturals); the IMP+ interpreter
of V2 implements `Prog.step`, with the following abstraction dictionary (documented for V2):

* `code`/`ft`      : the arrays `OP`/`OA` (op code and operand) and the function-entry table `FT`; `len` = code length;
* `stk`            : the value stack `STK`, **top first** (array bottom = list end; `sp = stk.length`);
* `ret`            : the return stack `RET`, top first, entries `(return pc, saved stack height)`;
* `heap`           : the cons heap, **bottom first**, cell `p` is `(HA[p], HB[p])`, `hp = heap.length`; append-only;
* a machine word is a natural; a *number* `n < B` is represented by the word `n`, a *pair* stored in cell `p`
  by the word `B + p` (`Rep` below).  `B = P.B` is a register of the machine.

Instructions: `lit n` pushes `n`; `var i` pushes a copy of the stack cell at depth `i` (0 = top); the binary
operations pop `b` (top) then `a` and push `op a b`; `cons` allocates; `fst`/`snd`/`isNat` inspect; `jz k`/`jmp k`
are *relative* forward jumps (`pc + 1 + k`); `slide` drops the cell under the top; `call n` pops a function id
`f`, pushes the frame `(pc + 1, stack height without the `n` argument cells)` and jumps to `ft f`; `ret` returns
the top value, discarding the callee's frame down to the saved height.
-/

namespace Lax689794Proofs.Fun.VM

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The instruction set (17 instructions; each carries at most one natural operand). -/
inductive Instr where
  | lit (n : ℕ) | var (i : ℕ)
  | add | sub | mul | lt | eq
  | cons | fst | snd | isNat
  | jz (k : ℕ) | jmp (k : ℕ) | slide
  | call (n : ℕ) | ret | halt
  deriving DecidableEq

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A machine program: code array (default `halt` outside), function-entry table, code length, tag bound `B`. -/
structure Prog where
  code : ℕ → Instr
  ft : ℕ → ℕ
  len : ℕ
  B : ℕ

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Machine state: pc, value stack (top first), return stack (top first), heap (bottom first, append-only). -/
structure St where
  pc : ℕ
  stk : List ℕ
  ret : List (ℕ × ℕ)
  heap : List (ℕ × ℕ)

/-- One step; `none` = halted (`halt`) or stuck. -/
def Prog.step (P : Prog) (s : St) : Option St :=
  match P.code s.pc with
  | .lit n => some { s with pc := s.pc + 1, stk := n :: s.stk }
  | .var i =>
    match s.stk[i]? with
    | some w => some { s with pc := s.pc + 1, stk := w :: s.stk }
    | none => none
  | .add =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (a + b) :: r }
    | _ => none
  | .sub =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (a - b) :: r }
    | _ => none
  | .mul =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (a * b) :: r }
    | _ => none
  | .lt =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (if a < b then 1 else 0) :: r }
    | _ => none
  | .eq =>
    match s.stk with
    | b :: a :: r => some { s with pc := s.pc + 1, stk := (if a = b then 1 else 0) :: r }
    | _ => none
  | .cons =>
    match s.stk with
    | b :: a :: r =>
      some { s with pc := s.pc + 1, stk := (P.B + s.heap.length) :: r, heap := s.heap ++ [(a, b)] }
    | _ => none
  | .fst =>
    match s.stk with
    | w :: r =>
      if P.B ≤ w then
        match s.heap[w - P.B]? with
        | some c => some { s with pc := s.pc + 1, stk := c.1 :: r }
        | none => none
      else none
    | _ => none
  | .snd =>
    match s.stk with
    | w :: r =>
      if P.B ≤ w then
        match s.heap[w - P.B]? with
        | some c => some { s with pc := s.pc + 1, stk := c.2 :: r }
        | none => none
      else none
    | _ => none
  | .isNat =>
    match s.stk with
    | w :: r => some { s with pc := s.pc + 1, stk := (if w < P.B then 1 else 0) :: r }
    | _ => none
  | .jz k =>
    match s.stk with
    | w :: r => some { s with pc := if w = 0 then s.pc + 1 + k else s.pc + 1, stk := r }
    | _ => none
  | .jmp k => some { s with pc := s.pc + 1 + k }
  | .slide =>
    match s.stk with
    | v :: _ :: r => some { s with pc := s.pc + 1, stk := v :: r }
    | _ => none
  | .call n =>
    match s.stk with
    | f :: r => some { s with pc := P.ft f, stk := r, ret := (s.pc + 1, r.length - n) :: s.ret }
    | _ => none
  | .ret =>
    match s.stk, s.ret with
    | w :: r, (pc', h) :: rs => some { s with pc := pc', stk := w :: r.drop (r.length - h), ret := rs }
    | _, _ => none
  | .halt => none

/-! ## Word-size accounting -/

/-- Every machine natural of the state (pc, all words on the stacks and in the heap, all lengths) is `≤ W`. -/
structure St.Bd (W : ℕ) (s : St) : Prop where
  pc : s.pc ≤ W
  stkLen : s.stk.length ≤ W
  stk : ∀ w ∈ s.stk, w ≤ W
  retLen : s.ret.length ≤ W
  ret : ∀ p ∈ s.ret, p.1 ≤ W ∧ p.2 ≤ W
  heapLen : s.heap.length ≤ W
  heap : ∀ p ∈ s.heap, p.1 ≤ W ∧ p.2 ≤ W

theorem St.Bd.mono {W W' : ℕ} {s : St} (h : s.Bd W) (hW : W ≤ W') : s.Bd W' :=
  ⟨Nat.le_trans h.pc hW, Nat.le_trans h.stkLen hW, fun w hw => Nat.le_trans (h.stk w hw) hW, Nat.le_trans h.retLen hW,
    fun p hp => ⟨Nat.le_trans (h.ret p hp).1 hW, Nat.le_trans (h.ret p hp).2 hW⟩, Nat.le_trans h.heapLen hW,
    fun p hp => ⟨Nat.le_trans (h.heap p hp).1 hW, Nat.le_trans (h.heap p hp).2 hW⟩⟩

/-- `n` steps of the machine, every state along the run (including both ends) satisfying `Bd W`. -/
inductive StepsB (P : Prog) (W : ℕ) : ℕ → St → St → Prop
  | refl {s : St} : s.Bd W → StepsB P W 0 s s
  | step {s s' s'' : St} {n : ℕ} : s.Bd W → P.step s = some s' → StepsB P W n s' s'' →
      StepsB P W (n + 1) s s''

theorem StepsB.trans {P : Prog} {W : ℕ} {n m : ℕ} {s s' s'' : St} (h₁ : StepsB P W n s s')
    (h₂ : StepsB P W m s' s'') : StepsB P W (n + m) s s'' := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hb hs _ ih =>
    have := StepsB.step hb hs (ih h₂)
    convert this using 1; omega

theorem StepsB.one {P : Prog} {W : ℕ} {s s' : St} (h : s.Bd W) (hs : P.step s = some s') (h' : s'.Bd W) :
    StepsB P W 1 s s' := StepsB.step h hs (StepsB.refl h')

theorem StepsB.bd_start {P : Prog} {W n : ℕ} {s s' : St} (h : StepsB P W n s s') : s.Bd W := by
  cases h <;> assumption

theorem StepsB.bd_end {P : Prog} {W n : ℕ} {s s' : St} (h : StepsB P W n s s') : s'.Bd W := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

/-! ## Heap representation of values (monotone under the append-only heap) -/

/-- Heap extension: `H'` is `H` with cells appended. -/
def HExt (H H' : List (ℕ × ℕ)) : Prop := ∃ t, H' = H ++ t

theorem HExt.refl (H : List (ℕ × ℕ)) : HExt H H := ⟨[], by simp⟩

theorem HExt.trans {H₁ H₂ H₃ : List (ℕ × ℕ)} (h₁ : HExt H₁ H₂) (h₂ : HExt H₂ H₃) : HExt H₁ H₃ := by
  obtain ⟨a, rfl⟩ := h₁; obtain ⟨b, rfl⟩ := h₂; exact ⟨a ++ b, by simp⟩

theorem HExt.getElem? {H H' : List (ℕ × ℕ)} (h : HExt H H') {p : ℕ} {c : ℕ × ℕ} (hp : H[p]? = some c) :
    H'[p]? = some c := by
  obtain ⟨t, rfl⟩ := h
  have : p < H.length := (List.getElem?_eq_some_iff.mp hp).1
  rw [List.getElem?_append_left this]; exact hp

theorem HExt.snoc (H : List (ℕ × ℕ)) (c : ℕ × ℕ) : HExt H (H ++ [c]) := ⟨[c], rfl⟩

/-- The word `w` represents the value `v` in the heap `H` (tree-shaped; sharing is allowed but not assumed):
a number `n < B` is the word `n`, a pair is a pointer `B + p` to the cell `p`. -/
inductive Rep (B : ℕ) (H : List (ℕ × ℕ)) : ℕ → Val → Prop
  | nat {n : ℕ} : n < B → Rep B H n (.nat n)
  | cons {p a b : ℕ} {u v : Val} : H[p]? = some (a, b) → Rep B H a u → Rep B H b v →
      Rep B H (B + p) (.cons u v)

/-- Lists of words representing lists of values. -/
inductive RepL (B : ℕ) (H : List (ℕ × ℕ)) : List ℕ → List Val → Prop
  | nil : RepL B H [] []
  | cons {w : ℕ} {v : Val} {ws vs} : Rep B H w v → RepL B H ws vs → RepL B H (w :: ws) (v :: vs)

theorem Rep.mono {B : ℕ} {H H' : List (ℕ × ℕ)} (hH : HExt H H') {w : ℕ} {v : Val} (h : Rep B H w v) :
    Rep B H' w v := by
  induction h with
  | nat hn => exact .nat hn
  | cons hp _ _ ih₁ ih₂ => exact .cons (hH.getElem? hp) ih₁ ih₂

theorem RepL.mono {B : ℕ} {H H' : List (ℕ × ℕ)} (hH : HExt H H') {ws : List ℕ} {vs : List Val}
    (h : RepL B H ws vs) : RepL B H' ws vs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.mono hH) ih

theorem RepL.length_eq {B : ℕ} {H : List (ℕ × ℕ)} {ws : List ℕ} {vs : List Val} (h : RepL B H ws vs) :
    ws.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem RepL.get {B : ℕ} {H : List (ℕ × ℕ)} {ws : List ℕ} {vs : List Val} (h : RepL B H ws vs) {i : ℕ}
    {x : Val} (hi : vs[i]? = some x) : ∃ w, ws[i]? = some w ∧ Rep B H w x := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hw _ ih =>
    cases i with
    | zero => simp at hi ⊢; subst hi; exact hw
    | succ i => simp at hi ⊢; exact ih hi

theorem Rep.nat_inv {B : ℕ} {H : List (ℕ × ℕ)} {w n : ℕ} (h : Rep B H w (.nat n)) : w = n ∧ n < B := by
  cases h with
  | nat hn => exact ⟨rfl, hn⟩

theorem Rep.cons_inv {B : ℕ} {H : List (ℕ × ℕ)} {w : ℕ} {u v : Val} (h : Rep B H w (.cons u v)) :
    ∃ p a b, w = B + p ∧ H[p]? = some (a, b) ∧ Rep B H a u ∧ Rep B H b v := by
  cases h with
  | cons hp h₁ h₂ => exact ⟨_, _, _, rfl, hp, h₁, h₂⟩

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMRamDefs` -/

section

/-!
# the IMP+ interpreter of the VM — layout, blocks, abstraction relation

The interpreter is one IMP+ command `vmLoop = while run = 1 do (fetch; dispatch)`.  Its data:

*Scalars* `pc sp rp hp B run op oa t1 t2`.
*Arrays* (all of length `W + 1`, where `W` is the word bound of `StepsB`):

| array          | contents                                                                                |
|----------------|-----------------------------------------------------------------------------------------|
| `OP`, `OA`     | opcode (`opc`) and operand (`opa`) of `P.code i`, `i ≤ W`   (`halt` = `(0,0)`: unloaded cells are `halt`) |
| `FT`           | `P.ft f` for `f ≤ W`                                                                    |
| `STK`          | value stack, **bottom first**: `STK[0..sp)` = `s.stk.reverse`, `sp = s.stk.length`         |
| `RETPC`,`RETH` | return stack, bottom first, `rp = s.ret.length`                                          |
| `HA`,`HB`      | heap: `HA[p]`, `HB[p]` are the car/cdr of cell `p`, `hp = s.heap.length`; cells `≥ hp` are garbage |

`B` holds the VM's tag bound `P.B`.  Every operand of the code must be `< Bi` (`Cst.opa_lt`): the fetch reads
`OA[pc]` into a scalar, and every value of an IMP+ run must stay below the bound `Bi ≥ W + 18`.  `Abs P W s σ` is the (garbage-tolerant) representation relation of the
dynamic part; `Cst P W Bi σ` the never-changing part.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## Opcodes -/

/-- Opcode of an instruction; `halt = 0`, so unloaded (all-zero) cells of the code arrays are `halt`. -/
def opc : Instr → ℕ
  | .halt => 0 | .lit _ => 1 | .var _ => 2 | .add => 3 | .sub => 4 | .mul => 5 | .lt => 6 | .eq => 7
  | .cons => 8 | .fst => 9 | .snd => 10 | .isNat => 11 | .jz _ => 12 | .jmp _ => 13 | .slide => 14
  | .call _ => 15 | .ret => 16

/-- Operand of an instruction (`0` if none). -/
def opa : Instr → ℕ
  | .lit n => n | .var i => i | .jz k => k | .jmp k => k | .call n => n | _ => 0

/-! ## Prefix representation of a list by an array -/

/-- The list `l` is stored at the beginning of the array `a` (later cells are unconstrained). -/
def Pfx (l a : List ℕ) : Prop := ∀ j, j < l.length → a[j]? = l[j]?

theorem Pfx.nil (a : List ℕ) : Pfx [] a := fun j hj => by simp at hj

theorem Pfx.left {l m a : List ℕ} (h : Pfx (l ++ m) a) : Pfx l a := by
  intro j hj
  have := h j (by simp; omega)
  rwa [List.getElem?_append_left hj] at this

theorem Pfx.get {l a : List ℕ} (h : Pfx l a) {j x : ℕ} (hj : l[j]? = some x) : a[j]? = some x := by
  have hlt : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
  rw [h j hlt]; exact hj

/-- Overwrite position `k = |l|` of an array whose prefix is `l ++ m`: the prefix becomes `l ++ [v]`. -/
theorem Pfx.write {l m a : List ℕ} (h : Pfx (l ++ m) a) {k : ℕ} (hk : k = l.length) (hlt : k < a.length)
    (v : ℕ) : Pfx (l ++ [v]) (a.set k v) := by
  subst hk
  intro j hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  rw [List.getElem?_set]
  by_cases hjk : j = l.length
  · subst hjk
    simp [hlt]
  · have hjl : j < l.length := by omega
    rw [if_neg (Ne.symm hjk)]
    have := h j (by simp; omega)
    rw [List.getElem?_append_left hjl] at this
    rw [this, List.getElem?_append_left hjl]

theorem Pfx.push {l a : List ℕ} (h : Pfx l a) {k : ℕ} (hk : k = l.length) (hlt : k < a.length) (v : ℕ) :
    Pfx (l ++ [v]) (a.set k v) :=
  Pfx.write (m := []) (by simpa using h) hk hlt v

/-- A value at depth `i` of the (top-first) stack `l` sits at position `|l| - 1 - i` of the array. -/
theorem Pfx.getTop {l a : List ℕ} (h : Pfx l.reverse a) {i x : ℕ} (hi : l[i]? = some x) :
    a[l.length - 1 - i]? = some x := by
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  apply h.get
  rw [List.getElem?_reverse (by omega)]
  have : l.length - 1 - (l.length - 1 - i) = i := by omega
  rw [this]; exact hi

/-! ## The abstraction relation -/

/-- The dynamic part: the machine state `s` is represented by the environment `σ`. -/
structure Abs (s : St) (σ : Env) : Prop where
  pc : σ.vars "pc" = s.pc
  sp : σ.vars "sp" = s.stk.length
  rp : σ.vars "rp" = s.ret.length
  hp : σ.vars "hp" = s.heap.length
  stk : Pfx s.stk.reverse (σ.arrs "STK")
  rpc : Pfx (s.ret.reverse.map Prod.fst) (σ.arrs "RETPC")
  rh : Pfx (s.ret.reverse.map Prod.snd) (σ.arrs "RETH")
  ha : Pfx (s.heap.map Prod.fst) (σ.arrs "HA")
  hb : Pfx (s.heap.map Prod.snd) (σ.arrs "HB")

/-- The names of the eight arrays. -/
def arrNames : List String := ["OP", "OA", "FT", "STK", "RETPC", "RETH", "HA", "HB"]

/-- The constant part: program, tag bound, array lengths; `W` is the word bound, `Bi` the IMP+ bound. -/
structure Cst (P : Prog) (W Bi : ℕ) (σ : Env) : Prop where
  tb : σ.vars "B" = P.B
  op : ∀ i, i ≤ W → (σ.arrs "OP")[i]? = some (opc (P.code i))
  oa : ∀ i, i ≤ W → (σ.arrs "OA")[i]? = some (opa (P.code i))
  ft : ∀ f, f ≤ W → (σ.arrs "FT")[f]? = some (P.ft f)
  opa_lt : ∀ i, i ≤ W → opa (P.code i) < Bi
  len : ∀ a ∈ arrNames, (σ.arrs a).length = W + 1
  bW : P.B ≤ W
  bi : W + 18 ≤ Bi

/-- What a fetch leaves for the instruction `i`. -/
structure Fetched (σ : Env) (i : Instr) : Prop where
  oa : σ.vars "oa" = opa i

/-! ## The blocks -/

abbrev V (s : String) : Expr := .var s

abbrev L (n : ℕ) : Expr := .lit n

abbrev G (a : String) (e : Expr) : Expr := .get a e

abbrev pl (e f : Expr) : Expr := .bin .add e f

abbrev mi (e f : Expr) : Expr := .bin .sub e f

abbrev ml (e f : Expr) : Expr := .bin .mul e f

/-- Stack cell `sp - 1` (top) and `sp - 2` (second). -/
abbrev tp : Expr := mi (V "sp") (L 1)

abbrev nx : Expr := mi (V "sp") (L 2)

abbrev incPc : Com := .assign "pc" (pl (V "pc") (L 1))

abbrev decSp : Com := .assign "sp" (mi (V "sp") (L 1))

abbrev incSp : Com := .assign "sp" (pl (V "sp") (L 1))

def bHalt : Com := .assign "run" (L 0)

def bLit : Com := .seq (.store "STK" (V "sp") (V "oa")) (.seq incSp incPc)

def bVar : Com :=
  .seq (.store "STK" (V "sp") (G "STK" (mi tp (V "oa")))) (.seq incSp incPc)

/-- `add`, `sub`, `mul`: `op` applied to the second (left) and top (right) cell. -/
def bBin (o : Bop) : Com :=
  .seq (.store "STK" nx (.bin o (G "STK" nx) (G "STK" tp))) (.seq decSp incPc)

def bLt : Com :=
  .seq (.ite (.lt (G "STK" nx) (G "STK" tp)) (.store "STK" nx (L 1)) (.store "STK" nx (L 0)))
    (.seq decSp incPc)

def bEq : Com :=
  .seq (.ite (.eq (G "STK" nx) (G "STK" tp)) (.store "STK" nx (L 1)) (.store "STK" nx (L 0)))
    (.seq decSp incPc)

def bCons : Com :=
  .seq (.store "HA" (V "hp") (G "STK" nx))
    (.seq (.store "HB" (V "hp") (G "STK" tp))
      (.seq (.store "STK" nx (pl (V "B") (V "hp")))
        (.seq (.assign "hp" (pl (V "hp") (L 1))) (.seq decSp incPc))))

def bFst : Com := .seq (.store "STK" tp (G "HA" (mi (G "STK" tp) (V "B")))) incPc

def bSnd : Com := .seq (.store "STK" tp (G "HB" (mi (G "STK" tp) (V "B")))) incPc

def bIsNat : Com :=
  .seq (.ite (.lt (G "STK" tp) (V "B")) (.store "STK" tp (L 1)) (.store "STK" tp (L 0))) incPc

def bJz : Com :=
  .seq (.ite (.eq (G "STK" tp) (L 0)) (.assign "pc" (pl (pl (V "pc") (L 1)) (V "oa"))) incPc) decSp

def bJmp : Com := .assign "pc" (pl (pl (V "pc") (L 1)) (V "oa"))

def bSlide : Com := .seq (.store "STK" nx (G "STK" tp)) (.seq decSp incPc)

def bCall : Com :=
  .seq (.assign "t1" (G "STK" tp))
    (.seq decSp
      (.seq (.store "RETPC" (V "rp") (pl (V "pc") (L 1)))
        (.seq (.store "RETH" (V "rp") (mi (V "sp") (V "oa")))
          (.seq (.assign "rp" (pl (V "rp") (L 1))) (.assign "pc" (G "FT" (V "t1")))))))

def bRet : Com :=
  .seq (.assign "t1" (G "STK" tp))
    (.seq (.assign "t2" (G "RETH" (mi (V "rp") (L 1))))
      (.seq (.assign "pc" (G "RETPC" (mi (V "rp") (L 1))))
        (.seq (.assign "rp" (mi (V "rp") (L 1)))
          (.seq (.ite (.lt (V "t2") tp) .skip (.assign "t2" tp))
            (.seq (.store "STK" (V "t2") (V "t1")) (.assign "sp" (pl (V "t2") (L 1))))))))

/-- Fetch the opcode and the operand of the instruction at `pc`. -/
def bFetch : Com := .seq (.assign "op" (G "OP" (V "pc"))) (.assign "oa" (G "OA" (V "pc")))

/-- The block of the opcode `j` (`16`, `ret`, is the default). -/
def blkOp : ℕ → Com
  | 0 => bHalt | 1 => bLit | 2 => bVar | 3 => bBin .add | 4 => bBin .sub | 5 => bBin .mul
  | 6 => bLt | 7 => bEq | 8 => bCons | 9 => bFst | 10 => bSnd | 11 => bIsNat | 12 => bJz
  | 13 => bJmp | 14 => bSlide | 15 => bCall | _ => bRet

/-- The dispatch chain `if op = k then blk k else if op = k+1 then … else blk (k+f)`. -/
def dispatchFrom : ℕ → ℕ → Com
  | k, 0 => blkOp k
  | k, f + 1 => .ite (.eq (V "op") (L k)) (blkOp k) (dispatchFrom (k + 1) f)

/-- The dispatcher over the opcodes `0 … 16`. -/
def bDispatch : Com := dispatchFrom 0 16

/-- One turn of the interpreter. -/
def bBody : Com := .seq bFetch bDispatch

/-- The interpreter: run while the machine runs. -/
def vmLoop : Com := .while (.eq (V "run") (L 1)) bBody

/-! ## The layout -/

/-- The layout of the interpreter: 10 scalars, 8 arrays, 8 temporaries (all expressions are shallow). -/
def Lvm : Layout where
  scalars := ["pc", "sp", "rp", "hp", "B", "run", "op", "oa", "t1", "t2"]
  arrays := arrNames
  temps := 8

/-! ## Frame facts -/

theorem bigStepB_len_arr {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ} (h : BigStepB B c σ σ' k) :
    ∀ a, (σ'.arrs a).length = (σ.arrs a).length := by
  induction h with
  | skip => intro a; rfl
  | assign _ => intro a; rfl
  | store _ _ _ => intro a; exact length_arrs_setArr _ _ _ _ _
  | seq _ _ ih ih' => intro a; rw [ih', ih]
  | ite_true _ _ ih => exact ih
  | ite_false _ _ ih => exact ih
  | while_true _ _ _ ih ih' => intro a; rw [ih', ih]
  | while_false _ => intro a; rfl
  | read _ => intro a; rfl
  | write _ => intro a; rfl

theorem run_len_arr {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K) (a : String) :
    (σ'.arrs a).length = (σ.arrs a).length := by
  obtain ⟨k, _, hb⟩ := h
  exact bigStepB_len_arr hb a

/-- The constants survive a run of a command that does not write `B`, `OP`, `OA`, `FT`. -/
theorem Cst.of_run {P : Prog} {W Bi : ℕ} {σ σ' : Env} {c : Com} {K : ℕ} (hC : Cst P W Bi σ)
    (hr : Run Bi c σ σ' K) (h1 : "B" ∉ c.wvars) (h2 : "OP" ∉ c.warrs) (h3 : "OA" ∉ c.warrs)
    (h4 : "FT" ∉ c.warrs) : Cst P W Bi σ' where
  tb := by rw [hr.frame_var _ h1]; exact hC.tb
  op := fun i hi => by rw [hr.frame_arr _ h2]; exact hC.op i hi
  oa := fun i hi => by rw [hr.frame_arr _ h3]; exact hC.oa i hi
  ft := fun f hf => by rw [hr.frame_arr _ h4]; exact hC.ft f hf
  opa_lt := hC.opa_lt
  len := fun a ha => by rw [run_len_arr hr]; exact hC.len a ha
  bW := hC.bW
  bi := hC.bi

/-- The blocks never write these. -/
abbrev Frames (c : Com) : Prop :=
  "B" ∉ c.wvars ∧ "run" ∉ c.wvars ∧ "OP" ∉ c.warrs ∧ "OA" ∉ c.warrs ∧ "FT" ∉ c.warrs

/-- `blk` refines the instruction `i`: on a represented state whose one step (with all words `≤ W`)
is `s → s'`, it runs at cost `≤ K`, represents `s'`, and keeps the constants and the flag `run`. -/
def Refines (blk : Com) (K : ℕ) (i : Instr) : Prop :=
  ∀ (P : Prog) (W Bi : ℕ) (s s' : St) (σ : Env), Abs s σ → Cst P W Bi σ → s.Bd W → s'.Bd W →
    P.code s.pc = i → P.step s = some s' → Fetched σ i →
    ∃ σ', Run Bi blk σ σ' K ∧ Abs s' σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = σ.vars "run"

/-- The same without the frame conclusions, which are obtained from the syntax of the block. -/
def Core (blk : Com) (K : ℕ) (i : Instr) : Prop :=
  ∀ (P : Prog) (W Bi : ℕ) (s s' : St) (σ : Env), Abs s σ → Cst P W Bi σ → s.Bd W → s'.Bd W →
    P.code s.pc = i → P.step s = some s' → Fetched σ i →
    ∃ σ', Run Bi blk σ σ' K ∧ Abs s' σ'

theorem Core.refines {blk : Com} {K : ℕ} {i : Instr} (h : Core blk K i) (hF : Frames blk) :
    Refines blk K i := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨σ', hr, hA'⟩ := h P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  exact ⟨σ', hr, hA', hC.of_run hr h1 h3 h4 h5, hr.frame_var _ h2⟩

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMRamOps1` -/

section

/-!
# one-step lemmas, part 1 — inversion of `Prog.step` and the stack instructions

`lit`, `var`, `add`, `sub`, `mul`, `lt`, `eq`, `slide`.  Every lemma has the shape `Core blk 40 i`
(`Run` at cost `≤ 40`, `Abs` of the successor); the frame conclusions of `Refines` come from `Frames`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## Inversion of `Prog.step` -/

theorem inv_lit {P : Prog} {s s' : St} {n : ℕ} (hc : P.code s.pc = .lit n) (h : P.step s = some s') :
    s' = { s with pc := s.pc + 1, stk := n :: s.stk } := by
  simp only [Prog.step, hc] at h
  exact (Option.some.inj h).symm

theorem inv_var {P : Prog} {s s' : St} {i : ℕ} (hc : P.code s.pc = .var i) (h : P.step s = some s') :
    ∃ w, s.stk[i]? = some w ∧ s' = { s with pc := s.pc + 1, stk := w :: s.stk } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w hw; exact ⟨w, hw, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_add {P : Prog} {s s' : St} (hc : P.code s.pc = .add) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧ s' = { s with pc := s.pc + 1, stk := (a + b) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_sub {P : Prog} {s s' : St} (hc : P.code s.pc = .sub) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧ s' = { s with pc := s.pc + 1, stk := (a - b) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_mul {P : Prog} {s s' : St} (hc : P.code s.pc = .mul) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧ s' = { s with pc := s.pc + 1, stk := (a * b) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_lt {P : Prog} {s s' : St} (hc : P.code s.pc = .lt) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧
      s' = { s with pc := s.pc + 1, stk := (if a < b then 1 else 0) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_eq {P : Prog} {s s' : St} (hc : P.code s.pc = .eq) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧
      s' = { s with pc := s.pc + 1, stk := (if a = b then 1 else 0) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_slide {P : Prog} {s s' : St} (hc : P.code s.pc = .slide) (h : P.step s = some s') :
    ∃ v u r, s.stk = v :: u :: r ∧ s' = { s with pc := s.pc + 1, stk := v :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i v u r hst; exact ⟨v, u, r, hst, (Option.some.inj h).symm⟩
  · simp at h

/-! ## Reading the stack -/

theorem stk_get {s : St} {σ : Env} (hA : Abs s σ) {i x : ℕ} (hi : s.stk[i]? = some x) :
    (σ.arrs "STK").getD (σ.vars "sp" - 1 - i) 0 = x := by
  rw [hA.sp, List.getD_eq_getElem?_getD, hA.stk.getTop hi]; rfl

theorem stk_top {s : St} {σ : Env} (hA : Abs s σ) {b : ℕ} {r : List ℕ} (hst : s.stk = b :: r) :
    (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 = b := by
  have := stk_get hA (i := 0) (x := b) (by simp [hst])
  simpa using this

theorem stk_nx {s : St} {σ : Env} (hA : Abs s σ) {b a : ℕ} {r : List ℕ} (hst : s.stk = b :: a :: r) :
    (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 = a := by
  have := stk_get hA (i := 1) (x := a) (by simp [hst])
  simpa [Nat.sub_sub] using this

/-- The tower produced by the `add`/`sub`/`mul`/`lt`/`eq`/`slide` blocks (value `v` written at `sp - 2`). -/
def twBin (σ : Env) (v : ℕ) : Env :=
  ((σ.setArr "STK" (σ.vars "sp" - 2) v).setVar "sp" ((σ.setArr "STK" (σ.vars "sp" - 2) v).vars "sp" - 1)).setVar
    "pc" (((σ.setArr "STK" (σ.vars "sp" - 2) v).setVar "sp" ((σ.setArr "STK" (σ.vars "sp" - 2) v).vars "sp" - 1)).vars
      "pc" + 1)

theorem abs_bin {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hlen : s.stk.length ≤ W) {b a : ℕ} {r : List ℕ} (hst : s.stk = b :: a :: r) (v : ℕ) :
    Abs ⟨s.pc + 1, v :: r, s.ret, s.heap⟩ (twBin σ v) := by
  have hsp : σ.vars "sp" = r.length + 2 := by rw [hA.sp, hst]; simp
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hstk : Pfx (r.reverse ++ [a, b]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  have hlen' : r.length + 2 ≤ W := by rw [hst] at hlen; simp at hlen; omega
  unfold twBin
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hA.pc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hstk.write (k := σ.vars "sp" - 2) (by rw [hsp]; simp) (by omega) v
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-! ## The instructions -/

theorem core_lit (n : ℕ) : Core bLit 40 (.lit n) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  have hs' := inv_lit hc hs
  subst hs'
  have hn : n ≤ W := hB'.stk n (by simp)
  have hspW : s.stk.length + 1 ≤ W := by have := hB'.stkLen; simpa using this
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hoa : σ.vars "oa" = n := hf.oa
  have hsp := hA.sp
  have hpc := hA.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  unfold bLit
  have run1 := (RunStep.store Bi σ ("STK") (V "sp") (V "oa") (σ.vars "sp") (σ.vars "oa") (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp") (σ.vars "oa")
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (pl (V "sp") (L 1)) ((stateAfter1).vars "sp" + 1) (RunStep.eval_add Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" + 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hpc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.stk.push (k := σ.vars "sp") (by rw [hsp]; simp) (by omega) n
    rw [hoa]; simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

theorem core_var (i : ℕ) : Core bVar 40 (.var i) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, hw, rfl⟩ := inv_var hc hs
  have hwW : w ≤ W := hB.stk w (List.mem_of_getElem? hw)
  have hspW : s.stk.length + 1 ≤ W := by have := hB'.stkLen; simpa using this
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hoa : σ.vars "oa" = i := hf.oa
  have hsp := hA.sp
  have hpc := hA.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hilt : i < s.stk.length := (List.getElem?_eq_some_iff.mp hw).1
  have g := stk_get hA hw
  rw [← hoa] at g
  unfold bVar
  have run1 := (RunStep.store Bi σ ("STK") (V "sp") (G "STK" (mi tp (V "oa"))) (σ.vars "sp") ((σ.arrs "STK").getD (σ.vars "sp" - 1 - σ.vars "oa") 0) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (mi tp (V "oa")) (σ.vars "sp" - 1 - σ.vars "oa") (RunStep.eval_sub Bi σ (tp) (V "oa") (σ.vars "sp" - 1) (σ.vars "oa") (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp") ((σ.arrs "STK").getD (σ.vars "sp" - 1 - σ.vars "oa") 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (pl (V "sp") (L 1)) ((stateAfter1).vars "sp" + 1) (RunStep.eval_add Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" + 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hpc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.stk.push (k := σ.vars "sp") (by rw [hsp]; simp) (by omega) w
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-- Facts shared by the binary instructions. -/
theorem bin_facts {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) {b a : ℕ} {r : List ℕ} (hst : s.stk = b :: a :: r) :
    b ≤ W ∧ a ≤ W ∧ σ.vars "sp" = r.length + 2 ∧ r.length + 2 ≤ W ∧
    (σ.arrs "STK").length = W + 1 ∧
    (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 = b ∧ (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 = a := by
  refine ⟨hB.stk b (by simp [hst]), hB.stk a (by simp [hst]), by rw [hA.sp, hst]; simp, ?_,
    hC.len "STK" (by simp [arrNames]), stk_top hA hst, stk_nx hA hst⟩
  have := hB.stkLen; rw [hst] at this; simp at this; omega

theorem core_add : Core (bBin .add) 40 .add := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_add hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hvW : a + b ≤ W := hB'.stk _ (by simp)
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bBin
  have run1 := (RunStep.store Bi σ ("STK") (nx) (Expr.bin Bop.add (G "STK" nx) (G "STK" tp)) (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 + (σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_add Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 + (σ.arrs "STK").getD (σ.vars "sp" - 1) 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g1, g2]
  exact abs_bin hA hC hB.stkLen hst _

theorem core_sub : Core (bBin .sub) 40 .sub := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_sub hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hvW : a - b ≤ W := hB'.stk _ (by simp)
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bBin
  have run1 := (RunStep.store Bi σ ("STK") (nx) (Expr.bin Bop.sub (G "STK" nx) (G "STK" tp)) (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 - (σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_sub Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 - (σ.arrs "STK").getD (σ.vars "sp" - 1) 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g1, g2]
  exact abs_bin hA hC hB.stkLen hst _

theorem core_mul : Core (bBin .mul) 40 .mul := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_mul hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hvW : a * b ≤ W := hB'.stk _ (by simp)
  have hprod : (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 * (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 ≤ W := by
    rw [g1, g2]; exact hvW
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bBin
  have run1 := (RunStep.store Bi σ ("STK") (nx) (Expr.bin Bop.mul (G "STK" nx) (G "STK" tp)) (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 * (σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_mul Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0 * (σ.arrs "STK").getD (σ.vars "sp" - 1) 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g1, g2]
  exact abs_bin hA hC hB.stkLen hst _

theorem core_lt : Core bLt 40 .lt := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_lt hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bLt
  by_cases branch1 : (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 < (σ.arrs "STK").getD (σ.vars "sp" - 1) 0
  case' pos =>
    have run1 := (RunStep.store Bi σ ("STK") (nx) (L 1) (σ.vars "sp" - 2) (1) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) 1
    have run2 := (RunStep.ite_true Bi (Cond.lt (G "STK" nx) (G "STK" tp)) (Com.store "STK" nx (L 1)) (Com.store "STK" nx (L 0)) σ (stateAfter1) (1 + nx.size + (L 1).size) (RunStep.cond_lt_true Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run1)
    have run3 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
    have run4 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
    have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run4)
    have run6 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run5)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run6 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  case' neg =>
    have run7 := (RunStep.store Bi σ ("STK") (nx) (L 0) (σ.vars "sp" - 2) (0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter4 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) 0
    have run8 := (RunStep.ite_false Bi (Cond.lt (G "STK" nx) (G "STK" tp)) (Com.store "STK" nx (L 1)) (Com.store "STK" nx (L 0)) σ (stateAfter4) (1 + nx.size + (L 0).size) (RunStep.cond_lt_false Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run7)
    have run9 := (RunStep.assign Bi (stateAfter4) ("sp") (mi (V "sp") (L 1)) ((stateAfter4).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter4) (V "sp") (L 1) ((stateAfter4).vars "sp") (1) (RunStep.eval_var Bi (stateAfter4) ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter4) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter5 : Lax808846Proofs.Imp.Env := (stateAfter4).setVar "sp" ((stateAfter4).vars "sp" - 1)
    have run10 := (RunStep.assign Bi (stateAfter5) ("pc") (pl (V "pc") (L 1)) ((stateAfter5).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter5) (V "pc") (L 1) ((stateAfter5).vars "pc") (1) (RunStep.eval_var Bi (stateAfter5) ("pc") (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter5) (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter6 : Lax808846Proofs.Imp.Env := (stateAfter5).setVar "pc" ((stateAfter5).vars "pc" + 1)
    have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run9 run10)
    have run12 := (RunStep.seq _ _ _ _ _ _ _ _ run8 run11)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run12 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter6, stateAfter5, stateAfter4] at *
  rotate_left
  · have h : a < b := by omega
    rw [if_pos h]; exact abs_bin hA hC hB.stkLen hst 1
  · have h : ¬ a < b := by omega
    rw [if_neg h]; exact abs_bin hA hC hB.stkLen hst 0

theorem core_eq : Core bEq 40 .eq := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_eq hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bEq
  by_cases branch1 : (σ.arrs "STK").getD (σ.vars "sp" - 2) 0 = (σ.arrs "STK").getD (σ.vars "sp" - 1) 0
  case' pos =>
    have run1 := (RunStep.store Bi σ ("STK") (nx) (L 1) (σ.vars "sp" - 2) (1) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) 1
    have run2 := (RunStep.ite_true Bi (Cond.eq (G "STK" nx) (G "STK" tp)) (Com.store "STK" nx (L 1)) (Com.store "STK" nx (L 0)) σ (stateAfter1) (1 + nx.size + (L 1).size) (RunStep.cond_eq_true Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run1)
    have run3 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
    have run4 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
    have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run4)
    have run6 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run5)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run6 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  case' neg =>
    have run7 := (RunStep.store Bi σ ("STK") (nx) (L 0) (σ.vars "sp" - 2) (0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter4 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) 0
    have run8 := (RunStep.ite_false Bi (Cond.eq (G "STK" nx) (G "STK" tp)) (Com.store "STK" nx (L 1)) (Com.store "STK" nx (L 0)) σ (stateAfter4) (1 + nx.size + (L 0).size) (RunStep.cond_eq_false Bi σ (G "STK" nx) (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run7)
    have run9 := (RunStep.assign Bi (stateAfter4) ("sp") (mi (V "sp") (L 1)) ((stateAfter4).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter4) (V "sp") (L 1) ((stateAfter4).vars "sp") (1) (RunStep.eval_var Bi (stateAfter4) ("sp") (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter4) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter5 : Lax808846Proofs.Imp.Env := (stateAfter4).setVar "sp" ((stateAfter4).vars "sp" - 1)
    have run10 := (RunStep.assign Bi (stateAfter5) ("pc") (pl (V "pc") (L 1)) ((stateAfter5).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter5) (V "pc") (L 1) ((stateAfter5).vars "pc") (1) (RunStep.eval_var Bi (stateAfter5) ("pc") (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter5) (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter5, stateAfter4] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter6 : Lax808846Proofs.Imp.Env := (stateAfter5).setVar "pc" ((stateAfter5).vars "pc" + 1)
    have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run9 run10)
    have run12 := (RunStep.seq _ _ _ _ _ _ _ _ run8 run11)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run12 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter6, stateAfter5, stateAfter4] at *
  rotate_left
  · have h : a = b := by omega
    rw [if_pos h]; exact abs_bin hA hC hB.stkLen hst 1
  · have h : ¬ a = b := by omega
    rw [if_neg h]; exact abs_bin hA hC hB.stkLen hst 0

theorem core_slide : Core bSlide 40 .slide := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨v, u, r, hst, rfl⟩ := inv_slide hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  unfold bSlide
  have run1 := (RunStep.store Bi σ ("STK") (nx) (G "STK" tp) (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 2) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
  have run3 := (RunStep.assign Bi (stateAfter2) ("pc") (pl (V "pc") (L 1)) ((stateAfter2).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter2) (V "pc") (L 1) ((stateAfter2).vars "pc") (1) (RunStep.eval_var Bi (stateAfter2) ("pc") (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter2) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter2, stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter3 : Lax808846Proofs.Imp.Env := (stateAfter2).setVar "pc" ((stateAfter2).vars "pc" + 1)
  have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
  have run5 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run4)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run5 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter3, stateAfter2, stateAfter1] at *
  rw [g1]
  exact abs_bin hA hC hB.stkLen hst _

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMRamOps2` -/

section

/-!
# one-step lemmas, part 2 — heap, tests, jumps, calls, `halt`

`cons`, `fst`, `snd`, `isNat`, `jz`, `jmp`, `call`, `ret`, `halt`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## Inversion of `Prog.step` -/

theorem inv_cons {P : Prog} {s s' : St} (hc : P.code s.pc = .cons) (h : P.step s = some s') :
    ∃ b a r, s.stk = b :: a :: r ∧
      s' = { s with pc := s.pc + 1, stk := (P.B + s.heap.length) :: r, heap := s.heap ++ [(a, b)] } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i b a r hst; exact ⟨b, a, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_fst {P : Prog} {s s' : St} (hc : P.code s.pc = .fst) (h : P.step s = some s') :
    ∃ w r c, s.stk = w :: r ∧ P.B ≤ w ∧ s.heap[w - P.B]? = some c ∧
      s' = { s with pc := s.pc + 1, stk := c.1 :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r hst
    split at h
    · rename_i hle
      split at h
      · rename_i c hc'; exact ⟨w, r, c, hst, hle, hc', (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem inv_snd {P : Prog} {s s' : St} (hc : P.code s.pc = .snd) (h : P.step s = some s') :
    ∃ w r c, s.stk = w :: r ∧ P.B ≤ w ∧ s.heap[w - P.B]? = some c ∧
      s' = { s with pc := s.pc + 1, stk := c.2 :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r hst
    split at h
    · rename_i hle
      split at h
      · rename_i c hc'; exact ⟨w, r, c, hst, hle, hc', (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · simp at h

theorem inv_isNat {P : Prog} {s s' : St} (hc : P.code s.pc = .isNat) (h : P.step s = some s') :
    ∃ w r, s.stk = w :: r ∧
      s' = { s with pc := s.pc + 1, stk := (if w < P.B then 1 else 0) :: r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r hst; exact ⟨w, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_jz {P : Prog} {s s' : St} {k : ℕ} (hc : P.code s.pc = .jz k) (h : P.step s = some s') :
    ∃ w r, s.stk = w :: r ∧
      s' = { s with pc := if w = 0 then s.pc + 1 + k else s.pc + 1, stk := r } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r hst; exact ⟨w, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_jmp {P : Prog} {s s' : St} {k : ℕ} (hc : P.code s.pc = .jmp k) (h : P.step s = some s') :
    s' = { s with pc := s.pc + 1 + k } := by
  simp only [Prog.step, hc] at h
  exact (Option.some.inj h).symm

theorem inv_call {P : Prog} {s s' : St} {n : ℕ} (hc : P.code s.pc = .call n) (h : P.step s = some s') :
    ∃ f r, s.stk = f :: r ∧
      s' = { s with pc := P.ft f, stk := r, ret := (s.pc + 1, r.length - n) :: s.ret } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i f r hst; exact ⟨f, r, hst, (Option.some.inj h).symm⟩
  · simp at h

theorem inv_ret {P : Prog} {s s' : St} (hc : P.code s.pc = .ret) (h : P.step s = some s') :
    ∃ w r pc' h' rs, s.stk = w :: r ∧ s.ret = (pc', h') :: rs ∧
      s' = { s with pc := pc', stk := w :: r.drop (r.length - h'), ret := rs } := by
  simp only [Prog.step, hc] at h
  split at h
  · rename_i w r pc' h' rs hst hret; exact ⟨w, r, pc', h', rs, hst, hret, (Option.some.inj h).symm⟩
  · simp at h

/-! ## `cons` -/

theorem core_cons : Core bCons 40 .cons := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨b, a, r, hst, rfl⟩ := inv_cons hc hs
  obtain ⟨hbW, haW, hsp, hspW, hl, g1, g2⟩ := bin_facts hA hC hB hst
  have hvW : P.B + s.heap.length ≤ W := hB'.stk _ (by simp)
  have hhW : s.heap.length + 1 ≤ W := by have := hB'.heapLen; simpa using this
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hhp := hA.hp
  have htb := hC.tb
  have hlA : (σ.arrs "HA").length = W + 1 := hC.len "HA" (by simp [arrNames])
  have hlB : (σ.arrs "HB").length = W + 1 := hC.len "HB" (by simp [arrNames])
  have hsum : σ.vars "B" + σ.vars "hp" ≤ W := by rw [htb, hhp]; exact hvW
  unfold bCons
  have run1 := (RunStep.store Bi σ ("HA") (V "hp") (G "STK" nx) (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0) (RunStep.eval_var Bi σ ("hp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("STK") (nx) (σ.vars "sp" - 2) (RunStep.eval_sub Bi σ (V "sp") (L 2) (σ.vars "sp") (2) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  refine (fun (bound1 : ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0 < Bi) => ?_) ?_
  have run2 := (RunStep.store Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) ("HB") (V "hp") (G "STK" tp) ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0) (RunStep.eval_var Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) ("hp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) ("STK") (tp) ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) (RunStep.eval_sub Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) (V "sp") (L 1) ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp") (1) (RunStep.eval_var Bi (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) bound1) (by first | assumption | omega | (simp <;> omega) | simp_all))
  have run3 := (RunStep.store Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) ("STK") (nx) (pl (V "B") (V "hp")) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp") (RunStep.eval_sub Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) (V "sp") (L 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp") (2) (RunStep.eval_var Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (2) ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_add Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) (V "B") (V "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp") (RunStep.eval_var Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) ("B") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)) ("hp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  have run4 := (RunStep.assign Bi (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")) ("hp") (pl (V "hp") (L 1)) ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1) (RunStep.eval_add Bi (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")) (V "hp") (L 1) ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp") (1) (RunStep.eval_var Bi (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")) ("hp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run5 := (RunStep.assign Bi ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)) ("sp") (mi (V "sp") (L 1)) (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1) (RunStep.eval_sub Bi ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)) (V "sp") (L 1) (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp") (1) (RunStep.eval_var Bi ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run6 := (RunStep.assign Bi (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)) ("pc") (pl (V "pc") (L 1)) ((((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)).vars "pc" + 1) (RunStep.eval_add Bi (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)) (V "pc") (L 1) ((((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)).vars "pc") (1) (RunStep.eval_var Bi (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)) ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).setVar "sp" (((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).setVar "hp" ((((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).setArr "STK" (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "sp" - 2) (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "B" + ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).setArr "HB" ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "hp") (((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).arrs "STK").getD ((σ.setArr "HA" (σ.vars "hp") ((σ.arrs "STK").getD (σ.vars "sp" - 2) 0)).vars "sp" - 1) 0)).vars "hp")).vars "hp" + 1)).vars "sp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run7 := (RunStep.seq _ _ _ _ _ _ _ _ run5 run6)
  have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run7)
  have run9 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run8)
  have run10 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run9)
  have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run10)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run11 (by first | (simp <;> omega) | omega), ?_⟩
  all_goals try ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); omega)
  (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  rw [g1, g2]
  have hstk : Pfx (r.reverse ++ [a, b]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hpc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hhp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hstk.write (k := σ.vars "sp" - 2) (by rw [hsp]; simp) (by omega) (σ.vars "B" + σ.vars "hp")
    rw [htb, hhp] at this ⊢
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.ha.push (k := σ.vars "hp") (by rw [hhp]; simp) (by omega) a
    rw [hhp] at this ⊢
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.hb.push (k := σ.vars "hp") (by rw [hhp]; simp) (by omega) b
    rw [hhp] at this ⊢
    simpa using this

/-! ## `fst`, `snd`, `isNat` -/

/-- The tower of the blocks that overwrite the top of the stack and advance `pc`. -/
def twTop (σ : Env) (v : ℕ) : Env :=
  (σ.setArr "STK" (σ.vars "sp" - 1) v).setVar "pc" ((σ.setArr "STK" (σ.vars "sp" - 1) v).vars "pc" + 1)

theorem abs_top {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hlen : s.stk.length ≤ W) {w : ℕ} {r : List ℕ} (hst : s.stk = w :: r) (v : ℕ) :
    Abs ⟨s.pc + 1, v :: r, s.ret, s.heap⟩ (twTop σ v) := by
  have hsp : σ.vars "sp" = r.length + 1 := by rw [hA.sp, hst]; simp
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hstk : Pfx (r.reverse ++ [w]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  have hlen' : r.length + 1 ≤ W := by rw [hst] at hlen; simpa using hlen
  unfold twTop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hA.pc]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hstk.write (k := σ.vars "sp" - 1) (by rw [hsp]; simp) (by omega) v
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

theorem top_facts {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) {w : ℕ} {r : List ℕ} (hst : s.stk = w :: r) :
    w ≤ W ∧ σ.vars "sp" = r.length + 1 ∧ r.length + 1 ≤ W ∧
    (σ.arrs "STK").length = W + 1 ∧ (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 = w := by
  refine ⟨hB.stk w (by simp [hst]), by rw [hA.sp, hst]; simp, ?_, hC.len "STK" (by simp [arrNames]),
    stk_top hA hst⟩
  have := hB.stkLen; rw [hst] at this; simp at this; omega

theorem core_fst : Core bFst 40 .fst := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, c, hst, hle, hheap, rfl⟩ := inv_fst hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hvW : c.1 ≤ W := hB'.stk _ (by simp)
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have htb := hC.tb
  have hlA : (σ.arrs "HA").length = W + 1 := hC.len "HA" (by simp [arrNames])
  have hidx : w - P.B < s.heap.length := (List.getElem?_eq_some_iff.mp hheap).1
  have hhW : s.heap.length ≤ W := hB.heapLen
  have hHA : (σ.arrs "HA").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0 = c.1 := by
    rw [g1, htb, List.getD_eq_getElem?_getD]
    have : (σ.arrs "HA")[w - P.B]? = some c.1 := by
      apply hA.ha.get; simp [hheap]
    rw [this]; rfl
  unfold bFst
  have run1 := (RunStep.store Bi σ ("STK") (tp) (G "HA" (mi (G "STK" tp) (V "B"))) (σ.vars "sp" - 1) ((σ.arrs "HA").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("HA") (mi (G "STK" tp) (V "B")) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") (RunStep.eval_sub Bi σ (G "STK" tp) (V "B") ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (σ.vars "B") (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("B") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 1) ((σ.arrs "HA").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("pc") (pl (V "pc") (L 1)) ((stateAfter1).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter1) (V "pc") (L 1) ((stateAfter1).vars "pc") (1) (RunStep.eval_var Bi (stateAfter1) ("pc") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "pc" ((stateAfter1).vars "pc" + 1)
  have run3 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run2)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run3 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter2, stateAfter1] at *
  rw [hHA]
  exact abs_top hA hC hB.stkLen hst _

theorem core_snd : Core bSnd 40 .snd := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, c, hst, hle, hheap, rfl⟩ := inv_snd hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hvW : c.2 ≤ W := hB'.stk _ (by simp)
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have htb := hC.tb
  have hlA : (σ.arrs "HB").length = W + 1 := hC.len "HB" (by simp [arrNames])
  have hidx : w - P.B < s.heap.length := (List.getElem?_eq_some_iff.mp hheap).1
  have hhW : s.heap.length ≤ W := hB.heapLen
  have hHB : (σ.arrs "HB").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0 = c.2 := by
    rw [g1, htb, List.getD_eq_getElem?_getD]
    have : (σ.arrs "HB")[w - P.B]? = some c.2 := by
      apply hA.hb.get; simp [hheap]
    rw [this]; rfl
  unfold bSnd
  have run1 := (RunStep.store Bi σ ("STK") (tp) (G "HB" (mi (G "STK" tp) (V "B"))) (σ.vars "sp" - 1) ((σ.arrs "HB").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_get Bi σ ("HB") (mi (G "STK" tp) (V "B")) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") (RunStep.eval_sub Bi σ (G "STK" tp) (V "B") ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (σ.vars "B") (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("B") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 1) ((σ.arrs "HB").getD ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0 - σ.vars "B") 0)
  have run2 := (RunStep.assign Bi (stateAfter1) ("pc") (pl (V "pc") (L 1)) ((stateAfter1).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter1) (V "pc") (L 1) ((stateAfter1).vars "pc") (1) (RunStep.eval_var Bi (stateAfter1) ("pc") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "pc" ((stateAfter1).vars "pc" + 1)
  have run3 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run2)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run3 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter2, stateAfter1] at *
  rw [hHB]
  exact abs_top hA hC hB.stkLen hst _

theorem core_isNat : Core bIsNat 40 .isNat := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, hst, rfl⟩ := inv_isNat hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hpcW : s.pc + 1 ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have htb := hC.tb
  have hPB := hC.bW
  unfold bIsNat
  by_cases branch1 : (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 < σ.vars "B"
  case' pos =>
    have run1 := (RunStep.store Bi σ ("STK") (tp) (L 1) (σ.vars "sp" - 1) (1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 1) 1
    have run2 := (RunStep.ite_true Bi (Cond.lt (G "STK" tp) (V "B")) (Com.store "STK" tp (L 1)) (Com.store "STK" tp (L 0)) σ (stateAfter1) (1 + tp.size + (L 1).size) (RunStep.cond_lt_true Bi σ (G "STK" tp) (V "B") ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (σ.vars "B") (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("B") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run1)
    have run3 := (RunStep.assign Bi (stateAfter1) ("pc") (pl (V "pc") (L 1)) ((stateAfter1).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter1) (V "pc") (L 1) ((stateAfter1).vars "pc") (1) (RunStep.eval_var Bi (stateAfter1) ("pc") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "pc" ((stateAfter1).vars "pc" + 1)
    have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run4 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter2, stateAfter1] at *
  case' neg =>
    have run5 := (RunStep.store Bi σ ("STK") (tp) (L 0) (σ.vars "sp" - 1) (0) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
    let stateAfter3 : Lax808846Proofs.Imp.Env := σ.setArr "STK" (σ.vars "sp" - 1) 0
    have run6 := (RunStep.ite_false Bi (Cond.lt (G "STK" tp) (V "B")) (Com.store "STK" tp (L 1)) (Com.store "STK" tp (L 0)) σ (stateAfter3) (1 + tp.size + (L 0).size) (RunStep.cond_lt_false Bi σ (G "STK" tp) (V "B") ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (σ.vars "B") (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("B") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run5)
    have run7 := (RunStep.assign Bi (stateAfter3) ("pc") (pl (V "pc") (L 1)) ((stateAfter3).vars "pc" + 1) (RunStep.eval_add Bi (stateAfter3) (V "pc") (L 1) ((stateAfter3).vars "pc") (1) (RunStep.eval_var Bi (stateAfter3) ("pc") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter3) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter4 : Lax808846Proofs.Imp.Env := (stateAfter3).setVar "pc" ((stateAfter3).vars "pc" + 1)
    have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run6 run7)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run8 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter4, stateAfter3] at *
  rotate_left
  · have h : w < P.B := by omega
    rw [if_pos h]; exact abs_top hA hC hB.stkLen hst 1
  · have h : ¬ w < P.B := by omega
    rw [if_neg h]; exact abs_top hA hC hB.stkLen hst 0

/-! ## `jz`, `jmp` -/

/-- The tower of `jz`: `pc := v`, `sp := sp - 1`. -/
def twJz (σ : Env) (v : ℕ) : Env :=
  (σ.setVar "pc" v).setVar "sp" ((σ.setVar "pc" v).vars "sp" - 1)

theorem abs_jz {s : St} {σ : Env} (hA : Abs s σ) {w : ℕ} {r : List ℕ}
    (hst : s.stk = w :: r) (v : ℕ) :
    Abs ⟨v, r, s.ret, s.heap⟩ (twJz σ v) := by
  have hsp : σ.vars "sp" = r.length + 1 := by rw [hA.sp, hst]; simp
  have hstk : Pfx (r.reverse ++ [w]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  unfold twJz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hstk.left
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

theorem core_jz (k : ℕ) : Core bJz 40 (.jz k) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, hst, rfl⟩ := inv_jz hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hpcW : (if w = 0 then s.pc + 1 + k else s.pc + 1) ≤ W := hB'.pc
  have hpcW1 : s.pc + 1 ≤ W := by split_ifs at hpcW <;> omega
  have hpcW2 : w = 0 → s.pc + 1 + k ≤ W := fun h => by simpa [h] using hpcW
  have hB18 := hC.bi
  have hpc := hA.pc
  have hoa : σ.vars "oa" = k := hf.oa
  unfold bJz
  by_cases branch1 : (σ.arrs "STK").getD (σ.vars "sp" - 1) 0 = 0
  case' pos =>
    have run1 := (RunStep.assign Bi σ ("pc") (pl (pl (V "pc") (L 1)) (V "oa")) (σ.vars "pc" + 1 + σ.vars "oa") (RunStep.eval_add Bi σ (pl (V "pc") (L 1)) (V "oa") (σ.vars "pc" + 1) (σ.vars "oa") (RunStep.eval_add Bi σ (V "pc") (L 1) (σ.vars "pc") (1) (RunStep.eval_var Bi σ ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setVar "pc" (σ.vars "pc" + 1 + σ.vars "oa")
    have run2 := (RunStep.ite_true Bi (Cond.eq (G "STK" tp) (L 0)) (Com.assign "pc" (pl (pl (V "pc") (L 1)) (V "oa"))) (incPc) σ (stateAfter1) (1 + (pl (pl (V "pc") (L 1)) (V "oa")).size) (RunStep.cond_eq_true Bi σ (G "STK" tp) (L 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (0) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run1)
    have run3 := (RunStep.assign Bi (stateAfter1) ("sp") (mi (V "sp") (L 1)) ((stateAfter1).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter1) (V "sp") (L 1) ((stateAfter1).vars "sp") (1) (RunStep.eval_var Bi (stateAfter1) ("sp") (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter1) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter1] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter2 : Lax808846Proofs.Imp.Env := (stateAfter1).setVar "sp" ((stateAfter1).vars "sp" - 1)
    have run4 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run3)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run4 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter2, stateAfter1] at *
  case' neg =>
    have run5 := (RunStep.assign Bi σ ("pc") (pl (V "pc") (L 1)) (σ.vars "pc" + 1) (RunStep.eval_add Bi σ (V "pc") (L 1) (σ.vars "pc") (1) (RunStep.eval_var Bi σ ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter3 : Lax808846Proofs.Imp.Env := σ.setVar "pc" (σ.vars "pc" + 1)
    have run6 := (RunStep.ite_false Bi (Cond.eq (G "STK" tp) (L 0)) (Com.assign "pc" (pl (pl (V "pc") (L 1)) (V "oa"))) (incPc) σ (stateAfter3) (1 + (pl (V "pc") (L 1)).size) (RunStep.cond_eq_false Bi σ (G "STK" tp) (L 0) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (0) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (0) σ (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run5)
    have run7 := (RunStep.assign Bi (stateAfter3) ("sp") (mi (V "sp") (L 1)) ((stateAfter3).vars "sp" - 1) (RunStep.eval_sub Bi (stateAfter3) (V "sp") (L 1) ((stateAfter3).vars "sp") (1) (RunStep.eval_var Bi (stateAfter3) ("sp") (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (stateAfter3) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)) (by (try dsimp only [stateAfter3] at *) <;> first | assumption | omega | (simp <;> omega) | simp_all)))
    let stateAfter4 : Lax808846Proofs.Imp.Env := (stateAfter3).setVar "sp" ((stateAfter3).vars "sp" - 1)
    have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run6 run7)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run8 (by first | (simp <;> omega) | omega), ?_⟩
    try dsimp only [stateAfter4, stateAfter3] at *
  rotate_left
  · have h : w = 0 := by omega
    rw [if_pos h]
    rw [hpc, hoa]
    exact abs_jz hA hst _
  · have h : ¬ w = 0 := by omega
    rw [if_neg h]
    rw [hpc]
    exact abs_jz hA hst _

theorem core_jmp (k : ℕ) : Core bJmp 40 (.jmp k) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  have hs' := inv_jmp hc hs
  subst hs'
  have hpcW : s.pc + 1 + k ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hoa : σ.vars "oa" = k := hf.oa
  unfold bJmp
  have run1 := (RunStep.assign Bi σ ("pc") (pl (pl (V "pc") (L 1)) (V "oa")) (σ.vars "pc" + 1 + σ.vars "oa") (RunStep.eval_add Bi σ (pl (V "pc") (L 1)) (V "oa") (σ.vars "pc" + 1) (σ.vars "oa") (RunStep.eval_add Bi σ (V "pc") (L 1) (σ.vars "pc") (1) (RunStep.eval_var Bi σ ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi σ ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  let stateAfter1 : Lax808846Proofs.Imp.Env := σ.setVar "pc" (σ.vars "pc" + 1 + σ.vars "oa")
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run1 (by first | (simp <;> omega) | omega), ?_⟩
  try dsimp only [stateAfter1] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hpc, hoa]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.sp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.stk
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-! ## `halt` -/

theorem halt_run {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ) :
    ∃ σ', Run Bi bHalt σ σ' 4 ∧ Abs s σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = 0 := by
  have hB18 := hC.bi
  obtain ⟨σ', hr, rfl⟩ : ∃ σ', Run Bi bHalt σ σ' 4 ∧ σ' = σ.setVar "run" 0 := by
    unfold bHalt
    have run1 := (RunStep.assign Bi σ ("run") (L 0) (0) (RunStep.eval_lit Bi (0) σ (by first | assumption | omega | (simp <;> omega) | simp_all)))
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run1 (by first | (simp <;> omega) | omega), ?_⟩
    rfl
  refine ⟨_, hr, ?_, hC.of_run hr (by decide) (by decide) (by decide) (by decide), by simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.pc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.sp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.stk
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMRamOps3` -/

section

/-!
# one-step lemmas, part 3 — `call` and `ret`
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## `call` -/

theorem core_call (n : ℕ) : Core bCall 40 (.call n) := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨f, r, hst, rfl⟩ := inv_call hc hs
  obtain ⟨hfW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hp1 : s.pc + 1 ≤ W := (hB'.ret (s.pc + 1, r.length - n) (by simp)).1
  have hp2 : r.length - n ≤ W := (hB'.ret (s.pc + 1, r.length - n) (by simp)).2
  have hrpW : s.ret.length + 1 ≤ W := by have := hB'.retLen; simpa using this
  have hftW : P.ft f ≤ W := hB'.pc
  have hB18 := hC.bi
  have hpc := hA.pc
  have hrp := hA.rp
  have hoa : σ.vars "oa" = n := hf.oa
  have hnB : n < Bi := by
    have := hC.opa_lt s.pc hB.pc
    rwa [hc] at this
  have hlP : (σ.arrs "RETPC").length = W + 1 := hC.len "RETPC" (by simp [arrNames])
  have hlH : (σ.arrs "RETH").length = W + 1 := hC.len "RETH" (by simp [arrNames])
  have hlF : (σ.arrs "FT").length = W + 1 := hC.len "FT" (by simp [arrNames])
  have hFT : (σ.arrs "FT").getD f 0 = P.ft f := by
    rw [List.getD_eq_getElem?_getD, hC.ft f hfW]; rfl
  have hstk : Pfx (r.reverse ++ [f]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  unfold bCall
  have run1 := (RunStep.assign Bi σ ("t1") (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run2 := (RunStep.assign Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("sp") (mi (V "sp") (L 1)) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1) (RunStep.eval_sub Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) (V "sp") (L 1) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp") (1) (RunStep.eval_var Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  have run3 := (RunStep.store Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) ("RETPC") (V "rp") (pl (V "pc") (L 1)) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1) (RunStep.eval_var Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_add Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) (V "pc") (L 1) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc") (1) (RunStep.eval_var Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  have run4 := (RunStep.store Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) ("RETH") (V "rp") (mi (V "sp") (V "oa")) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa") (RunStep.eval_var Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_sub Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) (V "sp") (V "oa") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa") (RunStep.eval_var Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)) ("oa") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all))
  have run5 := (RunStep.assign Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")) ("rp") (pl (V "rp") (L 1)) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1) (RunStep.eval_add Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")) (V "rp") (L 1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp") (1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  refine (fun (bound1 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1" < Bi) => ?_) ?_
  refine (fun (bound2 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1" < ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).arrs "FT").length) => ?_) ?_
  refine (fun (bound3 : ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).arrs "FT").getD ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1") 0 < Bi) => ?_) ?_
  have run6 := (RunStep.assign Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)) ("pc") (G "FT" (V "t1")) (((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).arrs "FT").getD ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1") 0) (RunStep.eval_get Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)) ("FT") (V "t1") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)).vars "t1") (RunStep.eval_var Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).setVar "rp" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).setArr "RETH" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "rp") ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "sp" - (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).setArr "RETPC" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "rp") (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "sp" ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "sp" - 1)).vars "pc" + 1)).vars "oa")).vars "rp" + 1)) ("t1") bound1) bound2 bound3))
  have run7 := (RunStep.seq _ _ _ _ _ _ _ _ run5 run6)
  have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run7)
  have run9 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run8)
  have run10 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run9)
  have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run10)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run11 (by first | (simp <;> omega) | omega), ?_⟩
  all_goals try (first | ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); omega) | ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [g1]; omega))
  (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  rw [g1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hFT]
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hsp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [hrp]; simp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hstk.left
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.rpc.push (k := σ.vars "rp") (by rw [hrp]; simp) (by omega) (σ.vars "pc" + 1)
    rw [hpc] at this ⊢
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
    have := hA.rh.push (k := σ.vars "rp") (by rw [hrp]; simp) (by omega) (r.length - n)
    have e : σ.vars "sp" - 1 - σ.vars "oa" = r.length - n := by omega
    rw [e]
    simpa using this
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-! ## `ret` -/

theorem pfx_ret {r arr : List ℕ} {w h k : ℕ} (hs : Pfx (r.reverse ++ [w]) arr) (hk : k = min h r.length)
    (hlt : k < arr.length) : Pfx (w :: r.drop (r.length - h)).reverse (arr.set k w) := by
  have e1 : (w :: r.drop (r.length - h)).reverse = r.reverse.take h ++ [w] := by
    rw [List.reverse_cons, ← List.take_reverse]
  rw [e1]
  have hs' : Pfx (r.reverse.take h ++ (r.reverse.drop h ++ [w])) arr := by
    rw [← List.append_assoc, List.take_append_drop]; exact hs
  exact hs'.write (by simp [hk]) hlt w

theorem abs_ret {P : Prog} {W Bi : ℕ} {s : St} {σ σ' : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    {w : ℕ} {r : List ℕ} {pc' h : ℕ} {rs : List (ℕ × ℕ)} (hst : s.stk = w :: r)
    (hret : s.ret = (pc', h) :: rs) (hlt : min h r.length < W + 1)
    (e1 : σ'.vars "pc" = pc') (e2 : σ'.vars "sp" = min h r.length + 1) (e3 : σ'.vars "rp" = rs.length)
    (e4 : σ'.vars "hp" = s.heap.length)
    (e5 : σ'.arrs "STK" = (σ.arrs "STK").set (min h r.length) w)
    (e6 : σ'.arrs "RETPC" = σ.arrs "RETPC") (e7 : σ'.arrs "RETH" = σ.arrs "RETH")
    (e8 : σ'.arrs "HA" = σ.arrs "HA") (e9 : σ'.arrs "HB" = σ.arrs "HB") :
    Abs ⟨pc', w :: r.drop (r.length - h), rs, s.heap⟩ σ' := by
  have hl : (σ.arrs "STK").length = W + 1 := hC.len "STK" (by simp [arrNames])
  have hstk : Pfx (r.reverse ++ [w]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  have hrpc : Pfx ((s.ret.reverse.map Prod.fst)) (σ.arrs "RETPC") := hA.rpc
  have hrh : Pfx ((s.ret.reverse.map Prod.snd)) (σ.arrs "RETH") := hA.rh
  rw [hret] at hrpc hrh
  simp only [List.reverse_cons, List.map_append] at hrpc hrh
  refine ⟨e1, ?_, e3, e4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e2]; simp; omega
  · rw [e5]; exact pfx_ret hstk rfl (by omega)
  · rw [e6]; have := hrpc.left; simpa using this
  · rw [e7]; have := hrh.left; simpa using this
  · rw [e8]; exact hA.ha
  · rw [e9]; exact hA.hb

theorem core_ret : Core bRet 40 .ret := by
  intro P W Bi s s' σ hA hC hB hB' hc hs hf
  obtain ⟨w, r, pc', h, rs, hst, hret, rfl⟩ := inv_ret hc hs
  obtain ⟨hwW, hsp, hspW, hl, g1⟩ := top_facts hA hC hB hst
  have hpW : pc' ≤ W := (hB.ret (pc', h) (by simp [hret])).1
  have hhW : h ≤ W := (hB.ret (pc', h) (by simp [hret])).2
  have hrpW : rs.length + 1 ≤ W := by have := hB.retLen; rw [hret] at this; simpa using this
  have hrp : σ.vars "rp" = rs.length + 1 := by rw [hA.rp, hret]; simp
  have hB18 := hC.bi
  have hpc := hA.pc
  have hlP : (σ.arrs "RETPC").length = W + 1 := hC.len "RETPC" (by simp [arrNames])
  have hlH : (σ.arrs "RETH").length = W + 1 := hC.len "RETH" (by simp [arrNames])
  have hRH : (σ.arrs "RETH").getD (σ.vars "rp" - 1) 0 = h := by
    rw [List.getD_eq_getElem?_getD]
    have : (σ.arrs "RETH")[σ.vars "rp" - 1]? = some h := by
      apply hA.rh.get
      rw [hret, show σ.vars "rp" - 1 = rs.length by omega]; simp
    rw [this]; rfl
  have hRPC : (σ.arrs "RETPC").getD (σ.vars "rp" - 1) 0 = pc' := by
    rw [List.getD_eq_getElem?_getD]
    have : (σ.arrs "RETPC")[σ.vars "rp" - 1]? = some pc' := by
      apply hA.rpc.get
      rw [hret, show σ.vars "rp" - 1 = rs.length by omega]; simp
    rw [this]; rfl
  have hstk : Pfx (r.reverse ++ [w]) (σ.arrs "STK") := by
    have := hA.stk; rw [hst] at this; simpa using this
  have hdrop : (r.drop (r.length - h)).length ≤ r.length := by simp
  have hNL : (w :: r.drop (r.length - h)).length ≤ W := by simpa using hB'.stkLen
  unfold bRet
  have run1 := (RunStep.assign Bi σ ("t1") (G "STK" tp) ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0) (RunStep.eval_get Bi σ ("STK") (tp) (σ.vars "sp" - 1) (RunStep.eval_sub Bi σ (V "sp") (L 1) (σ.vars "sp") (1) (RunStep.eval_var Bi σ ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  refine (fun (bound1 : ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0 < Bi) => ?_) ?_
  have run2 := (RunStep.assign Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("t2") (G "RETH" (mi (V "rp") (L 1))) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0) (RunStep.eval_get Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("RETH") (mi (V "rp") (L 1)) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) (RunStep.eval_sub Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) (V "rp") (L 1) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp") (1) (RunStep.eval_var Bi (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) bound1))
  refine (fun (bound2 : (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0 < Bi) => ?_) ?_
  have run3 := (RunStep.assign Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) ("pc") (G "RETPC" (mi (V "rp") (L 1))) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0) (RunStep.eval_get Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) ("RETPC") (mi (V "rp") (L 1)) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) (RunStep.eval_sub Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) (V "rp") (L 1) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp") (1) (RunStep.eval_var Bi ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) bound2))
  have run4 := (RunStep.assign Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)) ("rp") (mi (V "rp") (L 1)) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) (RunStep.eval_sub Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)) (V "rp") (L 1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp") (1) (RunStep.eval_var Bi (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)) ("rp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  refine (fun (bound3 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2" < Bi) => ?_) ?_
  by_cases branch1 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2" < ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1
  case' pos =>
    have run5 := (RunStep.skip Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)))
    have run6 := (RunStep.ite_true Bi (Cond.lt (V "t2") tp) (Com.skip) (Com.assign "t2" tp) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (1) (RunStep.cond_lt_true Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "t2") (tp) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t2") bound3) (RunStep.eval_sub Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "sp") (L 1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp") (1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run5)
    refine (fun (bound4 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2" < Bi) => ?_) ?_
    refine (fun (bound5 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1" < Bi) => ?_) ?_
    refine (fun (bound6 : ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2" < (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).arrs "STK").length) => ?_) ?_
    have run7 := (RunStep.store Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("STK") (V "t2") (V "t1") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1") (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t2") bound4) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t1") bound5) bound6)
    refine (fun (bound7 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")).vars "t2" < Bi) => ?_) ?_
    refine (fun (bound8 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")).vars "t2" + 1 < Bi) => ?_) ?_
    have run8 := (RunStep.assign Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")) ("sp") (pl (V "t2") (L 1)) ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")).vars "t2" + 1) (RunStep.eval_add Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")) (V "t2") (L 1) ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")).vars "t2") (1) (RunStep.eval_var Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")) ("t2") bound7) (RunStep.eval_lit Bi (1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setArr "STK" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t1")) (by first | assumption | omega | (simp <;> omega) | simp_all)) bound8))
    have run9 := (RunStep.seq _ _ _ _ _ _ _ _ run7 run8)
    have run10 := (RunStep.seq _ _ _ _ _ _ _ _ run6 run9)
    have run11 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run10)
    have run12 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run11)
    have run13 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run12)
    have run14 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run13)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run14 (by first | (simp <;> omega) | omega), ?_⟩
  case' neg =>
    have run15 := (RunStep.assign Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t2") (tp) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1) (RunStep.eval_sub Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "sp") (L 1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp") (1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    have run16 := (RunStep.ite_false Bi (Cond.lt (V "t2") tp) (Com.skip) (Com.assign "t2" tp) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)) (1 + tp.size) (RunStep.cond_lt_false Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "t2") (tp) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "t2") (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("t2") bound3) (RunStep.eval_sub Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (V "sp") (L 1) (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp") (1) (RunStep.eval_var Bi ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) ("sp") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)) branch1) run15)
    refine (fun (bound9 : (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1" < Bi) => ?_) ?_
    have run17 := (RunStep.store Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)) ("STK") (V "t2") (V "t1") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1") (RunStep.eval_var Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)) ("t2") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)) ("t1") bound9) (by first | assumption | omega | (simp <;> omega) | simp_all))
    have run18 := (RunStep.assign Bi ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")) ("sp") (pl (V "t2") (L 1)) (((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")).vars "t2" + 1) (RunStep.eval_add Bi ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")) (V "t2") (L 1) (((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")).vars "t2") (1) (RunStep.eval_var Bi ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")) ("t2") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).setArr "STK" ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t2") ((((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).setVar "t2" (((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).setVar "rp" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).setVar "pc" ((((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).arrs "RETPC").getD (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).setVar "t2" (((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).arrs "RETH").getD ((σ.setVar "t1" ((σ.arrs "STK").getD (σ.vars "sp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1) 0)).vars "rp" - 1)).vars "sp" - 1)).vars "t1")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    have run19 := (RunStep.seq _ _ _ _ _ _ _ _ run17 run18)
    have run20 := (RunStep.seq _ _ _ _ _ _ _ _ run16 run19)
    have run21 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run20)
    have run22 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run21)
    have run23 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run22)
    have run24 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run23)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run24 (by first | (simp <;> omega) | omega), ?_⟩
  all_goals try (first | ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); omega) | ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); rw [g1]; omega))
  all_goals refine abs_ret hA hC hst hret (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  all_goals (try simp only [vars_setVar, arrs_setVar, ↓reduceIte, String.reduceEq, eq_self] at *)
  all_goals first
    | exact hRPC
    | exact hA.hp
    | omega
    | (rw [g1, hRH]; congr 1; omega)
    | (rw [g1]; congr 1; omega)

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMRamLoop` -/

section

/-!
# the dispatch loop

`refines_blkOp` collects the sixteen instruction lemmas; `turn_step` is one turn of `vmLoop` (fetch,
dispatch, execute) and `loop_run` runs the loop along a `StepsB` run, at cost `≤ 120 (n + 1) + 4`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

theorem opc_le (i : Instr) : opc i ≤ 16 := by cases i <;> simp [opc]

/-- Every instruction is refined by the block of its opcode (`halt` vacuously: it never steps). -/
theorem refines_blkOp (i : Instr) : Refines (blkOp (opc i)) 40 i := by
  cases i with
  | halt =>
    intro P W Bi s s' σ hA hC hB hB' hc hs hf
    simp [Prog.step, hc] at hs
  | lit n => exact (core_lit n).refines (by decide)
  | var i => exact (core_var i).refines (by decide)
  | add => exact core_add.refines (by decide)
  | sub => exact core_sub.refines (by decide)
  | mul => exact core_mul.refines (by decide)
  | lt => exact core_lt.refines (by decide)
  | eq => exact core_eq.refines (by decide)
  | cons => exact core_cons.refines (by decide)
  | fst => exact core_fst.refines (by decide)
  | snd => exact core_snd.refines (by decide)
  | isNat => exact core_isNat.refines (by decide)
  | jz k => exact (core_jz k).refines (by decide)
  | jmp k => exact (core_jmp k).refines (by decide)
  | slide => exact core_slide.refines (by decide)
  | call n => exact (core_call n).refines (by decide)
  | ret => exact core_ret.refines (by decide)

/-! ## The dispatch chain -/

theorem dispatchFrom_run {Bi K : ℕ} :
    ∀ (f k : ℕ) (σ σ' : Env), k ≤ σ.vars "op" → σ.vars "op" ≤ k + f → k + f < Bi →
      Run Bi (blkOp (σ.vars "op")) σ σ' K → Run Bi (dispatchFrom k f) σ σ' (4 * f + K) := by
  intro f
  induction f with
  | zero =>
    intro k σ σ' h1 h2 h3 h
    have e : σ.vars "op" = k := by omega
    rw [e] at h
    simpa [dispatchFrom] using h
  | succ f ih =>
    intro k σ σ' h1 h2 h3 h
    have hop : σ.vars "op" < Bi := by omega
    have hk : k < Bi := by omega
    have hev : (Expr.var "op").evalB Bi σ = some (σ.vars "op") := RunStep.eval_var Bi σ "op" hop
    have hel : (Expr.lit k).evalB Bi σ = some k := RunStep.eval_lit Bi k σ hk
    by_cases hc : σ.vars "op" = k
    · have hb := RunStep.cond_eq_true Bi σ (V "op") (L k) _ _ hev hel hc
      rw [hc] at h
      have := Run.ite_true (d := dispatchFrom (k + 1) f) hb h
      simp only [dispatchFrom]
      exact this.mono (by (try simp) <;> omega)
    · have hb := RunStep.cond_eq_false Bi σ (V "op") (L k) _ _ hev hel hc
      have := Run.ite_false (c := blkOp k) hb (ih (k + 1) σ σ' (by omega) (by omega) (by omega) h)
      simp only [dispatchFrom]
      exact this.mono (by (try simp) <;> omega)

theorem dispatch_run {Bi K : ℕ} (hBi : 17 < Bi) {σ σ' : Env} (hop : σ.vars "op" ≤ 16)
    (h : Run Bi (blkOp (σ.vars "op")) σ σ' K) : Run Bi bDispatch σ σ' (4 * 16 + K) :=
  dispatchFrom_run 16 0 σ σ' (by omega) (by omega) (by omega) h

/-! ## Fetch -/

theorem fetch_run {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) :
    ∃ σ', Run Bi bFetch σ σ' 6 ∧
      σ' = (σ.setVar "op" (opc (P.code s.pc))).setVar "oa" (opa (P.code s.pc)) := by
  have hpc : σ.vars "pc" = s.pc := hA.pc
  have hpcW : s.pc ≤ W := hB.pc
  have g1 : (σ.arrs "OP").getD (σ.vars "pc") 0 = opc (P.code s.pc) := by
    rw [hpc, List.getD_eq_getElem?_getD, hC.op _ hpcW]; rfl
  have g2 : (σ.arrs "OA").getD (σ.vars "pc") 0 = opa (P.code s.pc) := by
    rw [hpc, List.getD_eq_getElem?_getD, hC.oa _ hpcW]; rfl
  have hl1 : (σ.arrs "OP").length = W + 1 := hC.len "OP" (by simp [arrNames])
  have hl2 : (σ.arrs "OA").length = W + 1 := hC.len "OA" (by simp [arrNames])
  have ho : opc (P.code s.pc) ≤ 16 := opc_le _
  have ha : opa (P.code s.pc) < Bi := hC.opa_lt _ hpcW
  have hB18 := hC.bi
  unfold bFetch
  have run1 := (RunStep.assign Bi σ ("op") (G "OP" (V "pc")) ((σ.arrs "OP").getD (σ.vars "pc") 0) (RunStep.eval_get Bi σ ("OP") (V "pc") (σ.vars "pc") (RunStep.eval_var Bi σ ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) (by first | assumption | omega | (simp <;> omega) | simp_all)))
  refine (fun (bound1 : ((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).arrs "OA").getD ((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).vars "pc") 0 < Bi) => ?_) ?_
  have run2 := (RunStep.assign Bi (σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)) ("oa") (G "OA" (V "pc")) (((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).arrs "OA").getD ((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).vars "pc") 0) (RunStep.eval_get Bi (σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)) ("OA") (V "pc") ((σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)).vars "pc") (RunStep.eval_var Bi (σ.setVar "op" ((σ.arrs "OP").getD (σ.vars "pc") 0)) ("pc") (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all) bound1))
  have run3 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run2)
  refine ⟨_, RunStep.mono _ _ _ _ _ _ run3 (by first | (simp <;> omega) | omega), ?_⟩
  all_goals try ((simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); omega)
  (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  rw [g1, g2]

theorem abs_op_oa {s : St} {σ : Env} (hA : Abs s σ) (a b : ℕ) :
    Abs s ((σ.setVar "op" a).setVar "oa" b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.pc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.sp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hp
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.stk
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rpc
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.rh
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.ha
  · (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false]); exact hA.hb

/-! ## One turn of the loop -/

theorem turn_step {P : Prog} {W Bi : ℕ} {s s' : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) (hB' : s'.Bd W) (hs : P.step s = some s') (hrun : σ.vars "run" = 1) :
    ∃ σ', Run Bi bBody σ σ' 110 ∧ Abs s' σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = 1 := by
  obtain ⟨σ1, hr1, e1⟩ := fetch_run hA hC hB
  obtain ⟨i, hi⟩ : ∃ i, P.code s.pc = i := ⟨_, rfl⟩
  rw [hi] at e1
  have hA1 : Abs s σ1 := by rw [e1]; exact abs_op_oa hA _ _
  have hC1 : Cst P W Bi σ1 := hC.of_run hr1 (by decide) (by decide) (by decide) (by decide)
  have hop : σ1.vars "op" = opc i := by rw [e1]; (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])
  have hF : Fetched σ1 i := ⟨by rw [e1]; (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false])⟩
  have hrun1 : σ1.vars "run" = 1 := by rw [hr1.frame_var _ (by decide)]; exact hrun
  obtain ⟨σ2, hr2, hA2, hC2, hrun2⟩ := refines_blkOp i P W Bi s s' σ1 hA1 hC1 hB hB' hi hs hF
  have hd := dispatch_run (Bi := Bi) (K := 40) (by have := hC.bi; omega) (σ := σ1) (σ' := σ2)
    (by rw [hop]; exact opc_le i) (by rw [hop]; exact hr2)
  exact ⟨σ2, (hr1.seq hd).mono (by omega), hA2, hC2, by rw [hrun2, hrun1]⟩

theorem turn_halt {P : Prog} {W Bi : ℕ} {s : St} {σ : Env} (hA : Abs s σ) (hC : Cst P W Bi σ)
    (hB : s.Bd W) (hhalt : P.code s.pc = .halt) :
    ∃ σ', Run Bi bBody σ σ' 110 ∧ Abs s σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = 0 := by
  obtain ⟨σ1, hr1, e1⟩ := fetch_run hA hC hB
  rw [hhalt] at e1
  have hA1 : Abs s σ1 := by rw [e1]; exact abs_op_oa hA _ _
  have hC1 : Cst P W Bi σ1 := hC.of_run hr1 (by decide) (by decide) (by decide) (by decide)
  have hop : σ1.vars "op" = 0 := by rw [e1]; simp [opc]
  obtain ⟨σ2, hr2, hA2, hC2, hrun2⟩ := halt_run hA1 hC1
  have hd := dispatch_run (Bi := Bi) (K := 4) (by have := hC.bi; omega) (σ := σ1) (σ' := σ2)
    (by rw [hop]; omega) (by rw [hop]; exact hr2)
  exact ⟨σ2, (hr1.seq hd).mono (by omega), hA2, hC2, hrun2⟩

/-! ## The loop -/

theorem run_while_step {B : ℕ} {b : Cond} {c : Com} {σ σ1 σ2 : Env} {K1 K2 : ℕ}
    (hb : b.evalB B σ = some true) (h1 : Run B c σ σ1 K1) (h2 : Run B (.while b c) σ1 σ2 K2) :
    Run B (.while b c) σ σ2 (1 + b.size + K1 + K2) := by
  obtain ⟨k1, hk1, hbs1⟩ := h1
  obtain ⟨k2, hk2, hbs2⟩ := h2
  exact ⟨1 + b.size + k1 + k2, by omega, .while_true hb hbs1 hbs2⟩

theorem run_cond_true {Bi : ℕ} {σ : Env} (hB : 1 < Bi) (h : σ.vars "run" = 1) (hr : σ.vars "run" < Bi) :
    (Cond.eq (V "run") (L 1)).evalB Bi σ = some true :=
  RunStep.cond_eq_true Bi σ (V "run") (L 1) _ _ (RunStep.eval_var Bi σ "run" hr)
    (RunStep.eval_lit Bi 1 σ hB) h

theorem run_cond_false {Bi : ℕ} {σ : Env} (hB : 1 < Bi) (h : σ.vars "run" = 0) :
    (Cond.eq (V "run") (L 1)).evalB Bi σ = some false :=
  RunStep.cond_eq_false Bi σ (V "run") (L 1) _ _ (RunStep.eval_var Bi σ "run" (by omega))
    (RunStep.eval_lit Bi 1 σ hB) (by omega)

/-- **The loop.**  Along a bounded run `s → … → s'` ending at a `halt`, `vmLoop` started on a representation
of `s` (with `run = 1`) runs to a representation of `s'` with `run = 0`, at cost `≤ 120 (n + 1) + 4`. -/
theorem loop_run {P : Prog} {W Bi n : ℕ} {s s' : St} (h : StepsB P W n s s')
    (hhalt : P.code s'.pc = .halt) :
    ∀ σ, Abs s σ → Cst P W Bi σ → σ.vars "run" = 1 →
      ∃ σ', Run Bi vmLoop σ σ' (120 * (n + 1) + 4) ∧ Abs s' σ' ∧ Cst P W Bi σ' ∧ σ'.vars "run" = 0 := by
  induction h with
  | refl hb =>
    intro σ hA hC hrun
    have hB1 : 1 < Bi := by have := hC.bi; omega
    obtain ⟨σ1, hr, hA1, hC1, hrun1⟩ := turn_halt hA hC hb hhalt
    have hw := run_while_step (run_cond_true hB1 hrun (by omega)) hr
      (Run.while_false (c := bBody) (run_cond_false hB1 hrun1))
    exact ⟨σ1, by simpa [vmLoop] using hw.mono (by simp), hA1, hC1, hrun1⟩
  | @step s0 s1 s2 m hb hs hrest ih =>
    intro σ hA hC hrun
    have hB1 : 1 < Bi := by have := hC.bi; omega
    obtain ⟨σ1, hr, hA1, hC1, hrun1⟩ := turn_step hA hC hb hrest.bd_start hs hrun
    obtain ⟨σ2, hr2, hA2, hC2, hrun2⟩ := ih hhalt σ1 hA1 hC1 hrun1
    have hw := run_while_step (run_cond_true hB1 hrun (by omega)) hr hr2
    exact ⟨σ2, by simpa [vmLoop] using hw.mono (by simp; omega), hA2, hC2, hrun2⟩

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMCompile` -/

section

/-!
# the compiler `Tm → bytecode` and the assembled program

De Bruijn variables are resolved at compile time by a *depth function* `dep : ℕ → ℕ`: variable `i` of the
current environment lives at depth `dep i` of the value stack (0 = top).  A function body starts with
`dep = id` (its `k` arguments are on top of the stack, argument 0 on top); evaluating a sub-term with `j` more
cells on the stack shifts the depths by `j`; `letE` binds the new variable at depth 0.  Arguments of a call are
evaluated *last to first*, so that the argument list ends up on the stack with argument 0 on top.

Code of a function: `compile id body ++ [ret]`.  Program: `[lit main, call k, halt] ++` the functions `0 … N-1`
in order; `ft f` is the address of the code of `f`.
-/

namespace Lax689794Proofs.Fun.VM

def shiftDep (k : ℕ) (dep : ℕ → ℕ) : ℕ → ℕ := fun i => dep i + k

def letDep (dep : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => dep i + 1

mutual
/-- Code of a term under the depth function `dep`; it leaves the value on top of the stack. -/
def compile (dep : ℕ → ℕ) : Tm → List Instr
  | .lit n => [.lit n]
  | .var i => [.var (dep i)]
  | .add a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.add])
  | .sub a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.sub])
  | .mul a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.mul])
  | .lt a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.lt])
  | .eq a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.eq])
  | .cons a b => compile dep a ++ (compile (shiftDep 1 dep) b ++ [.cons])
  | .fst a => compile dep a ++ [.fst]
  | .snd a => compile dep a ++ [.snd]
  | .isNat a => compile dep a ++ [.isNat]
  | .ite c t e =>
    compile dep c ++ (Instr.jz ((compile dep t).length + 1) :: (compile dep t ++
      (Instr.jmp (compile dep e).length :: compile dep e)))
  | .letE a b => compile dep a ++ (compile (letDep dep) b ++ [.slide])
  | .call f args => compileArgs dep args ++ [.lit f, .call args.length]
  | .callv ft args =>
    compileArgs dep args ++ (compile (shiftDep args.length dep) ft ++ [.call args.length])
/-- Code of an argument list: last argument first, leaving the arguments on the stack, argument 0 on top. -/
def compileArgs (dep : ℕ → ℕ) : List Tm → List Instr
  | [] => []
  | t :: ts => compileArgs dep ts ++ compile (shiftDep ts.length dep) t
end

/-- The code of the table entry `f`: its body followed by `ret`; `halt` if `f` is not in the table. -/
def funCode (Δ : ℕ → Option Tm) (f : ℕ) : List Instr :=
  match Δ f with
  | some b => compile id b ++ [.ret]
  | none => [.halt]

/-- The driver: push the function id of `main`, call it with `k` arguments already on the stack, stop. -/
def stub (main k : ℕ) : List Instr := [.lit main, .call k, .halt]

/-- The program text for the functions `0 … N-1` with entry function `main` of arity `k`. -/
def progCode (Δ : ℕ → Option Tm) (N main k : ℕ) : List Instr :=
  stub main k ++ (List.range N).flatMap (funCode Δ)

/-- Address of the code of function `f` (functions are laid out in order after the 3-instruction stub). -/
def offset (Δ : ℕ → Option Tm) (f : ℕ) : ℕ := 3 + ((List.range f).map (fun g => (funCode Δ g).length)).sum

/-- The machine program of the table `Δ` (functions `< N`), entry `main` of arity `k`, number bound `B`. -/
def mkProg (Δ : ℕ → Option Tm) (N main k B : ℕ) : Prog where
  code := fun i => (progCode Δ N main k).getD i .halt
  ft := offset Δ
  len := (progCode Δ N main k).length
  B := B

/-- The list `l` sits in the code array of `P` at address `pc`. -/
def FitsAt (P : Prog) (pc : ℕ) (l : List Instr) : Prop :=
  pc + l.length ≤ P.len ∧ ∀ (i : ℕ) (h : i < l.length), P.code (pc + i) = l[i]

theorem FitsAt.append_left {P : Prog} {pc : ℕ} {l l' : List Instr} (h : FitsAt P pc (l ++ l')) :
    FitsAt P pc l := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 i (by simp; omega)
  rw [this]; simp [List.getElem_append_left hi]

theorem FitsAt.append_right {P : Prog} {pc : ℕ} {l l' : List Instr} (h : FitsAt P pc (l ++ l')) :
    FitsAt P (pc + l.length) l' := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 (l.length + i) (by simp; omega)
  rw [show pc + l.length + i = pc + (l.length + i) by omega, this]
  simp [List.getElem_append_right]

theorem FitsAt.tail {P : Prog} {pc : ℕ} {i : Instr} {l : List Instr} (h : FitsAt P pc (i :: l)) :
    FitsAt P (pc + 1) l := by
  have := FitsAt.append_right (l := [i]) (l' := l) (by simpa using h)
  simpa using this

theorem FitsAt.head {P : Prog} {pc : ℕ} {i : Instr} {l : List Instr} (h : FitsAt P pc (i :: l)) :
    P.code pc = i := by
  exact h.2 0 (by simp)

/-- The code array is the given list, the last element being followed by `halt`. -/
theorem fitsAt_of_sublist (L pre seg post : List Instr) (hL : L = pre ++ seg ++ post) (B : ℕ)
    (ft : ℕ → ℕ) :
    FitsAt { code := fun i => L.getD i .halt, ft := ft, len := L.length, B := B } pre.length seg := by
  subst hL
  refine ⟨by simp, fun i hi => ?_⟩
  show (pre ++ seg ++ post).getD (pre.length + i) .halt = seg[i]
  rw [List.getD_eq_getElem?_getD]
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  simp [List.getElem?_append_left hi, hi]

/-- Every function of the table lies in the assembled program at its offset. -/
theorem flatMap_split (Δ : ℕ → Option Tm) {N f : ℕ} (hf : f < N) :
    ∃ post, (List.range N).flatMap (funCode Δ) =
      (List.range f).flatMap (funCode Δ) ++ funCode Δ f ++ post := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hlt : f < N
    · obtain ⟨post, h⟩ := ih hlt
      exact ⟨post ++ funCode Δ N, by simp [h]⟩
    · have : f = N := by omega
      subst this
      exact ⟨[], by simp⟩

theorem offset_eq (Δ : ℕ → Option Tm) (f : ℕ) :
    offset Δ f = 3 + ((List.range f).flatMap (funCode Δ)).length := by
  simp [offset, List.length_flatMap]

/-- The program contains the code of every function `f < N` at `ft f`. -/
theorem mkProg_fits (Δ : ℕ → Option Tm) {N f : ℕ} (hf : f < N) (main k B : ℕ) :
    FitsAt (mkProg Δ N main k B) ((mkProg Δ N main k B).ft f) (funCode Δ f) := by
  obtain ⟨post, h⟩ := flatMap_split Δ hf
  have := fitsAt_of_sublist (progCode Δ N main k) (stub main k ++ (List.range f).flatMap (funCode Δ))
    (funCode Δ f) post (by simp [progCode, h]) B (offset Δ)
  have hoff : offset Δ f = (stub main k ++ (List.range f).flatMap (funCode Δ)).length := by
    rw [offset_eq]; simp [stub]; omega
  show FitsAt _ (offset Δ f) _
  rw [hoff]; exact this

/-- The stub at address 0. -/
theorem mkProg_stub (Δ : ℕ → Option Tm) (N main k B : ℕ) :
    FitsAt (mkProg Δ N main k B) 0 (stub main k) := by
  have := fitsAt_of_sublist (progCode Δ N main k) [] (stub main k) ((List.range N).flatMap (funCode Δ))
    (by simp [progCode]) B (offset Δ)
  simpa [mkProg] using this

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMSim` -/

section

/-!
# simulation `Ev ⇒ VM run` — infrastructure and the simple cases

`SimEv P ρ t v c` : whenever the code of `t` sits at the pc of a state `s` whose stack holds (a representation of)
the environment `ρ` according to the depth function `dep`, and `s` is inside the word budget `Cfg`, the machine
runs in at most `3c` steps, all states within the word bound `W`, to the state with the pc after the code, one
more value on the stack (a representation of `v`), the return stack unchanged and the heap extended by at most
`c` cells.
-/

namespace Lax689794Proofs.Fun.VM

/-! ## environments on the stack -/

/-- The environment `ρ` is on the stack `stk` (variable `i` at depth `dep i`), represented in the heap `H`. -/
def Env (B : ℕ) (H : List (ℕ × ℕ)) (dep : ℕ → ℕ) (ρ : List Val) (stk : List ℕ) : Prop :=
  ∀ i x, ρ[i]? = some x → ∃ w, stk[dep i]? = some w ∧ Rep B H w x

theorem Env.mono {B : ℕ} {H H' : List (ℕ × ℕ)} {dep ρ stk} (hH : HExt H H') (h : Env B H dep ρ stk) :
    Env B H' dep ρ stk := by
  intro i x hi
  obtain ⟨w, hw, hr⟩ := h i x hi
  exact ⟨w, hw, hr.mono hH⟩

theorem Env.push {B : ℕ} {H : List (ℕ × ℕ)} {dep ρ stk} (w : ℕ) (h : Env B H dep ρ stk) :
    Env B H (shiftDep 1 dep) ρ (w :: stk) := by
  intro i x hi
  obtain ⟨w', hw, hr⟩ := h i x hi
  exact ⟨w', by simpa [shiftDep] using hw, hr⟩

theorem Env.shift {B : ℕ} {H : List (ℕ × ℕ)} {dep ρ stk} (ws : List ℕ) (h : Env B H dep ρ stk) :
    Env B H (shiftDep ws.length dep) ρ (ws ++ stk) := by
  intro i x hi
  obtain ⟨w', hw, hr⟩ := h i x hi
  refine ⟨w', ?_, hr⟩
  rw [shiftDep, List.getElem?_append_right (by omega)]
  simpa using hw

theorem Env.letE {B : ℕ} {H : List (ℕ × ℕ)} {dep ρ stk} {u : Val} {w : ℕ} (hw : Rep B H w u)
    (h : Env B H dep ρ stk) : Env B H (letDep dep) (u :: ρ) (w :: stk) := by
  intro i x hi
  cases i with
  | zero =>
    simp at hi; subst hi
    exact ⟨w, by simp [letDep], hw⟩
  | succ i =>
    simp at hi
    obtain ⟨w', hw', hr⟩ := h i x hi
    exact ⟨w', by simpa [letDep] using hw', hr⟩

theorem Env.of_repl {B : ℕ} {H : List (ℕ × ℕ)} {ws : List ℕ} {vs : List Val} (h : RepL B H ws vs)
    (stk : List ℕ) : Env B H id vs (ws ++ stk) := by
  intro i x hi
  obtain ⟨w, hw, hr⟩ := h.get hi
  refine ⟨w, ?_, hr⟩
  have := (List.getElem?_eq_some_iff.mp hw).1
  rw [id, List.getElem?_append_left this]; exact hw

/-! ## the word budget and the conclusion -/

/-- Word budget for running a derivation of cost `c` from `s` inside the bound `W`. -/
structure Cfg (P : Prog) (W : ℕ) (s : St) (c : ℕ) : Prop where
  bd : s.Bd W
  len : P.len ≤ W
  heap : P.B + s.heap.length + c ≤ W
  stk : s.stk.length + 3 * c ≤ W
  ret : s.ret.length + 3 * c ≤ W

theorem Cfg.sub {P : Prog} {W : ℕ} {s : St} {c c' : ℕ} (h : Cfg P W s c) (hc : c' ≤ c) : Cfg P W s c' :=
  ⟨h.bd, h.len, by have := h.heap; omega, by have := h.stk; omega, by have := h.ret; omega⟩

/-- Passing from the state before a sub-run of cost `c₁` to the state after it (`s₁`): the budget for the
remaining cost `c₂`. -/
theorem Cfg.next {P : Prog} {W : ℕ} {s s₁ : St} {c c₁ c₂ : ℕ} (h : Cfg P W s c) (hc : c₁ + c₂ + 1 ≤ c)
    (hb : s₁.Bd W) (hheap : s₁.heap.length ≤ s.heap.length + c₁)
    (hstk : s₁.stk.length ≤ s.stk.length + c₁ + 1) (hret : s₁.ret.length ≤ s.ret.length) :
    Cfg P W s₁ c₂ :=
  ⟨hb, h.len, by have := h.heap; omega, by have := h.stk; omega, by have := h.ret; omega⟩

def Post (P : Prog) (W : ℕ) (s : St) (endpc : ℕ) (v : Val) (c : ℕ) : Prop :=
  ∃ n ≤ 3 * c, ∃ (w : ℕ) (H' : List (ℕ × ℕ)),
    StepsB P W n s ⟨endpc, w :: s.stk, s.ret, H'⟩ ∧ HExt s.heap H' ∧ Rep P.B H' w v ∧
      H'.length ≤ s.heap.length + c

def PostL (P : Prog) (W : ℕ) (s : St) (endpc : ℕ) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∃ n ≤ 3 * c, ∃ (ws : List ℕ) (H' : List (ℕ × ℕ)),
    StepsB P W n s ⟨endpc, ws ++ s.stk, s.ret, H'⟩ ∧ HExt s.heap H' ∧ RepL P.B H' ws vs ∧
      H'.length ≤ s.heap.length + c ∧ ws.length = ts.length

/-- The simulation statement for a term. -/
def SimEv (P : Prog) (ρ : List Val) (t : Tm) (v : Val) (c : ℕ) : Prop :=
  ∀ (dep : ℕ → ℕ) (W : ℕ) (s : St), FitsAt P s.pc (compile dep t) → Env P.B s.heap dep ρ s.stk →
    Cfg P W s c → Post P W s (s.pc + (compile dep t).length) v c

/-- The simulation statement for an argument list. -/
def SimEvL (P : Prog) (ρ : List Val) (ts : List Tm) (vs : List Val) (c : ℕ) : Prop :=
  ∀ (dep : ℕ → ℕ) (W : ℕ) (s : St), FitsAt P s.pc (compileArgs dep ts) → Env P.B s.heap dep ρ s.stk →
    Cfg P W s c → PostL P W s (s.pc + (compileArgs dep ts).length) ts vs c

/-! ## boundedness of updated states -/

theorem St.Bd.setStk {W : ℕ} {s : St} (h : s.Bd W) {pc : ℕ} {stk : List ℕ} (hpc : pc ≤ W)
    (hs : ∀ w ∈ stk, w ≤ W) (hl : stk.length ≤ W) : St.Bd W { s with pc := pc, stk := stk } :=
  ⟨hpc, hl, hs, h.retLen, h.ret, h.heapLen, h.heap⟩

theorem St.Bd.setPc {W : ℕ} {s : St} (h : s.Bd W) {pc : ℕ} (hpc : pc ≤ W) : St.Bd W { s with pc := pc } :=
  ⟨hpc, h.stkLen, h.stk, h.retLen, h.ret, h.heapLen, h.heap⟩

theorem St.Bd.cons {W : ℕ} {s : St} (h : s.Bd W) {pc w : ℕ} (hpc : pc ≤ W) (hw : w ≤ W)
    (hl : s.stk.length + 1 ≤ W) : St.Bd W { s with pc := pc, stk := w :: s.stk } :=
  h.setStk hpc (by simpa using ⟨hw, h.stk⟩) (by simpa using hl)

/-! ## single-step lemmas -/

theorem step_lit {P : Prog} {s : St} {n : ℕ} (h : P.code s.pc = .lit n) :
    P.step s = some ⟨s.pc + 1, n :: s.stk, s.ret, s.heap⟩ := by simp [Prog.step, h]

theorem step_var {P : Prog} {s : St} {i w : ℕ} (h : P.code s.pc = .var i) (hw : s.stk[i]? = some w) :
    P.step s = some ⟨s.pc + 1, w :: s.stk, s.ret, s.heap⟩ := by simp [Prog.step, h, hw]

theorem step_add {P : Prog} {s : St} (h : P.code s.pc = .add) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) : P.step s = some ⟨s.pc + 1, (x + y) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_sub {P : Prog} {s : St} (h : P.code s.pc = .sub) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) : P.step s = some ⟨s.pc + 1, (x - y) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_mul {P : Prog} {s : St} (h : P.code s.pc = .mul) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) : P.step s = some ⟨s.pc + 1, (x * y) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_lt {P : Prog} {s : St} (h : P.code s.pc = .lt) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) :
    P.step s = some ⟨s.pc + 1, (if x < y then 1 else 0) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_eq {P : Prog} {s : St} (h : P.code s.pc = .eq) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) :
    P.step s = some ⟨s.pc + 1, (if x = y then 1 else 0) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_cons {P : Prog} {s : St} (h : P.code s.pc = .cons) (x y : ℕ) (r : List ℕ)
    (hs : s.stk = y :: x :: r) :
    P.step s = some ⟨s.pc + 1, (P.B + s.heap.length) :: r, s.ret, s.heap ++ [(x, y)]⟩ := by
  simp [Prog.step, h, hs]

theorem step_fst {P : Prog} {s : St} (h : P.code s.pc = .fst) (p a b : ℕ) (r : List ℕ)
    (hs : s.stk = (P.B + p) :: r) (hp : s.heap[p]? = some (a, b)) :
    P.step s = some ⟨s.pc + 1, a :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs, hp]

theorem step_snd {P : Prog} {s : St} (h : P.code s.pc = .snd) (p a b : ℕ) (r : List ℕ)
    (hs : s.stk = (P.B + p) :: r) (hp : s.heap[p]? = some (a, b)) :
    P.step s = some ⟨s.pc + 1, b :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs, hp]

theorem step_isNat {P : Prog} {s : St} (h : P.code s.pc = .isNat) (w : ℕ) (r : List ℕ)
    (hs : s.stk = w :: r) :
    P.step s = some ⟨s.pc + 1, (if w < P.B then 1 else 0) :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_jz {P : Prog} {s : St} {k : ℕ} (h : P.code s.pc = .jz k) (w : ℕ) (r : List ℕ)
    (hs : s.stk = w :: r) :
    P.step s = some ⟨if w = 0 then s.pc + 1 + k else s.pc + 1, r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_jmp {P : Prog} {s : St} {k : ℕ} (h : P.code s.pc = .jmp k) :
    P.step s = some ⟨s.pc + 1 + k, s.stk, s.ret, s.heap⟩ := by
  simp [Prog.step, h]

theorem step_slide {P : Prog} {s : St} (h : P.code s.pc = .slide) (v u : ℕ) (r : List ℕ)
    (hs : s.stk = v :: u :: r) : P.step s = some ⟨s.pc + 1, v :: r, s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_call {P : Prog} {s : St} {n : ℕ} (h : P.code s.pc = .call n) (f : ℕ) (r : List ℕ)
    (hs : s.stk = f :: r) :
    P.step s = some ⟨P.ft f, r, (s.pc + 1, r.length - n) :: s.ret, s.heap⟩ := by
  simp [Prog.step, h, hs]

theorem step_ret {P : Prog} {s : St} (h : P.code s.pc = .ret) (w : ℕ) (r : List ℕ) (pc' hh : ℕ)
    (rs : List (ℕ × ℕ)) (hs : s.stk = w :: r) (hr : s.ret = (pc', hh) :: rs) :
    P.step s = some ⟨pc', w :: r.drop (r.length - hh), rs, s.heap⟩ := by
  simp [Prog.step, h, hs, hr]

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMSimCases` -/

section

/-!
# simulation, the cases other than calls
-/

namespace Lax689794Proofs.Fun.VM

variable {P : Prog}

theorem sim_lit {ρ : List Val} {n : ℕ} (hn : n < P.B) : SimEv P ρ (.lit n) (.nat n) 1 := by
  intro dep W s hfit henv hcfg
  have e : (compile dep (.lit n)).length = 1 := by simp [compile]
  have hfit' : FitsAt P s.pc [Instr.lit n] := by simpa [compile] using hfit
  have hlen : s.pc + 1 ≤ P.len := by simpa using hfit'.1
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hL := hcfg.len
  rw [e]
  refine ⟨1, by omega, n, s.heap, StepsB.one hcfg.bd (step_lit hfit'.head) ?_, HExt.refl _, .nat hn,
    by omega⟩
  exact hcfg.bd.cons (by omega) (by omega) (by omega)

theorem sim_var {ρ : List Val} {i : ℕ} {v : Val} (h : ρ[i]? = some v) : SimEv P ρ (.var i) v 1 := by
  intro dep W s hfit henv hcfg
  have e : (compile dep (.var i)).length = 1 := by simp [compile]
  have hfit' : FitsAt P s.pc [Instr.var (dep i)] := by simpa [compile] using hfit
  have hlen : s.pc + 1 ≤ P.len := by simpa using hfit'.1
  have hstk := hcfg.stk
  have hL := hcfg.len
  obtain ⟨w, hw, hr⟩ := henv i v h
  have hwW : w ≤ W := hcfg.bd.stk w (List.mem_of_getElem? hw)
  rw [e]
  refine ⟨1, by omega, w, s.heap, StepsB.one hcfg.bd (step_var hfit'.head hw) ?_, HExt.refl _, hr,
    by omega⟩
  exact hcfg.bd.cons (by omega) hwW (by omega)

theorem bin_sim {ρ : List Val} {a b t : Tm} {ins : Instr} {op : ℕ → ℕ → ℕ} {m n c₁ c₂ : ℕ}
    (hcode : ∀ dep, compile dep t = compile dep a ++ (compile (shiftDep 1 dep) b ++ [ins]))
    (hins : ∀ (s : St) (x y : ℕ) (r : List ℕ), P.code s.pc = ins → s.stk = y :: x :: r →
      P.step s = some ⟨s.pc + 1, op x y :: r, s.ret, s.heap⟩)
    (hres : m < P.B → n < P.B → op m n < P.B)
    (ha : SimEv P ρ a (.nat m) c₁) (hb : SimEv P ρ b (.nat n) c₂) :
    SimEv P ρ t (.nat (op m n)) (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  rw [hcode] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hrest := hfit.append_right
  have hfb : FitsAt P (s.pc + (compile dep a).length) (compile (shiftDep 1 dep) b) := hrest.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length) [ins] :=
    hrest.append_right
  have hlen := hfit.1
  have e : s.pc + (compile dep a ++ (compile (shiftDep 1 dep) b ++ [ins])).length =
      s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length + 1 := by simp; omega
  rw [e]
  simp only [List.length_append, List.length_singleton] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  have hc₂ : Cfg P W ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ c₂ :=
    hcfg.next (c₁ := c₁) (by omega) hs₁.bd_end hh₁ (by simp) (by simp)
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := hb (shiftDep 1 dep) W
    ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ hfb ((henv.mono hx₁).push w₁) hc₂
  dsimp only at hs₂ hh₂ hx₂
  obtain ⟨rfl, hm⟩ := hr₁.nat_inv
  obtain ⟨rfl, hn⟩ := hr₂.nat_inv
  have hstep := hins ⟨s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length,
    w₂ :: w₁ :: s.stk, s.ret, H₂⟩ w₁ w₂ s.stk hfi.head rfl
  have hbd := hs₂.bd_end
  have hres' : op w₁ w₂ ≤ W := by have := hres hm hn; omega
  refine ⟨n₁ + (n₂ + 1), by omega, op w₁ w₂, H₂, hs₁.trans (hs₂.trans (StepsB.one hbd hstep ?_)),
    hx₁.trans hx₂, .nat (hres hm hn), by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hres'
  · exact hbd.stk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

theorem sim_cons {ρ : List Val} {a b : Tm} {u v : Val} {c₁ c₂ : ℕ}
    (ha : SimEv P ρ a u c₁) (hb : SimEv P ρ b v c₂) :
    SimEv P ρ (.cons a b) (.cons u v) (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hrest := hfit.append_right
  have hfb : FitsAt P (s.pc + (compile dep a).length) (compile (shiftDep 1 dep) b) := hrest.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length)
      [Instr.cons] := hrest.append_right
  have hlen := hfit.1
  have e : s.pc + (compile dep a ++ (compile (shiftDep 1 dep) b ++ [Instr.cons])).length =
      s.pc + (compile dep a).length + (compile (shiftDep 1 dep) b).length + 1 := by simp; omega
  rw [e]
  simp only [List.length_append, List.length_singleton] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  have hc₂ : Cfg P W ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ c₂ :=
    hcfg.next (c₁ := c₁) (by omega) hs₁.bd_end hh₁ (by simp) (by simp)
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := hb (shiftDep 1 dep) W
    ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ hfb ((henv.mono hx₁).push w₁) hc₂
  dsimp only at hs₂ hh₂ hx₂
  have hstep := step_cons (P := P) (s := ⟨s.pc + (compile dep a).length +
    (compile (shiftDep 1 dep) b).length, w₂ :: w₁ :: s.stk, s.ret, H₂⟩) hfi.head w₁ w₂ s.stk rfl
  have hbd := hs₂.bd_end
  have hw₁ : w₁ ≤ W := hbd.stk w₁ (by simp)
  have hw₂ : w₂ ≤ W := hbd.stk w₂ (by simp)
  refine ⟨n₁ + (n₂ + 1), by omega, P.B + H₂.length, H₂ ++ [(w₁, w₂)],
    hs₁.trans (hs₂.trans (StepsB.one hbd hstep ?_)), (hx₁.trans hx₂).trans (HExt.snoc _ _),
    .cons (p := H₂.length) (by simp) ((hr₁.mono hx₂).mono (HExt.snoc _ _)) (hr₂.mono (HExt.snoc _ _)),
    by simp; omega⟩
  refine ⟨by dsimp only; omega, by simp; omega, ?_, hbd.retLen, hbd.ret, by simp; omega, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact hbd.stk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hbd.heap p hp
    · simp at hp; subst hp; exact ⟨hw₁, hw₂⟩

theorem sim_fst {ρ : List Val} {a : Tm} {u v : Val} {c : ℕ} (ha : SimEv P ρ a (.cons u v) c) :
    SimEv P ρ (.fst a) u (c + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length) [Instr.fst] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  have hL := hcfg.len
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  obtain ⟨p, a', b', rfl, hp, hra, hrb⟩ := hr₁.cons_inv
  have hbd := hs₁.bd_end
  have hstep := step_fst (P := P) (s := ⟨s.pc + (compile dep a).length, (P.B + p) :: s.stk, s.ret, H₁⟩)
    hfi.head p a' b' s.stk rfl hp
  have ha'W : a' ≤ W := (hbd.heap (a', b') (List.mem_of_getElem? hp)).1
  refine ⟨n₁ + 1, by omega, a', H₁, hs₁.trans (StepsB.one hbd hstep ?_), hx₁, hra, by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha'W
  · exact hbd.stk x (List.mem_cons_of_mem _ hx)

theorem sim_snd {ρ : List Val} {a : Tm} {u v : Val} {c : ℕ} (ha : SimEv P ρ a (.cons u v) c) :
    SimEv P ρ (.snd a) v (c + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length) [Instr.snd] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  have hL := hcfg.len
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  obtain ⟨p, a', b', rfl, hp, hra, hrb⟩ := hr₁.cons_inv
  have hbd := hs₁.bd_end
  have hstep := step_snd (P := P) (s := ⟨s.pc + (compile dep a).length, (P.B + p) :: s.stk, s.ret, H₁⟩)
    hfi.head p a' b' s.stk rfl hp
  have hb'W : b' ≤ W := (hbd.heap (a', b') (List.mem_of_getElem? hp)).2
  refine ⟨n₁ + 1, by omega, b', H₁, hs₁.trans (StepsB.one hbd hstep ?_), hx₁, hrb, by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hb'W
  · exact hbd.stk x (List.mem_cons_of_mem _ hx)

theorem sim_isNatT (hB : 2 ≤ P.B) {ρ : List Val} {a : Tm} {n c : ℕ} (ha : SimEv P ρ a (.nat n) c) :
    SimEv P ρ (.isNat a) (.nat 1) (c + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length) [Instr.isNat] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  have hL := hcfg.len
  have hstk := hcfg.stk
  have hHB := hcfg.heap
  obtain ⟨n₁, hn₁, w, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  obtain ⟨rfl, hn⟩ := hr₁.nat_inv
  have hbd := hs₁.bd_end
  have hstep := step_isNat (P := P) (s := ⟨s.pc + (compile dep a).length, w :: s.stk, s.ret, H₁⟩)
    hfi.head w s.stk rfl
  simp only [if_pos hn] at hstep
  refine ⟨n₁ + 1, by omega, 1, H₁, hs₁.trans (StepsB.one hbd hstep ?_), hx₁, .nat (by omega), by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · exact hbd.stk x (List.mem_cons_of_mem _ hx)

theorem sim_isNatF (hB : 2 ≤ P.B) {ρ : List Val} {a : Tm} {u v : Val} {c : ℕ}
    (ha : SimEv P ρ a (.cons u v) c) : SimEv P ρ (.isNat a) (.nat 0) (c + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length) [Instr.isNat] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen ⊢
  have hL := hcfg.len
  have hstk := hcfg.stk
  have hHB := hcfg.heap
  obtain ⟨n₁, hn₁, w, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  obtain ⟨p, a', b', rfl, hp, hra, hrb⟩ := hr₁.cons_inv
  have hbd := hs₁.bd_end
  have hstep := step_isNat (P := P) (s := ⟨s.pc + (compile dep a).length, (P.B + p) :: s.stk, s.ret, H₁⟩)
    hfi.head (P.B + p) s.stk rfl
  simp only [if_neg (show ¬ (P.B + p < P.B) by omega)] at hstep
  refine ⟨n₁ + 1, by omega, 0, H₁, hs₁.trans (StepsB.one hbd hstep ?_), hx₁, .nat (by omega), by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · omega
  · exact hbd.stk x (List.mem_cons_of_mem _ hx)

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMSimCall` -/

section

/-!
# simulation of `ite`, `letE`, argument lists, calls; the main theorem `ev_sim`
-/

namespace Lax689794Proofs.Fun.VM

variable {P : Prog}

/-- `P` contains, for every function of the table, its code (followed by `ret`) at the address `ft f`; and
function ids are bounded by the code length (they are pushed as machine words). -/
def Prog.Real (P : Prog) (Δ : ℕ → Option Tm) : Prop :=
  ∀ f body, Δ f = some body → f ≤ P.len ∧ FitsAt P (P.ft f) (compile id body ++ [.ret])

theorem sim_iteT {ρ : List Val} {cnd t e : Tm} {n : ℕ} {v : Val} {c₁ c₂ : ℕ} (hn : n ≠ 0)
    (hc : SimEv P ρ cnd (.nat n) c₁) (ht : SimEv P ρ t v c₂) :
    SimEv P ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfc : FitsAt P s.pc (compile dep cnd) := hfit.append_left
  have hr1 := hfit.append_right
  have hjz := hr1.head
  have hr2 := hr1.tail
  have hft : FitsAt P (s.pc + (compile dep cnd).length + 1) (compile dep t) := hr2.append_left
  have hr3 := hr2.append_right
  have hjmp := hr3.head
  have hlen := hfit.1
  have e : s.pc + (compile dep cnd ++ (Instr.jz ((compile dep t).length + 1) ::
      (compile dep t ++ (Instr.jmp (compile dep e).length :: compile dep e)))).length =
      s.pc + (compile dep cnd).length + 1 + (compile dep t).length + 1 + (compile dep e).length := by
    simp; omega
  rw [e]
  simp only [List.length_append, List.length_cons] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := hc dep W s hfc henv (hcfg.sub (by omega))
  obtain ⟨rfl, hnB⟩ := hr₁.nat_inv
  have hbd := hs₁.bd_end
  have hstep := step_jz (P := P) (s := ⟨s.pc + (compile dep cnd).length, w₁ :: s.stk, s.ret, H₁⟩)
    hjz w₁ s.stk rfl
  simp only [if_neg hn] at hstep
  have hbd₂ : St.Bd W ⟨s.pc + (compile dep cnd).length + 1, s.stk, s.ret, H₁⟩ :=
    hbd.setStk (by omega) (fun x hx => hbd.stk x (List.mem_cons_of_mem _ hx)) (by omega)
  have hc₂ : Cfg P W ⟨s.pc + (compile dep cnd).length + 1, s.stk, s.ret, H₁⟩ c₂ :=
    ⟨hbd₂, hL, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := ht dep W
    ⟨s.pc + (compile dep cnd).length + 1, s.stk, s.ret, H₁⟩ hft (henv.mono hx₁) hc₂
  dsimp only at hs₂ hh₂ hx₂
  have hstep2 := step_jmp (P := P) (s := ⟨s.pc + (compile dep cnd).length + 1 + (compile dep t).length,
    w₂ :: s.stk, s.ret, H₂⟩) hjmp
  have hbd₄ := hs₂.bd_end
  refine ⟨n₁ + (n₂ + 1 + 1), by omega, w₂, H₂,
    hs₁.trans (StepsB.step hbd hstep (hs₂.trans (StepsB.one hbd₄ hstep2 ?_))),
    hx₁.trans hx₂, hr₂, by omega⟩
  exact hbd₄.setPc (by omega)

theorem sim_iteF {ρ : List Val} {cnd t e : Tm} {v : Val} {c₁ c₂ : ℕ}
    (hc : SimEv P ρ cnd (.nat 0) c₁) (he : SimEv P ρ e v c₂) :
    SimEv P ρ (.ite cnd t e) v (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfc : FitsAt P s.pc (compile dep cnd) := hfit.append_left
  have hr1 := hfit.append_right
  have hjz := hr1.head
  have hr2 := hr1.tail
  have hr3 := hr2.append_right
  have hr4 := hr3.tail
  have hfe : FitsAt P (s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1))
      (compile dep e) := by
    have := hr4
    rwa [show s.pc + (compile dep cnd).length + 1 + (compile dep t).length + 1 =
      s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1) by omega] at this
  have hlen := hfit.1
  have e : s.pc + (compile dep cnd ++ (Instr.jz ((compile dep t).length + 1) ::
      (compile dep t ++ (Instr.jmp (compile dep e).length :: compile dep e)))).length =
      s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1) + (compile dep e).length := by
    simp; omega
  rw [e]
  simp only [List.length_append, List.length_cons] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := hc dep W s hfc henv (hcfg.sub (by omega))
  obtain ⟨rfl, hnB⟩ := hr₁.nat_inv
  have hbd := hs₁.bd_end
  have hstep := step_jz (P := P) (s := ⟨s.pc + (compile dep cnd).length, 0 :: s.stk, s.ret, H₁⟩)
    hjz 0 s.stk rfl
  have hbd₂ : St.Bd W ⟨s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1), s.stk, s.ret, H₁⟩ :=
    hbd.setStk (by omega) (fun x hx => hbd.stk x (List.mem_cons_of_mem _ hx)) (by omega)
  have hc₂ : Cfg P W ⟨s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1), s.stk, s.ret, H₁⟩
      c₂ := ⟨hbd₂, hL, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := he dep W
    ⟨s.pc + (compile dep cnd).length + 1 + ((compile dep t).length + 1), s.stk, s.ret, H₁⟩ hfe
    (henv.mono hx₁) hc₂
  dsimp only at hs₂ hh₂ hx₂
  refine ⟨n₁ + (n₂ + 1), by omega, w₂, H₂, hs₁.trans (StepsB.step hbd hstep hs₂), hx₁.trans hx₂, hr₂,
    by omega⟩

theorem sim_let {ρ : List Val} {a b : Tm} {u v : Val} {c₁ c₂ : ℕ} (ha : SimEv P ρ a u c₁)
    (hb : SimEv P (u :: ρ) b v c₂) : SimEv P ρ (.letE a b) v (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compile dep a) := hfit.append_left
  have hrest := hfit.append_right
  have hfb : FitsAt P (s.pc + (compile dep a).length) (compile (letDep dep) b) := hrest.append_left
  have hfi : FitsAt P (s.pc + (compile dep a).length + (compile (letDep dep) b).length) [Instr.slide] :=
    hrest.append_right
  have hlen := hfit.1
  have e : s.pc + (compile dep a ++ (compile (letDep dep) b ++ [Instr.slide])).length =
      s.pc + (compile dep a).length + (compile (letDep dep) b).length + 1 := by simp; omega
  rw [e]
  simp only [List.length_append, List.length_singleton] at hlen
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  obtain ⟨n₁, hn₁, w₁, H₁, hs₁, hx₁, hr₁, hh₁⟩ := ha dep W s hfa henv (hcfg.sub (by omega))
  have hc₂ : Cfg P W ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ c₂ :=
    hcfg.next (c₁ := c₁) (by omega) hs₁.bd_end hh₁ (by simp) (by simp)
  obtain ⟨n₂, hn₂, w₂, H₂, hs₂, hx₂, hr₂, hh₂⟩ := hb (letDep dep) W
    ⟨s.pc + (compile dep a).length, w₁ :: s.stk, s.ret, H₁⟩ hfb (Env.letE hr₁ (henv.mono hx₁)) hc₂
  dsimp only at hs₂ hh₂ hx₂
  have hstep := step_slide (P := P) (s := ⟨s.pc + (compile dep a).length + (compile (letDep dep) b).length,
    w₂ :: w₁ :: s.stk, s.ret, H₂⟩) hfi.head w₂ w₁ s.stk rfl
  have hbd := hs₂.bd_end
  refine ⟨n₁ + (n₂ + 1), by omega, w₂, H₂, hs₁.trans (hs₂.trans (StepsB.one hbd hstep ?_)),
    hx₁.trans hx₂, hr₂, by omega⟩
  refine hbd.setStk (by omega) ?_ (by simp; omega)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hbd.stk x (by simp)
  · exact hbd.stk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

/-! ## argument lists -/

theorem sim_evl_nil {ρ : List Val} : SimEvL P ρ [] [] 0 := by
  intro dep W s hfit henv hcfg
  refine ⟨0, by omega, [], s.heap, ?_, HExt.refl _, .nil, by omega, rfl⟩
  simpa [compileArgs] using StepsB.refl hcfg.bd

theorem sim_evl_cons {ρ : List Val} {t : Tm} {ts : List Tm} {v : Val} {vs : List Val} {c₁ c₂ : ℕ}
    (hlen : ts.length ≤ c₂) (ht : SimEv P ρ t v c₁) (hts : SimEvL P ρ ts vs c₂) :
    SimEvL P ρ (t :: ts) (v :: vs) (c₁ + c₂) := by
  intro dep W s hfit henv hcfg
  simp only [compileArgs] at hfit ⊢
  have hfa : FitsAt P s.pc (compileArgs dep ts) := hfit.append_left
  have hfb : FitsAt P (s.pc + (compileArgs dep ts).length) (compile (shiftDep ts.length dep) t) :=
    hfit.append_right
  have hlen' := hfit.1
  have e : s.pc + (compileArgs dep ts ++ compile (shiftDep ts.length dep) t).length =
      s.pc + (compileArgs dep ts).length + (compile (shiftDep ts.length dep) t).length := by
    simp; omega
  rw [e]
  simp only [List.length_append] at hlen'
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  obtain ⟨n₁, hn₁, ws, H₁, hs₁, hx₁, hr₁, hh₁, hwl⟩ := hts dep W s hfa henv (hcfg.sub (by omega))
  have hbd := hs₁.bd_end
  have hc₂ : Cfg P W ⟨s.pc + (compileArgs dep ts).length, ws ++ s.stk, s.ret, H₁⟩ c₁ :=
    ⟨hbd, hL, by dsimp only; omega, by simp; omega, by dsimp only; omega⟩
  have henv' : Env P.B H₁ (shiftDep ts.length dep) ρ (ws ++ s.stk) := by
    have := (henv.mono hx₁).shift ws
    rwa [hwl] at this
  obtain ⟨n₂, hn₂, w, H₂, hs₂, hx₂, hr₂, hh₂⟩ := ht (shiftDep ts.length dep) W
    ⟨s.pc + (compileArgs dep ts).length, ws ++ s.stk, s.ret, H₁⟩ hfb henv' hc₂
  dsimp only at hs₂ hh₂ hx₂
  refine ⟨n₁ + n₂, by omega, w :: ws, H₂, hs₁.trans hs₂, hx₁.trans hx₂,
    .cons hr₂ (hr₁.mono hx₂), by omega, by simp [hwl]⟩

/-! ## calls -/

/-- From the state right after the argument words and the function id were pushed, up to the return. -/
theorem callee_run {Δ : ℕ → Option Tm} (hreal : P.Real Δ) {f : ℕ} {body : Tm} {vs : List Val} {v : Val}
    {c₂ W : ℕ} (hΔ : Δ f = some body) (hbody : SimEv P vs body v c₂) {ws stk₀ : List ℕ}
    {ret₀ : List (ℕ × ℕ)} {H : List (ℕ × ℕ)} {pcc : ℕ}
    (hcode : P.code pcc = .call ws.length) (hrep : RepL P.B H ws vs)
    (hbd : St.Bd W ⟨pcc, f :: (ws ++ stk₀), ret₀, H⟩)
    (hL : P.len ≤ W) (hpc : pcc + 1 ≤ P.len) (hheap : P.B + H.length + c₂ ≤ W)
    (hstk : (ws ++ stk₀).length + 3 * c₂ ≤ W) (hret : ret₀.length + 1 + 3 * c₂ ≤ W) :
    ∃ n ≤ 3 * c₂ + 2, ∃ (w : ℕ) (H' : List (ℕ × ℕ)),
      StepsB P W n ⟨pcc, f :: (ws ++ stk₀), ret₀, H⟩ ⟨pcc + 1, w :: stk₀, ret₀, H'⟩ ∧ HExt H H' ∧
        Rep P.B H' w v ∧ H'.length ≤ H.length + c₂ := by
  obtain ⟨hfl, hfit⟩ := hreal f body hΔ
  have hfit' : FitsAt P (P.ft f) (compile id body) := hfit.append_left
  have hfret : FitsAt P (P.ft f + (compile id body).length) [Instr.ret] := hfit.append_right
  have hlen := hfit.1
  simp only [List.length_append, List.length_singleton] at hlen
  have hstep := step_call (P := P) (s := ⟨pcc, f :: (ws ++ stk₀), ret₀, H⟩) hcode f (ws ++ stk₀) rfl
  have hsub : (ws ++ stk₀).length - ws.length = stk₀.length := by simp
  simp only [hsub] at hstep
  have hws : ∀ x ∈ ws ++ stk₀, x ≤ W := fun x hx => hbd.stk x (List.mem_cons_of_mem _ hx)
  have hbd₃ : St.Bd W ⟨P.ft f, ws ++ stk₀, (pcc + 1, stk₀.length) :: ret₀, H⟩ := by
    refine ⟨by show P.ft f ≤ W; omega, by show (ws ++ stk₀).length ≤ W; omega, hws, by simp; omega, ?_, hbd.heapLen, hbd.heap⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by omega, by simp at hstk; omega⟩
    · exact hbd.ret p hp
  have hc₃ : Cfg P W ⟨P.ft f, ws ++ stk₀, (pcc + 1, stk₀.length) :: ret₀, H⟩ c₂ :=
    ⟨hbd₃, hL, by dsimp only; omega, by dsimp only; omega, by simp; omega⟩
  obtain ⟨n₂, hn₂, w, H₂, hs₂, hx₂, hr₂, hh₂⟩ := hbody id W
    ⟨P.ft f, ws ++ stk₀, (pcc + 1, stk₀.length) :: ret₀, H⟩ hfit' (Env.of_repl hrep stk₀) hc₃
  dsimp only at hs₂ hh₂ hx₂
  have hbd₄ := hs₂.bd_end
  have hstep2 := step_ret (P := P) (s := ⟨P.ft f + (compile id body).length, w :: (ws ++ stk₀),
    (pcc + 1, stk₀.length) :: ret₀, H₂⟩) hfret.head w (ws ++ stk₀) (pcc + 1) stk₀.length ret₀ rfl rfl
  have hdrop : (ws ++ stk₀).drop ((ws ++ stk₀).length - stk₀.length) = stk₀ := by
    rw [List.length_append, Nat.add_sub_cancel]; exact List.drop_left ..
  simp only [hdrop] at hstep2
  refine ⟨(n₂ + 1) + 1, by omega, w, H₂, StepsB.step hbd hstep (hs₂.trans (StepsB.one hbd₄ hstep2 ?_)),
    hx₂, hr₂, by omega⟩
  refine ⟨by show pcc + 1 ≤ W; omega, ?_, ?_, ?_, ?_, hbd₄.heapLen, hbd₄.heap⟩
  · have := hbd₄.stkLen; simp at this ⊢; omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hbd₄.stk x (by simp)
    · exact hbd₄.stk x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  · have := hbd₄.retLen; simp at this ⊢; omega
  · intro p hp
    exact hbd₄.ret p (List.mem_cons_of_mem _ hp)

theorem sim_call {Δ : ℕ → Option Tm} (hreal : P.Real Δ) {ρ : List Val} {f : ℕ} {args : List Tm}
    {body : Tm} {vs : List Val} {v : Val} {c₁ c₂ : ℕ} (hlen : args.length ≤ c₁)
    (hargs : SimEvL P ρ args vs c₁) (hΔ : Δ f = some body) (hbody : SimEv P vs body v c₂) :
    SimEv P ρ (.call f args) v (c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compileArgs dep args) := hfit.append_left
  have hr := hfit.append_right
  have hlit : P.code (s.pc + (compileArgs dep args).length) = .lit f := hr.head
  have hcall : P.code (s.pc + (compileArgs dep args).length + 1) = .call args.length := hr.tail.head
  have hlen' := hfit.1
  have e : s.pc + (compileArgs dep args ++ [Instr.lit f, Instr.call args.length]).length =
      s.pc + (compileArgs dep args).length + 1 + 1 := by simp; omega
  rw [e]
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen'
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  have hfW : f ≤ W := Nat.le_trans (hreal f body hΔ).1 hL
  obtain ⟨n₁, hn₁, ws, H₁, hs₁, hx₁, hr₁, hh₁, hwl⟩ := hargs dep W s hfa henv (hcfg.sub (by omega))
  have hbd := hs₁.bd_end
  have hstep := step_lit (P := P) (s := ⟨s.pc + (compileArgs dep args).length, ws ++ s.stk, s.ret, H₁⟩) hlit
  have hbd₂ : St.Bd W ⟨s.pc + (compileArgs dep args).length + 1, f :: (ws ++ s.stk), s.ret, H₁⟩ :=
    hbd.setStk (by omega) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hfW
      · exact hbd.stk x hx) (by simp; omega)
  obtain ⟨n₂, hn₂, w, H₂, hs₂, hx₂, hr₂, hh₂⟩ := callee_run hreal hΔ hbody
    (ws := ws) (stk₀ := s.stk) (ret₀ := s.ret) (H := H₁) (pcc := s.pc + (compileArgs dep args).length + 1)
    (by rw [hwl]; exact hcall) hr₁ hbd₂ hL (by omega) (by omega) (by simp; omega) (by omega)
  refine ⟨n₁ + (n₂ + 1), by omega, w, H₂, hs₁.trans (StepsB.step hbd hstep hs₂), hx₁.trans hx₂, hr₂,
    by omega⟩

theorem sim_callv {Δ : ℕ → Option Tm} (hreal : P.Real Δ) {ρ : List Val} {ft : Tm} {f : ℕ}
    {args : List Tm} {body : Tm} {vs : List Val} {v : Val} {c₀ c₁ c₂ : ℕ} (hlen : args.length ≤ c₁)
    (hf : SimEv P ρ ft (.nat f) c₀) (hargs : SimEvL P ρ args vs c₁) (hΔ : Δ f = some body)
    (hbody : SimEv P vs body v c₂) : SimEv P ρ (.callv ft args) v (c₀ + c₁ + c₂ + 1) := by
  intro dep W s hfit henv hcfg
  simp only [compile] at hfit ⊢
  have hfa : FitsAt P s.pc (compileArgs dep args) := hfit.append_left
  have hrest := hfit.append_right
  have hff : FitsAt P (s.pc + (compileArgs dep args).length) (compile (shiftDep args.length dep) ft) :=
    hrest.append_left
  have hcall : P.code (s.pc + (compileArgs dep args).length + (compile (shiftDep args.length dep) ft).length)
      = .call args.length := hrest.append_right.head
  have hlen' := hfit.1
  have e : s.pc + (compileArgs dep args ++ (compile (shiftDep args.length dep) ft ++
      [Instr.call args.length])).length =
      s.pc + (compileArgs dep args).length + (compile (shiftDep args.length dep) ft).length + 1 := by
    simp; omega
  rw [e]
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen'
  have hL := hcfg.len
  have hB := hcfg.heap
  have hstk := hcfg.stk
  have hret := hcfg.ret
  obtain ⟨n₁, hn₁, ws, H₁, hs₁, hx₁, hr₁, hh₁, hwl⟩ := hargs dep W s hfa henv (hcfg.sub (by omega))
  have hbd := hs₁.bd_end
  have hc₂ : Cfg P W ⟨s.pc + (compileArgs dep args).length, ws ++ s.stk, s.ret, H₁⟩ c₀ :=
    ⟨hbd, hL, by dsimp only; omega, by simp; omega, by dsimp only; omega⟩
  have henv' : Env P.B H₁ (shiftDep args.length dep) ρ (ws ++ s.stk) := by
    have := (henv.mono hx₁).shift ws
    rwa [hwl] at this
  obtain ⟨n₃, hn₃, wf, H₃, hs₃, hx₃, hr₃, hh₃⟩ := hf (shiftDep args.length dep) W
    ⟨s.pc + (compileArgs dep args).length, ws ++ s.stk, s.ret, H₁⟩ hff henv' hc₂
  dsimp only at hs₃ hh₃ hx₃
  obtain ⟨rfl, hfB⟩ := hr₃.nat_inv
  have hbd₃ := hs₃.bd_end
  obtain ⟨n₂, hn₂, w, H₂, hs₂, hx₂, hr₂, hh₂⟩ := callee_run hreal hΔ hbody
    (ws := ws) (stk₀ := s.stk) (ret₀ := s.ret) (H := H₃)
    (pcc := s.pc + (compileArgs dep args).length + (compile (shiftDep args.length dep) ft).length)
    (by rw [hwl]; exact hcall) (hr₁.mono hx₃) hbd₃ hL (by omega) (by omega) (by simp; omega)
    (by omega)
  refine ⟨n₁ + (n₃ + n₂), by omega, w, H₂, hs₁.trans (hs₃.trans hs₂), (hx₁.trans hx₃).trans hx₂, hr₂,
    by omega⟩

/-! ## the main theorem -/

theorem _root_.Lax689794Proofs.Fun.Ev.pos {Δ : ℕ → Option Tm} {B : ℕ} {ρ : List Val} {t : Tm} {v : Val} {c : ℕ}
    (h : Ev Δ B ρ t v c) : 1 ≤ c := by
  cases h <;> omega

theorem _root_.Lax689794Proofs.Fun.EvL.len_eq_le {Δ : ℕ → Option Tm} {B : ℕ} :
    ∀ (ts : List Tm) {ρ : List Val} {vs : List Val} {c : ℕ}, EvL Δ B ρ ts vs c →
      vs.length = ts.length ∧ ts.length ≤ c
  | [], _, _, _, h => by cases h; simp
  | t :: ts, _, _, _, h => by
    cases h with
    | cons h₁ h₂ =>
      have := h₁.pos
      have := EvL.len_eq_le ts h₂
      simp; omega

/-- **The simulation theorem**: every big-step derivation of the fragment is simulated by the machine. -/
theorem ev_sim {Δ : ℕ → Option Tm} (hB : 2 ≤ P.B) (hreal : P.Real Δ) {ρ : List Val} {t : Tm} {v : Val}
    {c : ℕ} (h : Ev Δ P.B ρ t v c) : SimEv P ρ t v c :=
  Ev.rec (motive_1 := fun ρ t v c _ => SimEv P ρ t v c)
    (motive_2 := fun ρ ts vs c _ => SimEvL P ρ ts vs c)
    (fun hn => sim_lit hn)
    (fun hi => sim_var hi)
    (fun _ _ hm iha ihb => bin_sim (op := (· + ·)) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_add hc x y r hs) (fun _ _ => hm) iha ihb)
    (fun _ _ iha ihb => bin_sim (op := (· - ·)) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_sub hc x y r hs) (fun h _ => by omega) iha ihb)
    (fun _ _ hm iha ihb => bin_sim (op := (· * ·)) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_mul hc x y r hs) (fun _ _ => hm) iha ihb)
    (fun _ _ iha ihb => bin_sim (op := fun x y => if x < y then 1 else 0) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_lt hc x y r hs) (fun _ _ => by split <;> omega) iha ihb)
    (fun _ _ iha ihb => bin_sim (op := fun x y => if x = y then 1 else 0) (fun dep => by simp [compile])
      (fun s x y r hc hs => step_eq hc x y r hs) (fun _ _ => by split <;> omega) iha ihb)
    (fun _ _ iha ihb => sim_cons iha ihb)
    (fun _ iha => sim_fst iha)
    (fun _ iha => sim_snd iha)
    (fun _ iha => sim_isNatT hB iha)
    (fun _ iha => sim_isNatF hB iha)
    (fun _ hn _ ihc iht => sim_iteT hn ihc iht)
    (fun _ _ ihc ihe => sim_iteF ihc ihe)
    (fun _ _ iha ihb => sim_let iha ihb)
    (fun hargs hΔ _ ihargs ihbody => sim_call hreal (hargs.len_eq_le).2 ihargs hΔ ihbody)
    (fun _ hargs hΔ _ ihf ihargs ihbody => sim_callv hreal (hargs.len_eq_le).2 ihf ihargs hΔ ihbody)
    sim_evl_nil
    (fun _ hts iht ihts => sim_evl_cons (hts.len_eq_le).2 iht ihts)
    h

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMTop` -/

section

/-!
# the top-level theorem — `Runs Δ B f xs y c` ⇒ the machine halts with a representation of `y`

The program `mkProg Δ N main k B` (stub + all functions `< N` of the table) started with `k` argument words on
the stack (representing `xs`, argument 0 on top), stops at pc `2` (the `halt` of the stub) with one word on the
stack representing `y`, after at most `3c + 3` steps; the heap only grew (by at most `c` cells); and all machine
naturals stay `≤ W₀ + len + B + 3c + 3`, where `W₀` bounds the naturals of the initial state.
-/

namespace Lax689794Proofs.Fun.VM

theorem funCode_length_pos (Δ : ℕ → Option Tm) (f : ℕ) : 1 ≤ (funCode Δ f).length := by
  unfold funCode; cases Δ f <;> simp

theorem le_offset (Δ : ℕ → Option Tm) (f : ℕ) : f ≤ offset Δ f := by
  rw [offset_eq]
  induction f with
  | zero => omega
  | succ f ih =>
    rw [List.range_succ, List.flatMap_append]
    have := funCode_length_pos Δ f
    simp only [List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega

/-- Words are bounded by the heap: a representation of a value uses only words `< B + |H|`. -/
theorem Rep.lt {B : ℕ} {H : List (ℕ × ℕ)} {w : ℕ} {v : Val} (h : Rep B H w v) : w < B + H.length := by
  cases h with
  | nat hn => omega
  | cons hp _ _ =>
    have := (List.getElem?_eq_some_iff.mp hp).1
    omega

/-! ## building representations (for the loader of V3) -/

end Lax689794Proofs.Fun.VM

end

/-! ### `Lax689794Proofs.Fun.VMRamTop` -/

section

/-!
# compilability, initial states, and `vm_ram_correct`
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-! ## `Com.Ok` for the layout, block by block -/

theorem ok_bHalt : Com.Ok Lvm bHalt := by unfold bHalt; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bLit : Com.Ok Lvm bLit := by unfold bLit; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bVar : Com.Ok Lvm bVar := by unfold bVar; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bBin (o : Bop) : Com.Ok Lvm (bBin o) := by unfold bBin; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bLt : Com.Ok Lvm bLt := by unfold bLt; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bEq : Com.Ok Lvm bEq := by unfold bEq; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bCons : Com.Ok Lvm bCons := by unfold bCons; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bFst : Com.Ok Lvm bFst := by unfold bFst; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bSnd : Com.Ok Lvm bSnd := by unfold bSnd; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bIsNat : Com.Ok Lvm bIsNat := by unfold bIsNat; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bJz : Com.Ok Lvm bJz := by unfold bJz; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bJmp : Com.Ok Lvm bJmp := by unfold bJmp; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bSlide : Com.Ok Lvm bSlide := by unfold bSlide; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bCall : Com.Ok Lvm bCall := by unfold bCall; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bRet : Com.Ok Lvm bRet := by unfold bRet; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_bFetch : Com.Ok Lvm bFetch := by unfold bFetch; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, Lvm, arrNames, tp, nx, incPc, incSp, decSp])

theorem ok_blkOp (j : ℕ) : Com.Ok Lvm (blkOp j) := by
  unfold blkOp
  split
  all_goals first
    | exact ok_bHalt
    | exact ok_bLit
    | exact ok_bVar
    | exact ok_bBin _
    | exact ok_bLt
    | exact ok_bEq
    | exact ok_bCons
    | exact ok_bFst
    | exact ok_bSnd
    | exact ok_bIsNat
    | exact ok_bJz
    | exact ok_bJmp
    | exact ok_bSlide
    | exact ok_bCall
    | exact ok_bRet

theorem ok_dispatchFrom : ∀ (f k : ℕ), Com.Ok Lvm (dispatchFrom k f) := by
  intro f
  induction f with
  | zero => intro k; simpa [dispatchFrom] using ok_blkOp k
  | succ f ih =>
    intro k
    simp only [dispatchFrom, Com.Ok]
    refine ⟨?_, ok_blkOp k, ih (k + 1)⟩
    simp [Cond.Ok, Expr.Ok, condExpr, Lvm]

/-- **The interpreter compiles under the layout `Lvm`.** -/
theorem ok_vmLoop : Com.Ok Lvm vmLoop := by
  unfold vmLoop
  simp only [Com.Ok]
  refine ⟨by simp [Cond.Ok, Expr.Ok, condExpr, Lvm], ?_⟩
  unfold bBody
  exact ⟨ok_bFetch, ok_dispatchFrom 16 0⟩

/-! ## Compilability is monotone in the layout (V3 extends `Lvm` by its reader/writer names) -/

theorem expr_ok_mono {L L' : Layout} (hs : ∀ x ∈ L.scalars, x ∈ L'.scalars)
    (ha : ∀ a ∈ L.arrays, a ∈ L'.arrays) (ht : L.temps ≤ L'.temps) :
    ∀ (e : Expr) (d : ℕ), Expr.Ok L e d → Expr.Ok L' e d := by
  intro e
  induction e with
  | lit n => intro d _; exact Expr.ok_lit _ _ _
  | var x => intro d h; exact hs x h
  | get a i ih => intro d h; exact ⟨ha a h.1, ih d h.2.1, by have := h.2.2; omega⟩
  | bin o e f ihe ihf => intro d h; exact ⟨ihf d h.1, ihe (d + 1) h.2.1, by have := h.2.2; omega⟩

theorem com_ok_mono {L L' : Layout} (hs : ∀ x ∈ L.scalars, x ∈ L'.scalars)
    (ha : ∀ a ∈ L.arrays, a ∈ L'.arrays) (ht : L.temps ≤ L'.temps) :
    ∀ c : Com, Com.Ok L c → Com.Ok L' c := by
  have hE := expr_ok_mono hs ha ht
  have hC : ∀ (b : Cond) (d : ℕ), Cond.Ok L b d → Cond.Ok L' b d := by
    intro b d h; exact hE _ _ h
  intro c
  induction c with
  | skip => intro _; exact Com.ok_skip _
  | assign x e => intro h; exact ⟨hs x h.1, hE _ _ h.2⟩
  | store a i e => intro h; exact ⟨ha a h.1, hE _ _ h.2.1, hE _ _ h.2.2.1, by have := h.2.2.2; omega⟩
  | seq c d ihc ihd => intro h; exact ⟨ihc h.1, ihd h.2⟩
  | ite b c d ihc ihd => intro h; exact ⟨hC b 0 h.1, ihc h.2.1, ihd h.2.2⟩
  | «while» b c ih => intro h; exact ⟨hC b 0 h.1, ih h.2⟩
  | read x => intro h; exact hs x h
  | write e => intro h; exact ⟨hE _ _ h.1, by have := h.2; omega⟩

/-! ## Initial and final states -/

/-- **What the loader (V3) must establish, part 1.**  An initial configuration `⟨0, stk, [], H⟩` is represented as
soon as the scalars are right and the stack and the heap sit in their arrays. -/
theorem Abs.init {σ : Lax808846Proofs.Imp.Env} {stk : List ℕ} {H : List (ℕ × ℕ)} (hpc : σ.vars "pc" = 0)
    (hsp : σ.vars "sp" = stk.length) (hrp : σ.vars "rp" = 0) (hhp : σ.vars "hp" = H.length)
    (hstk : Pfx stk.reverse (σ.arrs "STK")) (hha : Pfx (H.map Prod.fst) (σ.arrs "HA"))
    (hhb : Pfx (H.map Prod.snd) (σ.arrs "HB")) : Abs ⟨0, stk, [], H⟩ σ :=
  ⟨hpc, hsp, by simpa using hrp, hhp, hstk, Pfx.nil _, Pfx.nil _, hha, hhb⟩

/-- **What the loader (V3) must establish, part 2.**  The constants: the code, operand and function-table
arrays are the `W + 1` first cells of the program; the other five arrays have length `W + 1`; `B` holds `P.B`;
every operand of the program is `< Bi`. -/
theorem Cst.of_arrays {P : Prog} {W Bi : ℕ} {σ : Lax808846Proofs.Imp.Env} (htb : σ.vars "B" = P.B)
    (hOP : σ.arrs "OP" = arrOf (W + 1) (fun i => opc (P.code i)))
    (hOA : σ.arrs "OA" = arrOf (W + 1) (fun i => opa (P.code i)))
    (hFT : σ.arrs "FT" = arrOf (W + 1) P.ft)
    (hlen : ∀ a ∈ ["STK", "RETPC", "RETH", "HA", "HB"], (σ.arrs a).length = W + 1)
    (hopa : ∀ i, i ≤ W → opa (P.code i) < Bi) (hbW : P.B ≤ W) (hbi : W + 18 ≤ Bi) : Cst P W Bi σ where
  tb := htb
  op := fun i hi => by rw [hOP, getElem?_arrOf _ (by omega)]
  oa := fun i hi => by rw [hOA, getElem?_arrOf _ (by omega)]
  ft := fun i hi => by rw [hFT, getElem?_arrOf _ (by omega)]
  opa_lt := hopa
  len := fun a ha => by
    simp only [arrNames, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hOP]; simp
    · rw [hOA]; simp
    · rw [hFT]; simp
    all_goals exact hlen _ (by simp)
  bW := hbW
  bi := hbi

/-- The result of a finished run: the stack has the result on top, above the untouched `stk₀`. -/
theorem Abs.result {σ : Lax808846Proofs.Imp.Env} {w : ℕ} {stk₀ : List ℕ} {H' : List (ℕ × ℕ)}
    (hA : Abs ⟨2, w :: stk₀, [], H'⟩ σ) :
    σ.vars "sp" = stk₀.length + 1 ∧ (σ.arrs "STK")[stk₀.length]? = some w := by
  refine ⟨by simpa using hA.sp, ?_⟩
  have := hA.stk (stk₀.length) (by simp)
  simpa using this

/-! ## The combined theorem -/

end Lax689794Proofs.Fun.VM.Ram

end

end SourceModule86

-- Lax689794Proofs.Fun.VMSolveGuard
section SourceModule87

/-! ### `Lax689794Proofs.Fun.VMLoadCode` -/

section

/-!
# the loaded program — a function-entry table cut off at `N`, and `vm_ram_correct` for it

`vm_ram_correct` (V2) is stated for `mkProg Δ N main k B`, whose entry table `ft f = offset Δ f` is defined for *all*
`f`.  Its `Cst` therefore asks the array `FT` to be correct on the whole range `0 … W`, and `W` is (a multiple of) the
run-time word bound, which is *not* affordable to fill.  The function ids that a run ever calls are all `< N`
(`Δ f = some _`), so nothing is lost by cutting the table: `mkProgF` is `mkProg` with `ft f = 0` for `f ≥ N`, and the
V1/V2 proofs go through verbatim (they only use `Prog.Real` and the stub).  Here the two theorems are re-stated for it.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- The IMP+ environment (`Env` alone means the VM's `Env`, in this namespace). -/
abbrev IEnv : Type := Lax808846Proofs.Imp.Env

/-- `mkProg` with the entry table cut off at `N` (`ft f = 0` for `f ≥ N`, where `Δ f = none`). -/
def mkProgF (Δ : ℕ → Option Tm) (N main k B : ℕ) : Prog :=
  { mkProg Δ N main k B with ft := fun f => if f < N then offset Δ f else 0 }

theorem mkProgF_ft (Δ : ℕ → Option Tm) (N main k B f : ℕ) :
    (mkProgF Δ N main k B).ft f = if f < N then offset Δ f else 0 := rfl

theorem mkProgF_real (Δ : ℕ → Option Tm) {N : ℕ} (hN : ∀ f, N ≤ f → Δ f = none) (main k B : ℕ) :
    (mkProgF Δ N main k B).Real Δ := by
  intro f body hf
  have hfN : f < N := by
    by_contra h
    have := hN f (by omega); rw [this] at hf; simp at hf
  have hfit := mkProg_fits Δ hfN main k B
  have hcode : funCode Δ f = compile id body ++ [.ret] := by simp [funCode, hf]
  rw [hcode] at hfit
  have hft : (mkProgF Δ N main k B).ft f = offset Δ f := by rw [mkProgF_ft, if_pos hfN]
  have h1 := hfit.1
  have h2 := le_offset Δ f
  have hft' : (mkProg Δ N main k B).ft f = offset Δ f := rfl
  refine ⟨?_, ?_⟩
  · show f ≤ (mkProg Δ N main k B).len
    omega
  · rw [hft]
    rw [hft'] at hfit
    exact hfit

theorem mkProgF_stub (Δ : ℕ → Option Tm) (N main k B : ℕ) :
    FitsAt (mkProgF Δ N main k B) 0 (stub main k) := mkProg_stub Δ N main k B

/-- V1 (`vm_runs`) for any program that realizes the table and starts with the stub. -/
theorem vm_runs_gen {P : Prog} (Δ : ℕ → Option Tm) (hreal : P.Real Δ) {main : ℕ} {xs : List Val}
    (hstub : FitsAt P 0 (stub main xs.length)) (hB : 2 ≤ P.B) {y : Val} {c : ℕ}
    (h : Runs Δ P.B main xs y c) {ws stk₀ : List ℕ}
    {H : List (ℕ × ℕ)} (hrep : RepL P.B H ws xs) {W : ℕ}
    (hbd : St.Bd W ⟨0, ws ++ stk₀, [], H⟩) (hL : P.len ≤ W)
    (hheap : P.B + H.length + c ≤ W) (hstk : (ws ++ stk₀).length + 3 * c ≤ W) (hret : 3 * c + 1 ≤ W) :
    ∃ n ≤ 3 * c + 3, ∃ (w : ℕ) (H' : List (ℕ × ℕ)),
      StepsB P W n ⟨0, ws ++ stk₀, [], H⟩ ⟨2, w :: stk₀, [], H'⟩ ∧
        HExt H H' ∧ Rep P.B H' w y ∧ H'.length ≤ H.length + c := by
  obtain ⟨body, hΔ, c', hc', hev⟩ := h
  have hsim := ev_sim hB hreal hev
  have hpos := hev.pos
  have hlen3 : 3 ≤ P.len := by simpa [stub] using hstub.1
  have hcode0 : P.code 0 = .lit main := by simpa [stub] using hstub.head
  have hcode1 : P.code 1 = .call ws.length := by
    have := (hstub.tail).head
    simpa [stub, hrep.length_eq] using this
  have hmain : main ≤ W := Nat.le_trans (hreal main body hΔ).1 hL
  have hstep := step_lit (P := P) (s := ⟨0, ws ++ stk₀, [], H⟩) hcode0
  have hbd₁ : St.Bd W ⟨0 + 1, main :: (ws ++ stk₀), [], H⟩ :=
    hbd.setStk (by omega) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hmain
      · exact hbd.stk x hx) (by simp only [List.length_cons]; omega)
  obtain ⟨n, hn, w, H', hs, hx, hr, hh⟩ := callee_run hreal hΔ hsim (ws := ws) (stk₀ := stk₀) (ret₀ := [])
    (H := H) (pcc := 1) hcode1 hrep hbd₁ hL (by omega) (by omega) (by omega) (by show 0 + 1 + 3 * c' ≤ W; omega)
  exact ⟨n + 1, by omega, w, H', StepsB.step hbd hstep hs, hx, hr, by omega⟩

/-- **`vm_ram_correct` for the cut table** (statement of V2 with `mkProgF`). -/
theorem vm_ram_correctF (Δ : ℕ → Option Tm) {N : ℕ} (hN : ∀ f, N ≤ f → Δ f = none) {B : ℕ} (hB : 2 ≤ B)
    {main : ℕ} {xs : List Val} {y : Val} {c : ℕ} (h : Runs Δ B main xs y c) {ws stk₀ : List ℕ}
    {H : List (ℕ × ℕ)} (hrep : RepL B H ws xs) {W₀ : ℕ} (hbd : St.Bd W₀ ⟨0, ws ++ stk₀, [], H⟩)
    {Bi : ℕ} {σ : Lax808846Proofs.Imp.Env}
    (hA : Abs ⟨0, ws ++ stk₀, [], H⟩ σ)
    (hC : Cst (mkProgF Δ N main xs.length B)
      (W₀ + (mkProgF Δ N main xs.length B).len + B + 3 * c + 3) Bi σ)
    (hrun : σ.vars "run" = 1) :
    ∃ (w : ℕ) (H' : List (ℕ × ℕ)) (σ' : Lax808846Proofs.Imp.Env),
      Run Bi vmLoop σ σ' (124 * (3 * c + 4)) ∧ Abs ⟨2, w :: stk₀, [], H'⟩ σ' ∧
      Cst (mkProgF Δ N main xs.length B) (W₀ + (mkProgF Δ N main xs.length B).len + B + 3 * c + 3) Bi σ' ∧
      σ'.vars "run" = 0 ∧ HExt H H' ∧ Rep B H' w y ∧ H'.length ≤ H.length + c := by
  have hreal := mkProgF_real Δ hN main xs.length B
  have hstub := mkProgF_stub Δ N main xs.length B
  have hPB : (mkProgF Δ N main xs.length B).B = B := rfl
  generalize mkProgF Δ N main xs.length B = P at hreal hstub hPB hC ⊢
  subst hPB
  have h1 : H.length ≤ W₀ := hbd.heapLen
  have h2 : (ws ++ stk₀).length ≤ W₀ := hbd.stkLen
  obtain ⟨n, hn, w, H', hs, hx, hr, hh⟩ := vm_runs_gen Δ hreal hstub hB h hrep
    (W := W₀ + P.len + P.B + 3 * c + 3) (hbd.mono (by omega)) (by omega)
    (by omega) (by omega) (by omega)
  have hhalt : P.code 2 = .halt := by
    have := hstub.2 2 (by simp [stub])
    simpa [stub] using this
  obtain ⟨σ', hrunσ, hA', hC', hrun'⟩ := loop_run hs (by simpa using hhalt) σ hA hC hrun
  exact ⟨w, H', σ', hrunσ.mono (by omega), hA', hC', hrun', hx, hr, hh⟩

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadStore` -/

section

/-!
# straight-line stores — the loader of a *fixed* list of constants

`storeSeq a i l` is the command `a[i] := l₀; a[i+1] := l₁; …` (one `store` of two literals per element, a
right-nested `seq`; **never** simplified as a whole: every statement below is proved by induction on the list).
It loads the code arrays `OP`, `OA` and the function table `FT`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- `a[i] := l₀; a[i+1] := l₁; …`. -/
def storeSeq (a : String) : ℕ → List ℕ → Com
  | _, [] => .skip
  | i, v :: vs => .seq (.store a (.lit i) (.lit v)) (storeSeq a (i + 1) vs)

theorem storeSeq_ok {L : Layout} {a : String} (ha : a ∈ L.arrays) (h0 : 0 < L.temps) :
    ∀ (l : List ℕ) (i : ℕ), Com.Ok L (storeSeq a i l) := by
  intro l
  induction l with
  | nil => intro i; exact Com.ok_skip _
  | cons v vs ih =>
    intro i
    exact ⟨⟨ha, trivial, trivial, h0⟩, ih (i + 1)⟩

/-- The function an array becomes after `storeSeq`. -/
def stored (i : ℕ) (l : List ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun k => if i ≤ k ∧ k < i + l.length then l.getD (k - i) 0 else f k

theorem stored_cons (i v : ℕ) (vs : List ℕ) (f : ℕ → ℕ) :
    stored (i + 1) vs (fun k => if k = i then v else f k) = stored i (v :: vs) f := by
  funext k
  unfold stored
  beta_reduce
  by_cases hk : k = i
  · subst hk
    rw [if_neg (by omega), if_pos rfl, if_pos (by simp)]
    simp
  · by_cases h1 : i + 1 ≤ k
    · by_cases h2 : k < i + 1 + vs.length
      · rw [if_pos ⟨h1, h2⟩, if_pos ⟨by omega, by simp; omega⟩]
        have e : k - i = (k - (i + 1)) + 1 := by omega
        rw [e, List.getD_cons_succ]
      · rw [if_neg (by omega), if_neg hk, if_neg (by simp; omega)]
    · have : k < i := by omega
      rw [if_neg (by omega), if_neg hk, if_neg (by omega)]

/-- **Running `storeSeq`.**  From an array `arrOf n f`, `l.length` cells (from `i`) are overwritten. -/
theorem storeSeq_run {Bi : ℕ} (a : String) :
    ∀ (l : List ℕ) (i : ℕ) (σ : IEnv) (n : ℕ) (f : ℕ → ℕ), σ.arrs a = arrOf n f → i + l.length ≤ n →
      (∀ v ∈ l, v < Bi) → i + l.length < Bi →
      ∃ σ', Run Bi (storeSeq a i l) σ σ' (3 * l.length + 1) ∧ σ'.arrs a = arrOf n (stored i l f) ∧
        σ'.vars = σ.vars ∧ σ'.inp = σ.inp ∧ σ'.out = σ.out ∧ ∀ b, b ≠ a → σ'.arrs b = σ.arrs b := by
  intro l
  induction l with
  | nil =>
    intro i σ n f h _ _ _
    refine ⟨σ, Run.skip.mono (by simp), ?_, rfl, rfl, rfl, fun _ _ => rfl⟩
    rw [h]; congr 1
    funext k; simp [stored]
  | cons v vs ih =>
    intro i σ n f h hn hv hb
    have hvB : v < Bi := hv v (by simp)
    have hlen : i < (σ.arrs a).length := by rw [h]; simp; simp at hn; omega
    have hr1 : Run Bi (.store a (.lit i) (.lit v)) σ (σ.setArr a i v) 3 :=
      (Run.store (i := .lit i) (e := .lit v) (idx := i) (v := v) (evalB_lit (by simp at hb; omega))
        (evalB_lit hvB) hlen).mono (by simp)
    have h1 : (σ.setArr a i v).arrs a = arrOf n (fun k => if k = i then v else f k) := by
      simp only [arrs_setArr, if_true]; rw [h, set_arrOf]
    obtain ⟨σ', hr, ha', hv', hi', ho', hb'⟩ := ih (i + 1) (σ.setArr a i v) n _ h1
      (by simp at hn; omega) (fun w hw => hv w (List.mem_cons_of_mem _ hw)) (by simp at hb; omega)
    refine ⟨σ', (hr1.seq hr).mono (by simp; omega), ?_, hv', hi', ho', ?_⟩
    · rw [ha', stored_cons]
    · intro b hb2
      rw [hb' b hb2]; simp [arrs_setArr, hb2]

/-- The cells of the array that are loaded read back: if the array was zero, `stored` is the list. -/
theorem storeSeq_run0 {Bi : ℕ} (a : String) (l : List ℕ) (σ : IEnv) (n : ℕ)
    (h : σ.arrs a = List.replicate n 0) (hn : l.length ≤ n) (hv : ∀ v ∈ l, v < Bi) (hb : l.length < Bi) :
    ∃ σ', Run Bi (storeSeq a 0 l) σ σ' (3 * l.length + 1) ∧ σ'.arrs a = arrOf n (fun k => l.getD k 0) ∧
        σ'.vars = σ.vars ∧ σ'.inp = σ.inp ∧ σ'.out = σ.out ∧ ∀ b, b ≠ a → σ'.arrs b = σ.arrs b := by
  obtain ⟨σ', hr, ha, h1, h2, h3, h4⟩ := storeSeq_run (Bi := Bi) a l 0 σ n (fun _ => 0)
    (by rw [h, replicate_eq_arrOf]) (by omega) hv (by omega)
  refine ⟨σ', hr, ?_, h1, h2, h3, h4⟩
  rw [ha]
  congr 1
  funext k
  unfold stored
  by_cases hk : k < l.length
  · simp [hk]
  · have : l.getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    simp [hk, this]

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadRead` -/

section

/-!
# reading the input word into the heap array `HA`

The tape is the raw word `x` (no length prefix; IMP+ has no end-of-input test).  `rdOne` reads one entry `v`, stores it
at `HA[i]`, keeps the running maximum `M`, and bumps `i`; `rdLoop` repeats it while `i < tot`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- The largest entry of a word (`0` for the empty word). -/
def wordMax (l : List ℕ) : ℕ := l.foldr max 0

theorem wordMax_append_single (l : List ℕ) (a : ℕ) : wordMax (l ++ [a]) = max (wordMax l) a := by
  induction l with
  | nil => simp [wordMax]
  | cons b l ih => simp only [List.cons_append, wordMax, List.foldr_cons] at ih ⊢; rw [ih]; omega

theorem wordMax_take_succ (x : List ℕ) (i : ℕ) (h : i < x.length) :
    wordMax (x.take (i + 1)) = max (wordMax (x.take i)) (x.getD i 0) := by
  have : x.take (i + 1) = x.take i ++ [x[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl
  rw [this, wordMax_append_single]
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem wordMax_lt {l : List ℕ} {B : ℕ} (hB : 0 < B) (h : ∀ v ∈ l, v < B) : wordMax l < B := by
  induction l with
  | nil => simpa [wordMax] using hB
  | cons a l ih =>
    have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have := h a (by simp)
    simp only [wordMax, List.foldr_cons] at *
    omega

theorem wordMax_getD_le (x : List ℕ) (j : ℕ) : x.getD j 0 ≤ wordMax x := by
  induction x generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp [wordMax]
    | succ j =>
      have := ih j
      simp only [wordMax, List.foldr_cons, List.getD_cons_succ] at *
      omega

theorem getD_lt {x : List ℕ} {B : ℕ} (hB : 0 < B) (hxB : ∀ v ∈ x, v < B) (j : ℕ) : x.getD j 0 < B :=
  lt_of_le_of_lt (wordMax_getD_le x j) (wordMax_lt hB hxB)

abbrev bump (s : String) : Com := .assign s (pl (V s) (L 1))

/-- read one entry, store it at `HA[i]`, update the maximum, bump `i` -/
def rdOne : Com :=
  .seq (.read "v") (.seq (.store "HA" (V "i") (V "v"))
    (.seq (.ite (.lt (V "M") (V "v")) (.assign "M" (V "v")) .skip) (bump "i")))

def rdLoop : Com := .while (.lt (V "i") (V "tot")) rdOne

/-- The reader's invariant: the first `i` entries of the word have been read into `HA`. -/
structure RCore (x : List ℕ) (A : ℕ) (σ : IEnv) : Prop where
  hi : σ.vars "i" ≤ x.length
  inp : σ.inp = x.drop (σ.vars "i")
  ha : σ.arrs "HA" = arrOf A (fun j => if j < σ.vars "i" then x.getD j 0 else 0)
  hM : σ.vars "M" = wordMax (x.take (σ.vars "i"))

theorem headD_drop_eq (x : List ℕ) (i : ℕ) : (x.drop i).headD 0 = x.getD i 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < x.length
  · rw [List.drop_eq_getElem_cons h, List.getElem?_eq_getElem h]; rfl
  · rw [List.drop_of_length_le (by omega), List.getElem?_eq_none (by omega)]; rfl

theorem rdOne_spec {x : List ℕ} {A Bi : ℕ} (hA : x.length ≤ A) (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi) :
    Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" < x.length) rdOne
      (fun σ σ' => RCore x A σ' ∧ σ'.vars "i" = σ.vars "i" + 1 ∧ σ'.vars "tot" = σ.vars "tot" ∧
        σ'.vars "v" = x.getD (σ.vars "i") 0) 22 := by
  refine Spec.pre (P := fun σ => RCore x A σ ∧ σ.vars "i" < x.length ∧ σ.inp ≠ [] ∧ σ.inp.headD 0 < Bi ∧
    σ.vars "i" < (σ.arrs "HA").length ∧ σ.vars "M" < Bi ∧ σ.vars "i" + 1 < Bi) ?_ ?_
  · unfold rdOne bump
    intro σ widthPrecondition
    rcases widthPrecondition with ⟨widthCondition1,⟨widthCondition2,⟨widthCondition3,⟨widthCondition4,⟨widthCondition5,⟨widthCondition6,widthCondition7⟩⟩⟩⟩⟩⟩
    have run1 := (RunStep.read Bi σ ("v") (by first | assumption | omega | (simp <;> omega) | simp_all))
    refine (fun (bound1 : (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v" < Bi) => ?_) ?_
    have run2 := (RunStep.store Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("HA") (V "i") (V "v") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v") (RunStep.eval_var Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("v") bound1) (by first | assumption | omega | (simp <;> omega) | simp_all))
    refine (fun (bound2 : ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v" < Bi) => ?_) ?_
    by_cases branch1 : ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "M" < ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v"
    case' pos =>
      refine (fun (bound3 : ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v" < Bi) => ?_) ?_
      have run3 := (RunStep.assign Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("M") (V "v") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v") (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("v") bound3))
      have run4 := (RunStep.ite_true Bi (Cond.lt (V "M") (V "v")) (Com.assign "M" (V "v")) (Com.skip) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) (1 + (V "v").size) (RunStep.cond_lt_true Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (V "M") (V "v") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "M") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v") (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("M") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("v") bound2) branch1) run3)
      have run5 := (RunStep.assign Bi (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) ("i") (pl (V "i") (L 1)) ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).vars "i" + 1) (RunStep.eval_add Bi (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) (V "i") (L 1) ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).vars "i") (1) (RunStep.eval_var Bi (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
      have run6 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run5)
      have run7 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run6)
      have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run7)
      refine ⟨_, RunStep.mono _ _ _ _ _ _ run8 (by first | (simp <;> omega) | omega), ?_⟩
    case' neg =>
      have run9 := (RunStep.skip Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")))
      have run10 := (RunStep.ite_false Bi (Cond.lt (V "M") (V "v")) (Com.assign "M" (V "v")) (Com.skip) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (1) (RunStep.cond_lt_false Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (V "M") (V "v") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "M") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v") (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("M") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("v") bound2) branch1) run9)
      have run11 := (RunStep.assign Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("i") (pl (V "i") (L 1)) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "i" + 1) (RunStep.eval_add Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (V "i") (L 1) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "i") (1) (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "i") ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
      have run12 := (RunStep.seq _ _ _ _ _ _ _ _ run10 run11)
      have run13 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run12)
      have run14 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run13)
      refine ⟨_, RunStep.mono _ _ _ _ _ _ run14 (by first | (simp <;> omega) | omega), ?_⟩
    all_goals dsimp only at *
    all_goals (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals try assumption
    all_goals have hI : RCore x A σ := ‹_›
    all_goals have hlt : σ.vars "i" < x.length := ‹_›
    all_goals have hhd : σ.inp.headD 0 = x.getD (σ.vars "i") 0 := by rw [hI.inp, headD_drop_eq]
    all_goals have hMt := wordMax_take_succ x (σ.vars "i") hlt
    all_goals refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals try (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals first
      | omega
      | exact hhd
      | trivial
      | rfl
      | (rw [hI.inp, List.tail_drop]; done)
      | (rw [hI.ha, set_arrOf]; congr 1; funext k; simp only [hhd]
         split_ifs with h1 h2 <;>
           first | rfl | (exfalso; omega) | (have : k = σ.vars "i" := by omega
                                             subst this; rfl))
      | (rw [hMt, ← hI.hM]; omega)
  · intro σ ⟨hI, hlt⟩
    have hMB : σ.vars "M" < Bi := by
      rw [hI.hM]; exact wordMax_lt (by omega) (fun v hv => hxB v (List.mem_of_mem_take hv))
    have hxi : x.getD (σ.vars "i") 0 < Bi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hxB _ (List.getElem_mem _)
    have hhd : σ.inp.headD 0 = x.getD (σ.vars "i") 0 := by rw [hI.inp, headD_drop_eq]
    have hne : σ.inp ≠ [] := by
      rw [hI.inp]; intro h
      have := congrArg List.length h
      simp at this; omega
    have hHA : (σ.arrs "HA").length = A := by rw [hI.ha]; simp
    exact ⟨hI, hlt, hne, by rw [hhd]; exact hxi, by omega, hMB, by omega⟩

/-- The counted reading loop's invariant. -/
def RInv (x : List ℕ) (A N : ℕ) (σ : IEnv) : Prop :=
  RCore x A σ ∧ σ.vars "tot" = N ∧ N ≤ x.length ∧ σ.vars "i" ≤ N

theorem rdLoop_spec {x : List ℕ} {A Bi : ℕ} (N : ℕ) (hA : x.length ≤ A) (hxB : ∀ v ∈ x, v < Bi)
    (hL : x.length + 1 < Bi) :
    Spec Bi (fun σ => RInv x A N σ) rdLoop (fun _ σ' => RInv x A N σ' ∧ σ'.vars "i" = N) (26 * N + 4) := by
  refine Spec.forRange "i" "tot" (RInv x A N) N 22 (26 * N + 4) ?_ ?_ ?_ ?_ ?_ (fun _ h => h) ?_
  · intro σ h; have := h.2.2.1; have := h.2.2.2; omega
  · intro σ h; have := h.2.2.1; have := h.2.1; omega
  · intro σ h; exact h.2.1
  · intro σ h; exact h.2.2.2
  · intro σ ⟨h, hlt⟩
    obtain ⟨hc, ht, hN, hi⟩ := h
    obtain ⟨σ', hr, hq⟩ := (rdOne_spec (A := A) hA hxB hL).run (σ := σ) ⟨hc, by omega⟩
    refine ⟨σ', hr, ⟨hq.1, by rw [hq.2.2.1]; exact ht, hN, by rw [hq.2.1]; omega⟩, hq.2.1⟩
  · intro σ h
    have : (22 + 4) * (N - σ.vars "i") ≤ 26 * N := by
      have := Nat.mul_le_mul_left 26 (Nat.sub_le N (σ.vars "i")); omega
    omega

/-! ## The header: `n` is the first entry; the reader then knows how many entries the graph part has -/

/-- Read `n` (entry 0), store it, start the maximum, `i := 1`, `tot := n * n + t0`. -/
def hdrCom (t0 : ℕ) : Com :=
  .seq (.read "v") (.seq (.store "HA" (L 0) (V "v")) (.seq (.assign "M" (V "v"))
    (.seq (.assign "i" (L 1)) (.assign "tot" (pl (ml (V "v") (V "v")) (L t0))))))

theorem hdrCom_spec {x : List ℕ} {A Bi t0 : ℕ} (ht : 1 ≤ t0) (hx : x ≠ []) (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi) (hN : x.getD 0 0 * x.getD 0 0 + t0 ≤ x.length) :
    Spec Bi (fun σ => σ.inp = x ∧ σ.arrs "HA" = arrOf A (fun _ => 0)) (hdrCom t0)
      (fun _ σ' => RInv x A (x.getD 0 0 * x.getD 0 0 + t0) σ' ∧ σ'.vars "i" = 1) 20 := by
  have hpos : 0 < x.length := List.length_pos_iff.mpr hx
  have h0B : x.getD 0 0 < Bi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]; exact hxB _ (List.getElem_mem _)
  have hM1 : wordMax (x.take 1) = x.getD 0 0 := by
    have := wordMax_take_succ x 0 hpos
    simp only [Nat.zero_add, List.take_zero] at this
    rw [this]; simp [wordMax]
  refine Spec.pre (P := fun σ => σ.inp = x ∧ σ.arrs "HA" = arrOf A (fun _ => 0) ∧ σ.inp ≠ [] ∧
    σ.inp.headD 0 < Bi ∧ σ.inp.headD 0 * σ.inp.headD 0 + t0 < Bi ∧ 0 < (σ.arrs "HA").length) ?_ ?_
  · unfold hdrCom
    intro σ widthPrecondition
    rcases widthPrecondition with ⟨widthCondition1,⟨widthCondition2,⟨widthCondition3,⟨widthCondition4,⟨widthCondition5,widthCondition6⟩⟩⟩⟩⟩
    have run1 := (RunStep.read Bi σ ("v") (by first | assumption | omega | (simp <;> omega) | simp_all))
    refine (fun (bound1 : (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v" < Bi) => ?_) ?_
    have run2 := (RunStep.store Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("HA") (L 0) (V "v") (0) ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v") (RunStep.eval_lit Bi (0) (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_var Bi (have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out) ("v") bound1) (by first | assumption | omega | (simp <;> omega) | simp_all))
    refine (fun (bound2 : ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v" < Bi) => ?_) ?_
    have run3 := (RunStep.assign Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("M") (V "v") (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v") (RunStep.eval_var Bi ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")) ("v") bound2))
    have run4 := (RunStep.assign Bi (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) ("i") (L 1) (1) (RunStep.eval_lit Bi (1) (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    refine (fun (bound3 : ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" < Bi) => ?_) ?_
    refine (fun (bound4 : ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" < Bi) => ?_) ?_
    refine (fun (bound5 : ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" * ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" < Bi) => ?_) ?_
    refine (fun (bound6 : ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" * ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" + t0 < Bi) => ?_) ?_
    have run5 := (RunStep.assign Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) ("tot") (pl (ml (V "v") (V "v")) (L t0)) (((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" * ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" + t0) (RunStep.eval_add Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) (ml (V "v") (V "v")) (L t0) (((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v" * ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v") t0 (RunStep.eval_mul Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) (V "v") (V "v") (((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v") (((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1).vars "v") (RunStep.eval_var Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) ("v") bound3) (RunStep.eval_var Bi ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) ("v") bound4) bound5) (RunStep.eval_lit Bi t0 ((((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).setVar "M" (((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).setArr "HA" 0 ((have __src := σ.setVar "v" (σ.inp.headD 0); Env.mk __src.vars __src.arrs σ.inp.tail __src.out).vars "v")).vars "v")).setVar "i" 1) (by first | assumption | omega | (simp <;> omega) | simp_all)) bound6))
    have run6 := (RunStep.seq _ _ _ _ _ _ _ _ run4 run5)
    have run7 := (RunStep.seq _ _ _ _ _ _ _ _ run3 run6)
    have run8 := (RunStep.seq _ _ _ _ _ _ _ _ run2 run7)
    have run9 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run8)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run9 (by first | (simp <;> omega) | omega), ?_⟩
    all_goals dsimp only at *
    all_goals (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals try (first | assumption | omega)
    all_goals have hinp : σ.inp = x := ‹_›
    all_goals have hha : σ.arrs "HA" = arrOf A (fun _ => 0) := ‹_›
    all_goals have hhd : σ.inp.headD 0 = x.getD 0 0 := by rw [hinp]; cases x <;> simp_all
    all_goals refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    all_goals try (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals first
      | omega
      | trivial
      | rfl
      | (rw [hinp]; cases x <;> simp_all; done)
      | (rw [hha, set_arrOf]; congr 1; funext k; simp only [hhd]
         split_ifs with h1 h2 <;>
           first | rfl | (exfalso; omega) | (have : k = 0 := by omega
                                             subst this; rfl))
      | (rw [hM1, hhd])
      | (rw [hhd])
  · intro σ ⟨hinp, hha⟩
    have hhd : σ.inp.headD 0 = x.getD 0 0 := by rw [hinp]; cases x <;> simp_all
    refine ⟨hinp, hha, by rw [hinp]; exact hx, by rw [hhd]; exact h0B, by rw [hhd]; omega, by rw [hha]; simp; omega⟩

/-! ## The two input formats -/

/-- `Fmt.graphK`: `n :: n² entries ++ [k]`, of length `n² + 2`. -/
def loadK : Com := .seq (hdrCom 2) rdLoop

/-- `Fmt.graphKLD`: `n :: n² entries ++ [k, l] ++ D`, `D = d :: 3d entries`, of length `n² + 4 + 3d`. -/
def loadKLD : Com :=
  .seq (hdrCom 3) (.seq rdLoop (.seq rdOne (.seq (.assign "tot" (pl (V "i") (ml (L 3) (V "v")))) rdLoop)))

/-- The whole word has been read. -/
def Read (x : List ℕ) (A : ℕ) (σ : IEnv) : Prop :=
  RInv x A x.length σ ∧ σ.vars "i" = x.length

theorem loadK_spec {x : List ℕ} {A Bi : ℕ} (hx : x ≠ []) (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi) (hlen : x.getD 0 0 * x.getD 0 0 + 2 = x.length) :
    Spec Bi (fun σ => σ.inp = x ∧ σ.arrs "HA" = arrOf A (fun _ => 0)) loadK
      (fun _ σ' => Read x A σ') (26 * x.length + 24) := by
  have h1 := hdrCom_spec (t0 := 2) (by omega) hx hA hxB hL (by omega)
  rw [hlen] at h1
  have h2 := rdLoop_spec (A := A) (Bi := Bi) x.length hA hxB hL
  refine Spec.mono (Spec.seq h1 h2 ?_ ?_) (by omega)
  · intro σ σ' _ hq; exact hq.1
  · intro σ σ' σ'' _ _ hq; exact hq

theorem loadKLD_spec {x : List ℕ} {A Bi : ℕ} (hx : x ≠ []) (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi)
    (hlen : x.getD 0 0 * x.getD 0 0 + 4 + 3 * x.getD (x.getD 0 0 * x.getD 0 0 + 3) 0 = x.length) :
    Spec Bi (fun σ => σ.inp = x ∧ σ.arrs "HA" = arrOf A (fun _ => 0)) loadKLD
      (fun _ σ' => Read x A σ') (52 * x.length + 60) := by
  set n2 := x.getD 0 0 * x.getD 0 0 with hn2
  set d := x.getD (n2 + 3) 0 with hd
  have hlt3 : n2 + 3 < x.length := by omega
  have hdB : d < Bi := getD_lt (by omega) hxB _
  have h1 := hdrCom_spec (t0 := 3) (by omega) hx hA hxB hL (by omega)
  have h2 := rdLoop_spec (A := A) (Bi := Bi) (n2 + 3) hA hxB hL
  have h3 := rdOne_spec (A := A) (Bi := Bi) hA hxB hL
  have h5 := rdLoop_spec (A := A) (Bi := Bi) x.length hA hxB hL
  have h4 : Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" = n2 + 4 ∧ σ.vars "v" = d)
      (.assign "tot" (pl (V "i") (ml (L 3) (V "v"))))
      (fun σ σ' => σ' = σ.setVar "tot" (σ.vars "i" + 3 * σ.vars "v")) 6 := by
    have := Spec.assign (B := Bi) (P := fun σ : IEnv => RCore x A σ ∧ σ.vars "i" = n2 + 4 ∧ σ.vars "v" = d)
      (x := "tot") (e := pl (V "i") (ml (L 3) (V "v"))) (f := fun σ => σ.vars "i" + 3 * σ.vars "v") (by
        intro σ ⟨_, hi, hv⟩
        have e1 : σ.vars "i" + 3 * σ.vars "v" = x.length := by rw [hi, hv]; omega
        exact RunStep.eval_add Bi σ _ _ _ _ (RunStep.eval_var Bi σ "i" (by omega))
          (RunStep.eval_mul Bi σ _ _ 3 (σ.vars "v") (RunStep.eval_lit Bi 3 σ (by omega))
            (RunStep.eval_var Bi σ "v" (by rw [hv]; exact hdB)) (by omega)) (by omega))
    simpa using this
  have h3' : Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" = n2 + 3) rdOne
      (fun σ σ' => RCore x A σ' ∧ σ'.vars "i" = n2 + 4 ∧ σ'.vars "v" = d) 22 :=
    (h3.pre (fun σ h => ⟨h.1, by rw [h.2]; exact hlt3⟩)).post (fun σ σ' h hq => ⟨hq.1, by rw [hq.2.1, h.2], by
      rw [hq.2.2.2, h.2]⟩)
  have h45 : Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" = n2 + 4 ∧ σ.vars "v" = d)
      (.seq (.assign "tot" (pl (V "i") (ml (L 3) (V "v")))) rdLoop) (fun _ σ' => Read x A σ')
      (6 + (26 * x.length + 4)) := by
    refine Spec.seq h4 h5 ?_ (fun _ _ _ _ _ hq => hq)
    intro σ σ' ⟨hc, hi, hv⟩ hq
    subst hq
    have e1 : σ.vars "i" + 3 * σ.vars "v" = x.length := by rw [hi, hv]; omega
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, le_rfl, ?_⟩
    · simpa using hc.hi
    · simpa using hc.inp
    · simpa using hc.ha
    · simpa using hc.hM
    · simpa using e1
    · simpa using hc.hi
  have h345 : Spec Bi (fun σ => RCore x A σ ∧ σ.vars "i" = n2 + 3)
      (.seq rdOne (.seq (.assign "tot" (pl (V "i") (ml (L 3) (V "v")))) rdLoop)) (fun _ σ' => Read x A σ')
      (22 + (6 + (26 * x.length + 4))) :=
    Spec.seq h3' h45 (fun σ σ' _ hq => hq) (fun _ _ _ _ _ hq => hq)
  have h2345 : Spec Bi (fun σ => RInv x A (n2 + 3) σ)
      (.seq rdLoop (.seq rdOne (.seq (.assign "tot" (pl (V "i") (ml (L 3) (V "v")))) rdLoop)))
      (fun _ σ' => Read x A σ') ((26 * (n2 + 3) + 4) + (22 + (6 + (26 * x.length + 4)))) :=
    Spec.seq h2 h345 (fun σ σ' _ hq => ⟨hq.1.1, hq.2⟩) (fun _ _ _ _ _ hq => hq)
  refine Spec.mono (Spec.seq h1 h2345 (fun σ σ' _ hq => hq.1) (fun _ _ _ _ _ hq => hq)) (by omega)

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadK` -/

section

/-!
# the cost bound `K` and the tag bound `B` as IMP+ expressions

The loader cannot receive `Bv` or `K` from outside: the program is fixed before them.  What it *can* do is compute them
from the input, when they are given by a closed formula.  The interface of `compile_solves` therefore fixes

    `K x = c₀ · 2^(c₁ · kw³) · (|x| + c₂)^c₃`     (`KP.k`),     `B x = (maxEntry x + K x + 2)² + 1`     (`bexp`)

with `kw` the parameter entry of the word (`k` or `l`), and the loader evaluates both by a straight-line command:
`kw³` and the exponent by multiplications, `2^e` by one `shiftl`, the power `(|x|+c₂)^c₃` by `c₃` multiplications.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- `e^n` by `n` multiplications. -/
def pwE (e : Expr) : ℕ → Expr
  | 0 => L 1
  | n + 1 => ml e (pwE e n)

/-- The expression of `KP.k`, over the scalars `len` and `kw`. -/
def kE (p : KP) : Expr :=
  ml (ml (L p.c0) (.bin .shiftl (L 1) (ml (L p.c1) (ml (V "kw") (ml (V "kw") (V "kw"))))))
    (pwE (pl (V "len") (L p.c2)) p.c3)

/-- The expression of `bexp`, over the scalars `M` and `K`. -/
def bE : Expr :=
  pl (ml (pl (pl (V "M") (V "K")) (L 2)) (pl (pl (V "M") (V "K")) (L 2))) (L 1)

theorem pwE_eval {Bi : ℕ} {σ : IEnv} {e : Expr} {v : ℕ} (he : e.evalB Bi σ = some v) (hv : 1 ≤ v) (h1 : 1 < Bi) :
    ∀ n : ℕ, v ^ n < Bi → (pwE e n).evalB Bi σ = some (v ^ n) := by
  intro n
  induction n with
  | zero => intro _; simpa [pwE] using RunStep.eval_lit Bi 1 σ h1
  | succ n ih =>
    intro h
    have hle : v ^ n ≤ v ^ (n + 1) := Nat.pow_le_pow_right hv (by omega)
    have := RunStep.eval_mul Bi σ e (pwE e n) v (v ^ n) he (ih (by omega)) (by rw [← pow_succ']; exact h)
    rw [← pow_succ'] at this
    exact this

/-- The evaluation of `kE`: every subterm value stays below `K`. -/
theorem kE_eval {Bi : ℕ} {σ : IEnv} (p : KP) (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2)
    {len kw : ℕ} (hlen : σ.vars "len" = len) (hkw : σ.vars "kw" = kw)
    (hc1 : p.c1 < Bi) (hlB : len + p.c2 < Bi) (hkwB : kw < Bi) (hK : p.k len kw < Bi) :
    (kE p).evalB Bi σ = some (p.k len kw) := by
  have hBi : 1 < Bi := by
    unfold KP.k at hK
    have a1 : 1 ≤ 2 ^ (p.c1 * kw ^ 3) := Nat.one_le_two_pow
    have a2 : 1 ≤ (len + p.c2) ^ p.c3 := Nat.one_le_pow p.c3 (len + p.c2) (by omega)
    have a3 := Nat.mul_le_mul h0 (Nat.mul_le_mul a1 a2)
    have a4 : p.c0 * (2 ^ (p.c1 * kw ^ 3) * (len + p.c2) ^ p.c3) = p.c0 * 2 ^ (p.c1 * kw ^ 3) * (len + p.c2) ^ p.c3 := by ring
    omega
  -- the quantities
  set s2 := kw * kw with hs2
  set s3 := kw * s2 with hs3
  set e := p.c1 * s3 with he
  have hs3e : s3 = kw ^ 3 := by rw [hs3, hs2]; ring
  have he' : e = p.c1 * kw ^ 3 := by rw [he, hs3e]
  have hP1 : 1 ≤ (len + p.c2) ^ p.c3 := Nat.one_le_pow _ _ (by omega)
  have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hU : 2 ^ e ≤ p.c0 * 2 ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hK' : p.k len kw = p.c0 * 2 ^ e * (len + p.c2) ^ p.c3 := by rw [KP.k, he']
  have hKU : p.c0 * 2 ^ e ≤ p.k len kw := by rw [hK']; exact Nat.le_mul_of_pos_right _ (by omega)
  have h1U : 1 ≤ p.c0 * 2 ^ e := by omega
  have hKP : (len + p.c2) ^ p.c3 ≤ p.k len kw := by
    rw [hK']; exact Nat.le_mul_of_pos_left _ (by omega)
  have hes : e < 2 ^ e := Nat.lt_two_pow_self
  have hs3e' : s3 ≤ e := by rw [he]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hs2s3 : s2 ≤ s3 := by
    rcases Nat.eq_zero_or_pos kw with h | h
    · rw [hs2, h]; simp
    · rw [hs3]; exact Nat.le_mul_of_pos_left _ h
  have hbig : e < Bi := by omega
  have hsh : 1 * 2 ^ e < Bi := by rw [one_mul]; omega
  have hmid : p.c0 * (1 * 2 ^ e) < Bi := by rw [one_mul]; omega
  have hfin : p.c0 * (1 * 2 ^ e) * (len + p.c2) ^ p.c3 < Bi := by rw [one_mul, ← hK']; exact hK
  have hc0le : p.c0 ≤ p.c0 * 2 ^ e := Nat.le_mul_of_pos_right _ (by omega)
  have hc0B : p.c0 < Bi := by omega
  have hvkw : (Expr.var "kw").evalB Bi σ = some kw := by rw [← hkw]; exact RunStep.eval_var Bi σ "kw" (by omega)
  have hvlen : (Expr.var "len").evalB Bi σ = some len := by
    rw [← hlen]; exact RunStep.eval_var Bi σ "len" (by omega)
  have e2 : (ml (V "kw") (V "kw")).evalB Bi σ = some s2 :=
    RunStep.eval_mul Bi σ _ _ kw kw hvkw hvkw (by omega)
  have e3 : (ml (V "kw") (ml (V "kw") (V "kw"))).evalB Bi σ = some s3 :=
    RunStep.eval_mul Bi σ _ _ kw s2 hvkw e2 (by omega)
  have ee : (ml (L p.c1) (ml (V "kw") (ml (V "kw") (V "kw")))).evalB Bi σ = some e :=
    RunStep.eval_mul Bi σ _ _ p.c1 s3 (RunStep.eval_lit Bi _ σ hc1) e3 (by omega)
  have esh : (Expr.bin .shiftl (L 1) (ml (L p.c1) (ml (V "kw") (ml (V "kw") (V "kw"))))).evalB Bi σ
      = some (1 * 2 ^ e) :=
    RunStep.eval_shiftl Bi σ _ _ 1 e (RunStep.eval_lit Bi 1 σ hBi) ee hsh
  have eu : (ml (L p.c0) (.bin .shiftl (L 1) (ml (L p.c1) (ml (V "kw") (ml (V "kw") (V "kw")))))).evalB Bi σ
      = some (p.c0 * (1 * 2 ^ e)) :=
    RunStep.eval_mul Bi σ _ _ p.c0 (1 * 2 ^ e) (RunStep.eval_lit Bi _ σ hc0B) esh hmid
  have ebase : (pl (V "len") (L p.c2)).evalB Bi σ = some (len + p.c2) :=
    RunStep.eval_add Bi σ _ _ len p.c2 hvlen (RunStep.eval_lit Bi _ σ (by omega)) hlB
  have ep := pwE_eval ebase (by omega) hBi p.c3 (by omega)
  have := RunStep.eval_mul Bi σ _ _ _ _ eu ep hfin
  have h' : p.k len kw = p.c0 * (1 * 2 ^ e) * (len + p.c2) ^ p.c3 := by rw [one_mul]; exact hK'
  unfold kE
  rw [h']
  exact this

end Lax689794Proofs.Fun.VM.Ram

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning

/-- `len := i`; `kw := HA[HA[0]² + off]`; `K := kE`; `B := bE`. -/
def setKB (off : ℕ) (p : KP) : Com :=
  .seq (.assign "len" (V "i"))
    (.seq (.assign "kw" (G "HA" (pl (ml (G "HA" (L 0)) (G "HA" (L 0))) (L off))))
      (.seq (.assign "K" (kE p)) (.assign "B" bE)))

/-- The scalars set by `setKB`, as one environment. -/
def afterKB (x : List ℕ) (off : ℕ) (p : KP) (σ : IEnv) : IEnv :=
  (((σ.setVar "len" x.length).setVar "kw" (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0)).setVar "K"
    (p.k x.length (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0))).setVar "B"
    (bexp (wordMax x) (p.k x.length (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0)))

theorem bE_size : bE.size = 13 := by simp [bE]

theorem setKB_run {x : List ℕ} {A Bi off : ℕ} (p : KP) (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2)
    (hA : x.length ≤ A) (hxB : ∀ v ∈ x, v < Bi) (hidx : x.getD 0 0 * x.getD 0 0 + off < x.length)
    (hc1 : p.c1 < Bi) (hlB : x.length + p.c2 < Bi)
    (hK : p.k x.length (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0) < Bi)
    (hB : bexp (wordMax x) (p.k x.length (x.getD (x.getD 0 0 * x.getD 0 0 + off) 0)) < Bi)
    {σ : IEnv} (hi : σ.vars "i" = x.length) (hha : σ.arrs "HA" = arrOf A (fun j => x.getD j 0))
    (hM : σ.vars "M" = wordMax x) :
    Run Bi (setKB off p) σ (afterKB x off p σ) ((kE p).size + 40) := by
  set n := x.getD 0 0 with hn
  set kwv := x.getD (n * n + off) 0 with hkwv
  set Kv := p.k x.length kwv with hKv
  have hBi : 0 < Bi := by omega
  have hlenA : (σ.arrs "HA").length = A := by rw [hha]; simp
  have hnB : n < Bi := getD_lt hBi hxB 0
  have hkwB : kwv < Bi := getD_lt hBi hxB _
  -- step 1
  have r1 : Run Bi (.assign "len" (V "i")) σ (σ.setVar "len" x.length) 2 := by
    have := Run.assign (B := Bi) (x := "len") (e := V "i") (v := x.length)
      (by rw [← hi]; exact RunStep.eval_var Bi σ "i" (by omega))
    simpa using this.mono (by simp)
  set σ1 := σ.setVar "len" x.length with hσ1
  -- step 2
  have hσ1i : σ1.vars "i" = x.length := by simp [hσ1, hi]
  have hσ1a : σ1.arrs "HA" = arrOf A (fun j => x.getD j 0) := by simp [hσ1, hha]
  have hg0 : (G "HA" (L 0)).evalB Bi σ1 = some n := by
    have := RunStep.eval_get Bi σ1 "HA" (L 0) 0 (RunStep.eval_lit Bi 0 σ1 (by omega))
      (by rw [hσ1a]; simp; omega) (by rw [hσ1a, getD_arrOf _ (by omega)]; exact hnB)
    rw [hσ1a, getD_arrOf _ (by omega)] at this
    exact this
  have hsq : (ml (G "HA" (L 0)) (G "HA" (L 0))).evalB Bi σ1 = some (n * n) :=
    RunStep.eval_mul Bi σ1 _ _ n n hg0 hg0 (by omega)
  have hpl : (pl (ml (G "HA" (L 0)) (G "HA" (L 0))) (L off)).evalB Bi σ1 = some (n * n + off) :=
    RunStep.eval_add Bi σ1 _ _ (n * n) off hsq (RunStep.eval_lit Bi off σ1 (by omega)) (by omega)
  have hgk : (G "HA" (pl (ml (G "HA" (L 0)) (G "HA" (L 0))) (L off))).evalB Bi σ1 = some kwv := by
    have := RunStep.eval_get Bi σ1 "HA" _ (n * n + off) hpl
      (by rw [hσ1a]; simp; omega) (by rw [hσ1a, getD_arrOf _ (by omega)]; exact hkwB)
    rw [hσ1a, getD_arrOf _ (by omega)] at this
    exact this
  have r2 : Run Bi (.assign "kw" (G "HA" (pl (ml (G "HA" (L 0)) (G "HA" (L 0))) (L off)))) σ1
      (σ1.setVar "kw" kwv) 9 := by
    have := Run.assign (B := Bi) (x := "kw") hgk
    exact this.mono (by simp)
  set σ2 := σ1.setVar "kw" kwv with hσ2
  -- step 3
  have hσ2l : σ2.vars "len" = x.length := by simp [hσ2, hσ1]
  have hσ2k : σ2.vars "kw" = kwv := by simp [hσ2]
  have r3 : Run Bi (.assign "K" (kE p)) σ2 (σ2.setVar "K" Kv) ((kE p).size + 1) := by
    have := Run.assign (B := Bi) (x := "K") (kE_eval (σ := σ2) p h0 h1 h2 hσ2l hσ2k hc1 hlB hkwB hK)
    exact this.mono (by omega)
  set σ3 := σ2.setVar "K" Kv with hσ3
  -- step 4
  have hσ3M : σ3.vars "M" = wordMax x := by simp [hσ3, hσ2, hσ1, hM]
  have hσ3K : σ3.vars "K" = Kv := by simp [hσ3]
  have hMB : wordMax x < Bi := wordMax_lt hBi hxB
  have hKb : Kv < bexp (wordMax x) Kv := by
    unfold bexp; nlinarith [Nat.zero_le (wordMax x)]
  have hMK : wordMax x + Kv + 2 ≤ (wordMax x + Kv + 2) ^ 2 := by nlinarith [Nat.zero_le (wordMax x + Kv)]
  have hb1 : (pl (V "M") (V "K")).evalB Bi σ3 = some (wordMax x + Kv) :=
    RunStep.eval_add Bi σ3 _ _ _ _ (by rw [← hσ3M]; exact RunStep.eval_var Bi σ3 "M" (by omega))
      (by rw [← hσ3K]; exact RunStep.eval_var Bi σ3 "K" (by omega)) (by unfold bexp at hB; omega)
  have hb2 : (pl (pl (V "M") (V "K")) (L 2)).evalB Bi σ3 = some (wordMax x + Kv + 2) :=
    RunStep.eval_add Bi σ3 _ _ _ 2 hb1 (RunStep.eval_lit Bi 2 σ3 (by unfold bexp at hB; omega))
      (by unfold bexp at hB; omega)
  have hb3 : (ml (pl (pl (V "M") (V "K")) (L 2)) (pl (pl (V "M") (V "K")) (L 2))).evalB Bi σ3
      = some ((wordMax x + Kv + 2) * (wordMax x + Kv + 2)) :=
    RunStep.eval_mul Bi σ3 _ _ _ _ hb2 hb2 (by unfold bexp at hB; rw [← pow_two]; omega)
  have hb4 : bE.evalB Bi σ3 = some (bexp (wordMax x) Kv) := by
    have := RunStep.eval_add Bi σ3 _ _ _ 1 hb3 (RunStep.eval_lit Bi 1 σ3 (by unfold bexp at hB; omega)) (by
      unfold bexp at hB; rw [← pow_two]; omega)
    unfold bE bexp
    rw [← pow_two] at this
    exact this
  have r4 : Run Bi (.assign "B" bE) σ3 (σ3.setVar "B" (bexp (wordMax x) Kv)) 14 := by
    have := Run.assign (B := Bi) (x := "B") hb4
    exact this.mono (by rw [bE_size])
  unfold setKB afterKB
  exact (r1.seq (r2.seq (r3.seq r4))).mono (by omega)

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadSetup` -/

section

/-!
# the second heap array `HB` and the initial scalars

After reading, `HA[j] = x_j`.  The heap of the input list `x₀ :: x₁ :: … :: xₙ₋₁ :: nil` is laid out *forwards*: cell `j` is
`(x_j, B + j + 1)` for `j + 1 < n` and `(x_{n-1}, 0)` for the last one, root `B` (cell `0`).  `hbLoop` fills `HB[j] := B + j + 1`
for `j < n - 1` (the last cell keeps `HB = 0`, the empty list), and `setupCom` sets `sp hp run` and `STK[0] := B`.
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning ToVal

def hbBody : Com := .seq (.store "HB" (V "i") (pl (pl (V "B") (V "i")) (L 1))) (bump "i")

/-- `i := 0; while i < tot do HB[i] := B + i + 1; i++`. -/
def hbLoop : Com := .seq (.assign "i" (L 0)) (.while (.lt (V "i") (V "tot")) hbBody)

def hbCom : Com := .seq (.assign "tot" (mi (V "len") (L 1))) hbLoop

/-- The invariant of the `HB` fill. -/
def HbInv (A Bv N : ℕ) (σ : IEnv) : Prop :=
  σ.vars "tot" = N ∧ σ.vars "i" ≤ N ∧ σ.vars "B" = Bv ∧
    σ.arrs "HB" = arrOf A (fun j => if j < σ.vars "i" then Bv + j + 1 else 0)

theorem hbBody_spec {A Bv N Bi : ℕ} (hNA : N ≤ A) (hb : Bv + N + 1 < Bi) :
    Spec Bi (fun σ => HbInv A Bv N σ ∧ σ.vars "i" < N) hbBody
      (fun σ σ' => HbInv A Bv N σ' ∧ σ'.vars "i" = σ.vars "i" + 1) 12 := by
  refine Spec.pre (P := fun σ => HbInv A Bv N σ ∧ σ.vars "i" < N ∧ σ.vars "i" < (σ.arrs "HB").length ∧
    Bv + σ.vars "i" + 1 < Bi ∧ σ.vars "i" + 1 < Bi) ?_ ?_
  · unfold hbBody bump
    intro σ widthPrecondition
    rcases widthPrecondition with ⟨widthCondition1,⟨widthCondition2,⟨widthCondition3,⟨widthCondition4,widthCondition5⟩⟩⟩⟩
    refine (fun (bound1 : σ.vars "B" < Bi) => ?_) ?_
    refine (fun (bound2 : σ.vars "B" + σ.vars "i" < Bi) => ?_) ?_
    refine (fun (bound3 : σ.vars "B" + σ.vars "i" + 1 < Bi) => ?_) ?_
    have run1 := (RunStep.store Bi σ ("HB") (V "i") (pl (pl (V "B") (V "i")) (L 1)) (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1) (RunStep.eval_var Bi σ ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_add Bi σ (pl (V "B") (V "i")) (L 1) (σ.vars "B" + σ.vars "i") (1) (RunStep.eval_add Bi σ (V "B") (V "i") (σ.vars "B") (σ.vars "i") (RunStep.eval_var Bi σ ("B") bound1) (RunStep.eval_var Bi σ ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) bound2) (RunStep.eval_lit Bi (1) σ (by first | assumption | omega | (simp <;> omega) | simp_all)) bound3) (by first | assumption | omega | (simp <;> omega) | simp_all))
    have run2 := (RunStep.assign Bi (σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)) ("i") (pl (V "i") (L 1)) ((σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)).vars "i" + 1) (RunStep.eval_add Bi (σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)) (V "i") (L 1) ((σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)).vars "i") (1) (RunStep.eval_var Bi (σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)) ("i") (by first | assumption | omega | (simp <;> omega) | simp_all)) (RunStep.eval_lit Bi (1) (σ.setArr "HB" (σ.vars "i") (σ.vars "B" + σ.vars "i" + 1)) (by first | assumption | omega | (simp <;> omega) | simp_all)) (by first | assumption | omega | (simp <;> omega) | simp_all)))
    have run3 := (RunStep.seq _ _ _ _ _ _ _ _ run1 run2)
    refine ⟨_, RunStep.mono _ _ _ _ _ _ run3 (by first | (simp <;> omega) | omega), ?_⟩
    all_goals try dsimp only at *
    all_goals try (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals have hI : HbInv A Bv N σ := ‹_›
    all_goals have hBv : σ.vars "B" = Bv := hI.2.2.1
    all_goals have hlt : σ.vars "i" < N := ‹_›
    all_goals try (first | assumption | omega)
    all_goals refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals try (simp only [vars_setVar, arrs_setVar, inp_setVar, out_setVar, vars_setArr, arrs_setArr, inp_setArr, out_setArr, ↓reduceIte, String.reduceEq, eq_self, if_true, if_false] at *)
    all_goals first
      | exact hI.1
      | omega
      | trivial
      | (rw [hI.2.2.2, set_arrOf]; congr 1; funext k
         rw [hBv]
         split_ifs with h1 h2 <;>
           first | rfl | (exfalso; omega) | (have : k = σ.vars "i" := by omega
                                             subst this; rfl))
  · intro σ ⟨hI, hlt⟩
    obtain ⟨_, _, hBv, hHB⟩ := hI
    have hl : (σ.arrs "HB").length = A := by rw [hHB]; simp
    exact ⟨⟨‹_›, ‹_›, hBv, hHB⟩, hlt, by omega, by omega, by omega⟩

theorem hbLoop_spec {A Bv N Bi : ℕ} (hNA : N ≤ A) (hb : Bv + N + 1 < Bi) (hNB : N < Bi) :
    Spec Bi (fun σ => HbInv A Bv N (σ.setVar "i" 0)) hbLoop
      (fun _ σ' => HbInv A Bv N σ' ∧ σ'.vars "i" = N) ((12 + 4) * N + 6) :=
  Spec.forRangeZero "i" "tot" (HbInv A Bv N) N 12 hNB (fun _ h => h.2.1) (fun _ h => h.1)
    (hbBody_spec hNA hb)

/-- The whole `HB` phase: from `len = |x|`, `B = Bv` and `HB` all zero. -/
theorem hbCom_spec {A Bv n Bi : ℕ} (hnA : n ≤ A) (hn : 1 ≤ n) (hb : Bv + n + 1 < Bi) (hnB : n < Bi) :
    Spec Bi (fun σ => σ.vars "len" = n ∧ σ.vars "B" = Bv ∧ σ.arrs "HB" = arrOf A (fun _ => 0)) hbCom
      (fun _ σ' => HbInv A Bv (n - 1) σ' ∧ σ'.vars "i" = n - 1 ∧ σ'.vars "len" = n) (12 + (16 * n + 6)) := by
  have h1 : Spec Bi (fun σ : IEnv => σ.vars "len" = n ∧ σ.vars "B" = Bv ∧ σ.arrs "HB" = arrOf A (fun _ => 0))
      (.assign "tot" (mi (V "len") (L 1))) (fun σ σ' => σ' = σ.setVar "tot" (σ.vars "len" - 1)) 4 := by
    have := Spec.assign (B := Bi) (P := fun σ : IEnv => σ.vars "len" = n ∧ σ.vars "B" = Bv ∧
        σ.arrs "HB" = arrOf A (fun _ => 0)) (x := "tot") (e := mi (V "len") (L 1))
      (f := fun σ => σ.vars "len" - 1) (by
        intro σ ⟨hl, _, _⟩
        exact RunStep.eval_sub Bi σ _ _ _ 1 (RunStep.eval_var Bi σ "len" (by omega))
          (RunStep.eval_lit Bi 1 σ (by omega)) (by omega))
    exact this.mono (by simp)
  have h2 := (hbLoop_spec (A := A) (Bv := Bv) (N := n - 1) (Bi := Bi) (by omega) (by omega) (by omega)).frame
  refine Spec.mono (Spec.seq h1 h2 ?_ ?_) (by omega)
  · intro σ σ' ⟨hl, hB, hHB⟩ hq
    subst hq
    refine ⟨by simp; omega, by simp, by simpa using hB, ?_⟩
    simpa using hHB
  · intro σ σ' σ'' ⟨hl, _, _⟩ hq hq'
    subst hq
    refine ⟨hq'.1.1, hq'.1.2, ?_⟩
    rw [hq'.2.1 "len" (by decide)]
    simpa using hl

/-! ## The initial scalars -/

/-- `sp := 1; hp := len; run := 1; STK[0] := B`. -/
def setupCom : Com :=
  .seq (.assign "sp" (L 1)) (.seq (.assign "hp" (V "len"))
    (.seq (.assign "run" (L 1)) (.store "STK" (L 0) (V "B"))))

def afterSetup (n Bv : ℕ) (σ : IEnv) : IEnv :=
  (((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1).setArr "STK" 0 Bv

theorem setup_run {Bi n Bv : ℕ} (h1 : 1 < Bi) {σ : IEnv} (hlen : σ.vars "len" = n) (hB : σ.vars "B" = Bv) (hn : n < Bi)
    (hBv : Bv < Bi) (hSTK : 0 < (σ.arrs "STK").length) :
    Run Bi setupCom σ (afterSetup n Bv σ) 12 := by
  have r1 : Run Bi (.assign "sp" (L 1)) σ (σ.setVar "sp" 1) 2 :=
    (Run.assign (B := Bi) (x := "sp") (RunStep.eval_lit Bi 1 σ h1)).mono (by simp)
  have r2 : Run Bi (.assign "hp" (V "len")) (σ.setVar "sp" 1) ((σ.setVar "sp" 1).setVar "hp" n) 2 := by
    have := Run.assign (B := Bi) (x := "hp") (e := V "len") (σ := σ.setVar "sp" 1) (v := n)
      (by have := RunStep.eval_var Bi (σ.setVar "sp" 1) "len" (by simp; omega); simpa [hlen] using this)
    exact this.mono (by simp)
  have r3 : Run Bi (.assign "run" (L 1)) ((σ.setVar "sp" 1).setVar "hp" n)
      (((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1) 2 :=
    (Run.assign (B := Bi) (x := "run") (RunStep.eval_lit Bi 1 _ h1)).mono (by simp)
  have r4 : Run Bi (.store "STK" (L 0) (V "B")) (((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1)
      ((((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1).setArr "STK" 0 Bv) 3 := by
    have := Run.store (B := Bi) (a := "STK") (i := L 0) (e := V "B") (idx := 0) (v := Bv)
      (σ := ((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1) (RunStep.eval_lit Bi 0 _ (by omega))
      (by have := RunStep.eval_var Bi (((σ.setVar "sp" 1).setVar "hp" n).setVar "run" 1) "B" (by simp; omega)
          simpa [hB] using this) (by simpa using hSTK)
    exact this.mono (by simp)
  unfold setupCom afterSetup
  exact (r1.seq (r2.seq (r3.seq r4))).mono (by omega)

/-! ## The heap of the input list -/

/-- The tail pointer of cell `j` of the forward layout of a list of length `n`. -/
def hbF (Bv n j : ℕ) : ℕ := if j + 1 < n then Bv + j + 1 else 0

/-- The heap of the input word: cell `j = (x_j, hbF)`. -/
def heapOf (x : List ℕ) (Bv : ℕ) : List (ℕ × ℕ) :=
  (List.range x.length).map (fun j => (x.getD j 0, hbF Bv x.length j))

theorem heapOf_length (x : List ℕ) (Bv : ℕ) : (heapOf x Bv).length = x.length := by simp [heapOf]

theorem heapOf_get {x : List ℕ} {Bv j : ℕ} (hj : j < x.length) :
    (heapOf x Bv)[j]? = some (x.getD j 0, hbF Bv x.length j) := by
  simp [heapOf, hj]

/-- Every suffix of the input list is represented in the forward layout. -/
theorem rep_suffix {x : List ℕ} {Bv : ℕ} (hB : 0 < Bv) (hxB : ∀ v ∈ x, v < Bv) :
    ∀ m j, x.length - j = m → j ≤ x.length →
      Rep Bv (heapOf x Bv) (if j < x.length then Bv + j else 0) (listVal (x.drop j)) := by
  intro m
  induction m with
  | zero =>
    intro j hm hj
    have : x.length ≤ j := by omega
    rw [if_neg (by omega), List.drop_of_length_le this]
    exact Rep.nat hB
  | succ m ih =>
    intro j hm hj
    have hlt : j < x.length := by omega
    rw [if_pos hlt, List.drop_eq_getElem_cons hlt]
    have hxj : x[j] = x.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have hxjB : x[j] < Bv := hxB _ (List.getElem_mem _)
    have := ih (j + 1) (by omega) (by omega)
    have hcell := heapOf_get (x := x) (Bv := Bv) hlt
    show Rep Bv (heapOf x Bv) (Bv + j) (Val.cons (Val.nat x[j]) (listVal (x.drop (j + 1))))
    refine Rep.cons hcell (a := x.getD j 0) (b := hbF Bv x.length j) ?_ ?_
    · rw [← hxj]; exact Rep.nat hxjB
    · unfold hbF
      by_cases h : j + 1 < x.length
      · rw [if_pos h]
        have e : Bv + j + 1 = Bv + (j + 1) := by ring
        rw [e]
        simpa [if_pos h] using this
      · rw [if_neg h]
        simpa [if_neg h] using this

theorem rep_input {x : List ℕ} {Bv : ℕ} (hB : 0 < Bv) (hxB : ∀ v ∈ x, v < Bv) (hx : x ≠ []) :
    Rep Bv (heapOf x Bv) Bv (toVal x) := by
  have hpos : 0 < x.length := List.length_pos_iff.mpr hx
  have := rep_suffix (x := x) hB hxB x.length 0 (by omega) (by omega)
  rw [if_pos hpos, List.drop_zero, Nat.add_zero] at this
  rw [toVal_list]
  exact this

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMLoadInit` -/

section

/-!
# the loaded environment represents the initial VM configuration

`Loaded` collects the facts the loader leaves in the environment (scalars, and each array as a named function `arrOf`);
`abs_of_loaded` and `cst_of_loaded` turn them into the two hypotheses of `vm_ram_correctF`:
`Abs ⟨0, [Bv], [], heapOf x Bv⟩ σ` (via `Abs.init`) and `Cst (mkProgF …) W Bi σ` (via `Cst.of_arrays`).
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning ToVal

/-! ## The code lists -/

/-- The code of the machine program of `Δ` (functions `< N`, entry `main` of arity 1). -/
def codeL (Δ : ℕ → Option Tm) (N main : ℕ) : List Instr := progCode Δ N main 1

def opsL (Δ : ℕ → Option Tm) (N main : ℕ) : List ℕ := (codeL Δ N main).map opc

def opasL (Δ : ℕ → Option Tm) (N main : ℕ) : List ℕ := (codeL Δ N main).map opa

def ftL (Δ : ℕ → Option Tm) (N : ℕ) : List ℕ := (List.range N).map (offset Δ)

theorem opsL_getD (Δ : ℕ → Option Tm) (N main Bv k : ℕ) :
    (opsL Δ N main).getD k 0 = opc ((mkProgF Δ N main 1 Bv).code k) := by
  show ((codeL Δ N main).map opc).getD k 0 = opc ((codeL Δ N main).getD k .halt)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (codeL Δ N main)[k]? <;> simp [opc]

theorem opasL_getD (Δ : ℕ → Option Tm) (N main Bv k : ℕ) :
    (opasL Δ N main).getD k 0 = opa ((mkProgF Δ N main 1 Bv).code k) := by
  show ((codeL Δ N main).map opa).getD k 0 = opa ((codeL Δ N main).getD k .halt)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (codeL Δ N main)[k]? <;> simp [opa]

theorem ftL_getD (Δ : ℕ → Option Tm) (N main Bv k : ℕ) :
    (ftL Δ N).getD k 0 = (mkProgF Δ N main 1 Bv).ft k := by
  rw [mkProgF_ft, ftL, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : k < N
  · rw [if_pos h]; simp [h]
  · rw [if_neg h]; simp [h]

theorem opasL_le (Δ : ℕ → Option Tm) (N main Bv k : ℕ) :
    opa ((mkProgF Δ N main 1 Bv).code k) ≤ wordMax (opasL Δ N main) := by
  rw [← opasL_getD Δ N main Bv k]; exact wordMax_getD_le _ _

theorem opsL_length (Δ : ℕ → Option Tm) (N main : ℕ) : (opsL Δ N main).length = (codeL Δ N main).length := by
  simp [opsL]

theorem opasL_length (Δ : ℕ → Option Tm) (N main : ℕ) : (opasL Δ N main).length = (codeL Δ N main).length := by
  simp [opasL]

theorem ftL_length (Δ : ℕ → Option Tm) (N : ℕ) : (ftL Δ N).length = N := by simp [ftL]

theorem opsL_lt (Δ : ℕ → Option Tm) (N main : ℕ) : ∀ v ∈ opsL Δ N main, v ≤ 16 := by
  intro v hv
  simp only [opsL, List.mem_map] at hv
  obtain ⟨i, _, rfl⟩ := hv
  exact opc_le i

/-! ## The loaded environment -/

/-- What the loader leaves. `A = W + 1` is the length of every array. -/
structure Loaded (Δ : ℕ → Option Tm) (N main : ℕ) (x : List ℕ) (Bv A : ℕ) (σ : IEnv) : Prop where
  pc : σ.vars "pc" = 0
  sp : σ.vars "sp" = 1
  rp : σ.vars "rp" = 0
  hp : σ.vars "hp" = x.length
  tb : σ.vars "B" = Bv
  run : σ.vars "run" = 1
  ha : σ.arrs "HA" = arrOf A (fun j => x.getD j 0)
  hb : σ.arrs "HB" = arrOf A (hbF Bv x.length)
  stk : σ.arrs "STK" = arrOf A (fun j => if j = 0 then Bv else 0)
  rpc : (σ.arrs "RETPC").length = A
  rh : (σ.arrs "RETH").length = A
  op : σ.arrs "OP" = arrOf A (fun k => (opsL Δ N main).getD k 0)
  oa : σ.arrs "OA" = arrOf A (fun k => (opasL Δ N main).getD k 0)
  ft : σ.arrs "FT" = arrOf A (fun k => (ftL Δ N).getD k 0)

theorem pfx_arrOf {l : List ℕ} {A : ℕ} {f : ℕ → ℕ} (h : ∀ j (hj : j < l.length), f j = l[j]) (hA : l.length ≤ A) :
    Pfx l (arrOf A f) := by
  intro j hj
  rw [getElem?_arrOf f (by omega), h j hj, List.getElem?_eq_getElem hj]

theorem abs_of_loaded {Δ : ℕ → Option Tm} {N main : ℕ} {x : List ℕ} {Bv A : ℕ} {σ : IEnv}
    (h : Loaded Δ N main x Bv A σ) (hA : x.length ≤ A) (hA1 : 1 ≤ A) (hx : x ≠ []) :
    Abs ⟨0, [Bv], [], heapOf x Bv⟩ σ := by
  refine Abs.init h.pc (by simpa using h.sp) h.rp (by rw [h.hp, heapOf_length]) ?_ ?_ ?_
  · rw [h.stk]
    refine pfx_arrOf ?_ hA1
    intro j hj
    simp at hj
    subst hj; simp
  · rw [h.ha]
    refine pfx_arrOf ?_ (by simpa [heapOf] using hA)
    intro j hj
    simp [heapOf] at hj ⊢
  · rw [h.hb]
    refine pfx_arrOf ?_ (by simpa [heapOf] using hA)
    intro j hj
    simp [heapOf] at hj ⊢

theorem cst_of_loaded {Δ : ℕ → Option Tm} {N main : ℕ} {x : List ℕ} {Bv A Bi : ℕ} {σ : IEnv}
    (h : Loaded Δ N main x Bv A σ) {W : ℕ} (hAW : A = W + 1) (hBW : Bv ≤ W) (hBi : W + 18 ≤ Bi)
    (hmo : wordMax (opasL Δ N main) < Bi) :
    Cst (mkProgF Δ N main 1 Bv) W Bi σ := by
  subst hAW
  refine Cst.of_arrays h.tb ?_ ?_ ?_ ?_ ?_ hBW hBi
  · rw [h.op]; exact arrOf_congr (fun k _ => opsL_getD Δ N main Bv k)
  · rw [h.oa]; exact arrOf_congr (fun k _ => opasL_getD Δ N main Bv k)
  · rw [h.ft]; exact arrOf_congr (fun k _ => ftL_getD Δ N main Bv k)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · rw [h.stk]; simp
    · exact h.rpc
    · exact h.rh
    · rw [h.ha]; simp
    · rw [h.hb]; simp
  · intro i _
    exact lt_of_le_of_lt (opasL_le Δ N main Bv i) hmo

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMSolveWrite` -/

section

/-!
# the writer — emit the output list from the final heap

After the VM has halted, `STK[0]` holds a word `w` with `Rep B H' w (listVal out)`.  The writer walks the list:
`while B - 1 < w do write HA[w - B]; w := HB[w - B]` (`B - 1 < w` is `w ≥ B`, i.e. `w` is a pointer, since `1 ≤ B`).
Its cost is linear in `|out|`; the caller must charge `|out|` (a value's tree size is not bounded by the derivation cost).
-/

namespace Lax689794Proofs.Fun.VM.Ram

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning ToVal

def wrBody : Com :=
  .seq (.write (G "HA" (mi (V "w") (V "B")))) (.assign "w" (G "HB" (mi (V "w") (V "B"))))

def wrLoop : Com := .while (.lt (mi (V "B") (L 1)) (V "w")) wrBody

/-- `w := STK[0]` then the loop. -/
def wrCom : Com := .seq (.assign "w" (G "STK" (L 0))) wrLoop

theorem wrLoop_run {Bi B : ℕ} {H : List (ℕ × ℕ)} (hB : 1 ≤ B) (hBi : B + H.length + 1 < Bi) :
    ∀ (l : List ℕ) (w : ℕ) (σ : IEnv), Rep B H w (listVal l) → σ.vars "w" = w → σ.vars "B" = B →
      Pfx (H.map Prod.fst) (σ.arrs "HA") → Pfx (H.map Prod.snd) (σ.arrs "HB") →
      ∃ σ', Run Bi wrLoop σ σ' (16 * l.length + 6) ∧ σ'.out = σ.out ++ l := by
  intro l
  induction l with
  | nil =>
    intro w σ hr hw hb _ _
    have hw0 : w = 0 := (Rep.nat_inv (by simpa [listVal] using hr)).1
    have hcond : (Cond.lt (mi (V "B") (L 1)) (V "w")).evalB Bi σ = some false := by
      have := RunStep.cond_lt_false Bi σ (mi (V "B") (L 1)) (V "w") (B - 1) w
        (RunStep.eval_sub Bi σ _ _ B 1 (by rw [← hb]; exact RunStep.eval_var Bi σ "B" (by omega))
          (RunStep.eval_lit Bi 1 σ (by omega)) (by omega))
        (by rw [← hw]; exact RunStep.eval_var Bi σ "w" (by omega)) (by omega)
      exact this
    exact ⟨σ, (Run.while_false hcond).mono (by simp), by simp⟩
  | cons a l ih =>
    intro w σ hr hw hb hHA hHB
    have hr' : Rep B H w (Val.cons (Val.nat a) (listVal l)) := by simpa [listVal] using hr
    obtain ⟨p, a', b, hwp, hp, hra, hrb⟩ := hr'.cons_inv
    have ha' : a' = a := (Rep.nat_inv hra).1
    have hpl : p < H.length := (List.getElem?_eq_some_iff.mp hp).1
    have haB : a < B := (Rep.nat_inv hra).2
    rw [ha'] at hp hra
    have hcond : (Cond.lt (mi (V "B") (L 1)) (V "w")).evalB Bi σ = some true := by
      have := RunStep.cond_lt_true Bi σ (mi (V "B") (L 1)) (V "w") (B - 1) w
        (RunStep.eval_sub Bi σ _ _ B 1 (by rw [← hb]; exact RunStep.eval_var Bi σ "B" (by omega))
          (RunStep.eval_lit Bi 1 σ (by omega)) (by omega))
        (by rw [← hw]; exact RunStep.eval_var Bi σ "w" (by omega)) (by omega)
      exact this
    have hidx : (mi (V "w") (V "B")).evalB Bi σ = some p := by
      have := RunStep.eval_sub Bi σ (V "w") (V "B") w B
        (by rw [← hw]; exact RunStep.eval_var Bi σ "w" (by omega))
        (by rw [← hb]; exact RunStep.eval_var Bi σ "B" (by omega)) (by omega)
      rw [show w - B = p by omega] at this
      exact this
    have hHAp : (σ.arrs "HA")[p]? = some a := hHA.get (j := p) (x := a) (by simp [hp])
    have hHBp : (σ.arrs "HB")[p]? = some b := hHB.get (j := p) (x := b) (by simp [hp])
    have hpA : p < (σ.arrs "HA").length := (List.getElem?_eq_some_iff.mp hHAp).1
    have hpB : p < (σ.arrs "HB").length := (List.getElem?_eq_some_iff.mp hHBp).1
    have hgA : (σ.arrs "HA").getD p 0 = a := by
      rw [List.getD_eq_getElem?_getD, hHAp]; rfl
    have hgB : (σ.arrs "HB").getD p 0 = b := by
      rw [List.getD_eq_getElem?_getD, hHBp]; rfl
    have hbl : b < B + H.length := Rep.lt hrb
    -- the body
    have r1 : Run Bi (.write (G "HA" (mi (V "w") (V "B")))) σ { σ with out := σ.out ++ [a] } 5 := by
      have := Run.write (B := Bi) (σ := σ) (e := G "HA" (mi (V "w") (V "B"))) (v := a)
        (by have := RunStep.eval_get Bi σ "HA" (mi (V "w") (V "B")) p hidx hpA (by rw [hgA]; omega)
            rwa [hgA] at this)
      exact this.mono (by simp)
    set σ1 : IEnv := { σ with out := σ.out ++ [a] } with hσ1
    have hidx1 : (mi (V "w") (V "B")).evalB Bi σ1 = some p := hidx
    have r2 : Run Bi (.assign "w" (G "HB" (mi (V "w") (V "B")))) σ1 (σ1.setVar "w" b) 5 := by
      have := Run.assign (B := Bi) (σ := σ1) (x := "w") (e := G "HB" (mi (V "w") (V "B"))) (v := b)
        (by have := RunStep.eval_get Bi σ1 "HB" (mi (V "w") (V "B")) p hidx1 hpB (by rw [hgB]; omega)
            rwa [hgB] at this)
      exact this.mono (by simp)
    obtain ⟨σ', hr', hout'⟩ := ih b (σ1.setVar "w" b) hrb (by simp) (by simpa [hσ1] using hb)
      (by simpa [hσ1] using hHA) (by simpa [hσ1] using hHB)
    refine ⟨σ', ?_, ?_⟩
    · have := run_while_step hcond (r1.seq r2) hr'
      exact this.mono (by simp; omega)
    · simp [hσ1] at hout'
      simp [hout']

theorem wrCom_run {Bi B w : ℕ} {H : List (ℕ × ℕ)} {l : List ℕ} {σ : IEnv} (hB : 1 ≤ B)
    (hBi : B + H.length + 1 < Bi) (hr : Rep B H w (listVal l)) (hstk : (σ.arrs "STK")[0]? = some w)
    (hb : σ.vars "B" = B) (hHA : Pfx (H.map Prod.fst) (σ.arrs "HA"))
    (hHB : Pfx (H.map Prod.snd) (σ.arrs "HB")) :
    ∃ σ', Run Bi wrCom σ σ' (16 * l.length + 12) ∧ σ'.out = σ.out ++ l := by
  have hwl : w < B + H.length := Rep.lt hr
  have hlen : 0 < (σ.arrs "STK").length := (List.getElem?_eq_some_iff.mp hstk).1
  have hg : (σ.arrs "STK").getD 0 0 = w := by rw [List.getD_eq_getElem?_getD, hstk]; rfl
  have r1 : Run Bi (.assign "w" (G "STK" (L 0))) σ (σ.setVar "w" w) 3 := by
    have := Run.assign (B := Bi) (σ := σ) (x := "w") (e := G "STK" (L 0)) (v := w)
      (by have := RunStep.eval_get Bi σ "STK" (L 0) 0 (RunStep.eval_lit Bi 0 σ (by omega)) hlen
            (by rw [hg]; omega)
          rwa [hg] at this)
    exact this.mono (by simp)
  obtain ⟨σ', hr', ho⟩ := wrLoop_run hB hBi l w (σ.setVar "w" w) hr (by simp) (by simpa using hb)
    (by simpa using hHA) (by simpa using hHB)
  exact ⟨σ', (r1.seq hr').mono (by omega), by simpa using ho⟩

end Lax689794Proofs.Fun.VM.Ram

end

/-! ### `Lax689794Proofs.Fun.VMSolveDefs` -/

section

/-!
# the whole program `solveCom`, its layout, and the numeric quantities

`solveCom Δ N main fmt p` is the single IMP+ command of `compile_solves`:

    read the word into the heap array · compute `K`, `B` · fill `HB` · initial scalars · load `OP`, `OA`, `FT`
    · `vmLoop` · write the output list.

Numeric quantities (all functions of the input `x` and of the fixed data `Δ N main fmt p`):

* `Kx p fmt x = c₀ · 2^(c₁ kw³) · (|x| + c₂)^c₃` — the cost bound of the functional run (`kw = fmt.kw x`, the entry `k`/`l`);
* `Bx p fmt x = (maxEntry x + Kx + 2)² + 1` — the tag bound of the VM;
* `kappa Δ N main p` — the constant, `1000 ·` (program length + table size + largest operand + largest table entry
  + `c₀ + c₁ + c₂` + size of `kE` + 1);
* the IMP+ value bound `Bimp = 2 Bx + 4 (Kx + |x| + 8) + kappa`, the word bound `Wx`, the array length `Wx + 1`.
-/

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram

def nOfWord (x : List ℕ) : ℕ := x.getD 0 0

/-- The length of the word in the format, read off the header. -/
def fmtLen : Fmt → List ℕ → ℕ
  | .graphK, x => nOfWord x * nOfWord x + 2
  | .graphKLD, x => 1 + nOfWord x * nOfWord x + 2 + 1 + 3 * x.getD (1 + nOfWord x * nOfWord x + 2) 0

def Fmt.loadCom : Fmt → Com
  | .graphK => loadK
  | .graphKLD => loadKLD

/-! ## The constants of the program -/

def progLen (Δ : ℕ → Option Tm) (N main : ℕ) : ℕ := (codeL Δ N main).length

def kS (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : ℕ :=
  progLen Δ N main + N + wordMax (opasL Δ N main) + wordMax (ftL Δ N) + p.c0 + p.c1 + p.c2 + (kE p).size + 1

def kappa (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : ℕ := 1000 * kS Δ N main p

/-- The IMP+ value bound. -/
def Bimp (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x : List ℕ) : ℕ :=
  2 * Bx p fmt x + 4 * (Kx p fmt x + x.length + 8) + kappa Δ N main p

/-- The IMP+ cost bound. -/
def Cimp (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x : List ℕ) : ℕ :=
  kappa Δ N main p * (Kx p fmt x + x.length + 1)

/-- The word bound of the VM run: `W₀ + len + B + 3K + 3` with `W₀ = B + |x| + 1`. -/
def Wx (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x : List ℕ) : ℕ :=
  (Bx p fmt x + x.length + 1) + progLen Δ N main + Bx p fmt x + 3 * Kx p fmt x + 3

/-! ## The program -/

def solveCom (Δ : ℕ → Option Tm) (N main : ℕ) (fmt : Fmt) (p : KP) : Com :=
  .seq fmt.loadCom (.seq (setKB fmt.off p) (.seq hbCom (.seq setupCom
    (.seq (storeSeq "OP" 0 (opsL Δ N main)) (.seq (storeSeq "OA" 0 (opasL Δ N main))
      (.seq (storeSeq "FT" 0 (ftL Δ N)) (.seq vmLoop wrCom)))))))

/-- The layout: the interpreter's plus the loader's scalars. -/
def solveLayout : Layout where
  scalars := ["pc", "sp", "rp", "hp", "B", "run", "op", "oa", "t1", "t2", "i", "tot", "v", "M", "len", "kw", "K", "w"]
  arrays := arrNames
  temps := 8

/-! ## Compilability -/

theorem ok_hdrCom (t0 : ℕ) : Com.Ok solveLayout (hdrCom t0) := by unfold hdrCom; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_rdOne : Com.Ok solveLayout rdOne := by unfold rdOne; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_rdLoop : Com.Ok solveLayout rdLoop := by unfold rdLoop; simp only [Com.Ok]; refine ⟨?_, ok_rdOne⟩; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_loadK : Com.Ok solveLayout loadK := ⟨ok_hdrCom 2, ok_rdLoop⟩

theorem ok_loadKLD : Com.Ok solveLayout loadKLD := by
  unfold loadKLD
  refine ⟨ok_hdrCom 3, ok_rdLoop, ok_rdOne, ?_, ok_rdLoop⟩
  (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_loadCom (fmt : Fmt) : Com.Ok solveLayout fmt.loadCom := by
  cases fmt
  · exact ok_loadK
  · exact ok_loadKLD

theorem pwE_ok {Ly : Layout} {e : Expr} {d : ℕ} (h1 : Expr.Ok Ly e (d + 1))
    (hd : d < Ly.temps) : ∀ n, Expr.Ok Ly (pwE e n) d := by
  intro n
  induction n with
  | zero => exact Expr.ok_lit _ _ _
  | succ n ih => exact ⟨ih, h1, hd⟩

theorem ok_kE (p : KP) : Expr.Ok solveLayout (kE p) 0 := by
  unfold kE
  refine ⟨?_, ?_, by simp [solveLayout]⟩
  · refine pwE_ok ?_ (by simp [solveLayout]) _
    simp [Expr.Ok, solveLayout, pl, V, L]
  · simp [Expr.Ok, solveLayout, ml, V, L]

theorem ok_setKB (off : ℕ) (p : KP) : Com.Ok solveLayout (setKB off p) := by
  unfold setKB
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Com.Ok, Expr.Ok, solveLayout, V]
  · simp [Com.Ok, Expr.Ok, solveLayout, V, L, G, pl, ml, arrNames]
  · exact ⟨by simp [solveLayout], ok_kE p⟩
  · refine ⟨by simp [solveLayout], ?_⟩
    simp [bE, Expr.Ok, solveLayout, V, L, pl, ml]

theorem ok_hbCom : Com.Ok solveLayout hbCom := by
  unfold hbCom hbLoop hbBody; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_setupCom : Com.Ok solveLayout setupCom := by unfold setupCom; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_wrCom : Com.Ok solveLayout wrCom := by unfold wrCom wrLoop wrBody; (simp [Com.Ok, Cond.Ok, Expr.Ok, condExpr, solveLayout, arrNames, V, L, G, pl, ml, mi, bump])

theorem ok_vmLoop' : Com.Ok solveLayout vmLoop :=
  com_ok_mono (L := Lvm) (L' := solveLayout) (by intro x hx; simp [Lvm] at hx; simp [solveLayout]; tauto)
    (by intro a ha; exact ha) (by simp [Lvm, solveLayout]) _ ok_vmLoop

theorem ok_solveCom (Δ : ℕ → Option Tm) (N main : ℕ) (fmt : Fmt) (p : KP) :
    Com.Ok solveLayout (solveCom Δ N main fmt p) := by
  have h0 : 0 < solveLayout.temps := by simp [solveLayout]
  unfold solveCom
  refine ⟨ok_loadCom fmt, ok_setKB _ p, ok_hbCom, ok_setupCom, ?_, ?_, ?_, ok_vmLoop', ok_wrCom⟩
  · exact storeSeq_ok (by simp [solveLayout, arrNames]) h0 _ _
  · exact storeSeq_ok (by simp [solveLayout, arrNames]) h0 _ _
  · exact storeSeq_ok (by simp [solveLayout, arrNames]) h0 _ _

end Lax689794Proofs.Fun.Load

end

/-! ### `Lax689794Proofs.Fun.VMSolvePhases` -/

section

/-!
# the phases of `solveCom` on the input `x`, with frames

`read_phase`, and the numeric facts about `Bimp` that all phases share.
-/

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram ToVal

/-! ## Numeric facts -/

theorem N_le_progLen (Δ : ℕ → Option Tm) (N main : ℕ) : N ≤ progLen Δ N main := by
  have h : progLen Δ N main = offset Δ N := by
    simp [progLen, codeL, progCode, stub, offset_eq]; ring
  rw [h]; exact le_offset Δ N

theorem le_wordMax_of_mem {l : List ℕ} {v : ℕ} (hv : v ∈ l) : v ≤ wordMax l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have : l.getD j 0 = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [← this]; exact wordMax_getD_le l j

theorem bexp_gt_M (M K : ℕ) : M < bexp M K := by unfold bexp; nlinarith [Nat.zero_le (M + K + 2)]

theorem bexp_gt_K (M K : ℕ) : K < bexp M K := by unfold bexp; nlinarith [Nat.zero_le (M + K + 2)]

theorem bexp_ge_two (M K : ℕ) : 2 ≤ bexp M K := by unfold bexp; nlinarith [Nat.zero_le (M + K + 2)]

theorem entry_lt_Bx (p : KP) (fmt : Fmt) (x : List ℕ) : ∀ v ∈ x, v < Bx p fmt x := by
  intro v hv
  have h1 : v ≤ wordMax x := by
    have : ∃ j, x.getD j 0 = v ∨ v = 0 := by
      obtain ⟨j, hj⟩ := List.getElem_of_mem hv
      exact ⟨j, Or.inl (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj.1]; simp [hj.2])⟩
    obtain ⟨j, hj | hj⟩ := this
    · rw [← hj]; exact wordMax_getD_le x j
    · omega
  exact lt_of_le_of_lt h1 (bexp_gt_M _ _)

theorem Bx_gt_K (p : KP) (fmt : Fmt) (x : List ℕ) : Kx p fmt x < Bx p fmt x := bexp_gt_K _ _

/-! ## The read phase -/

theorem read_phase (fmt : Fmt) {x : List ℕ} {A Bi : ℕ} (hx : x ≠ []) (hA : x.length ≤ A)
    (hxB : ∀ v ∈ x, v < Bi) (hL : x.length + 1 < Bi) (hfmt : fmtLen fmt x = x.length) {σ : IEnv}
    (hinp : σ.inp = x) (hha : σ.arrs "HA" = arrOf A (fun _ => 0)) :
    ∃ σ', Run Bi fmt.loadCom σ σ' (52 * x.length + 60) ∧ Read x A σ' ∧
      (∀ y, y ∉ ["v", "M", "i", "tot"] → σ'.vars y = σ.vars y) ∧
      (∀ a, a ≠ "HA" → σ'.arrs a = σ.arrs a) ∧ σ'.out = σ.out := by
  cases fmt with
  | graphK =>
    have hlen : x.getD 0 0 * x.getD 0 0 + 2 = x.length := hfmt
    obtain ⟨σ', hr, hq⟩ := (loadK_spec hx hA hxB hL hlen).run (σ := σ) ⟨hinp, hha⟩
    refine ⟨σ', hr.mono (by omega), hq, ?_, ?_, ?_⟩
    · intro y hy; exact hr.frame_var y (by simp [loadK, hdrCom, rdLoop, rdOne, Com.wvars] at hy ⊢; tauto)
    · intro a ha; exact hr.frame_arr a (by simp [loadK, hdrCom, rdLoop, rdOne, Com.warrs]; exact ha)
    · exact hr.out_eq (by simp [loadK, hdrCom, rdLoop, rdOne, Com.NoWrite])
  | graphKLD =>
    have hlen : x.getD 0 0 * x.getD 0 0 + 4 + 3 * x.getD (x.getD 0 0 * x.getD 0 0 + 3) 0 = x.length := by
      have e : 1 + x.getD 0 0 * x.getD 0 0 + 2 = x.getD 0 0 * x.getD 0 0 + 3 := by omega
      have hfmt' : 1 + x.getD 0 0 * x.getD 0 0 + 2 + 1 + 3 * x.getD (1 + x.getD 0 0 * x.getD 0 0 + 2) 0
          = x.length := hfmt
      rw [e] at hfmt'
      omega
    obtain ⟨σ', hr, hq⟩ := (loadKLD_spec hx hA hxB hL hlen).run (σ := σ) ⟨hinp, hha⟩
    refine ⟨σ', hr.mono (by omega), hq, ?_, ?_, ?_⟩
    · intro y hy; exact hr.frame_var y (by simp [loadKLD, hdrCom, rdLoop, rdOne, bump, Com.wvars] at hy ⊢; tauto)
    · intro a ha; exact hr.frame_arr a (by simp [loadKLD, hdrCom, rdLoop, rdOne, bump, Com.warrs]; exact ha)
    · exact hr.out_eq (by simp [loadKLD, hdrCom, rdLoop, rdOne, bump, Com.NoWrite])

theorem idx_lt (fmt : Fmt) (x : List ℕ) (hfmt : fmtLen fmt x = x.length) :
    x.getD 0 0 * x.getD 0 0 + fmt.off < x.length := by
  cases fmt with
  | graphK =>
    have : x.getD 0 0 * x.getD 0 0 + 2 = x.length := hfmt
    show x.getD 0 0 * x.getD 0 0 + 1 < x.length
    omega
  | graphKLD =>
    have hh : 1 + x.getD 0 0 * x.getD 0 0 + 2 + 1 + 3 * x.getD (1 + x.getD 0 0 * x.getD 0 0 + 2) 0 = x.length :=
      hfmt
    show x.getD 0 0 * x.getD 0 0 + 2 < x.length
    omega

theorem two_le_len (fmt : Fmt) (x : List ℕ) (hfmt : fmtLen fmt x = x.length) : 2 ≤ x.length := by
  cases fmt with
  | graphK =>
    have : x.getD 0 0 * x.getD 0 0 + 2 = x.length := hfmt
    omega
  | graphKLD =>
    have hh : 1 + x.getD 0 0 * x.getD 0 0 + 2 + 1 + 3 * x.getD (1 + x.getD 0 0 * x.getD 0 0 + 2) 0 = x.length :=
      hfmt
    omega

/-! ## Cost and word arithmetic (isolated) -/

theorem cost_total_le (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x y : List ℕ)
    (hy : y.length ≤ Kx p fmt x) :
    (52 * x.length + 60) + ((kE p).size + 40) + (12 + (16 * x.length + 6)) + 12 +
      (3 * progLen Δ N main + 1) + (3 * progLen Δ N main + 1) + (3 * N + 1) +
      124 * (3 * Kx p fmt x + 4) + (16 * y.length + 12) ≤ Cimp Δ N main p fmt x := by
  unfold Cimp kappa kS
  set kk := progLen Δ N main + N + wordMax (opasL Δ N main) + wordMax (ftL Δ N) + p.c0 + p.c1 + p.c2 +
    (kE p).size + 1 with hkk
  set K := Kx p fmt x with hK
  set n := x.length with hn
  have h1 : 1000 * K ≤ 1000 * kk * K := Nat.mul_le_mul_right _ (by omega)
  have h2 : 1000 * n ≤ 1000 * kk * n := Nat.mul_le_mul_right _ (by omega)
  have e : 1000 * kk * (K + n + 1) = 1000 * kk * K + 1000 * kk * n + 1000 * kk := by ring
  rw [e]
  omega

end Lax689794Proofs.Fun.Load

end

/-! ### `Lax689794Proofs.Fun.VMSolveRun` -/

section

/-!
# `solve_run` — the whole program on one input

From the initial environment `initEnv (fun _ => Wx + 1) x` the command `solveCom` runs, within `Cimp`, with every value
below `Bimp`, to an environment whose output tape is `y`, provided the functional run `Runs Δ (Bx x) main [toVal x] (toVal y) (Kx x)`
exists and `|y| ≤ Kx x`.
-/

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram ToVal

theorem getD_of_ge (x : List ℕ) {j : ℕ} (h : x.length ≤ j) : x.getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem noWrite_dispatchFrom : ∀ (f k : ℕ), (dispatchFrom k f).NoWrite := by
  intro f
  induction f with
  | zero =>
    intro k
    simp only [dispatchFrom]
    unfold blkOp
    split <;> simp [bHalt, bLit, bVar, bBin, bLt, bEq, bCons, bFst, bSnd, bIsNat, bJz, bJmp, bSlide, bCall, bRet,
      incPc, incSp, decSp, Com.NoWrite]
  | succ f ih =>
    intro k
    simp only [dispatchFrom, Com.NoWrite]
    refine ⟨?_, ih (k + 1)⟩
    unfold blkOp
    split <;> simp [bHalt, bLit, bVar, bBin, bLt, bEq, bCons, bFst, bSnd, bIsNat, bJz, bJmp, bSlide, bCall, bRet,
      incPc, incSp, decSp, Com.NoWrite]

theorem noWrite_vmLoop : vmLoop.NoWrite := by
  unfold vmLoop bBody bFetch bDispatch
  simp only [Com.NoWrite]
  exact ⟨⟨trivial, trivial⟩, noWrite_dispatchFrom 16 0⟩

theorem solve_run (Δ : ℕ → Option Tm) {N : ℕ} (hN : ∀ f, N ≤ f → Δ f = none) (main : ℕ) (fmt : Fmt) (p : KP)
    (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2) {x y : List ℕ} (hfmt : fmtLen fmt x = x.length)
    (hruns : Runs Δ (Bx p fmt x) main [toVal x] (toVal y) (Kx p fmt x)) (hy : y.length ≤ Kx p fmt x) :
    ∃ σ', Run (Bimp Δ N main p fmt x) (solveCom Δ N main fmt p)
      (initEnv (fun _ => Wx Δ N main p fmt x + 1) x) σ' (Cimp Δ N main p fmt x) ∧ σ'.out = y := by
  -- numeric facts, front-loaded
  have hn2 : 2 ≤ x.length := two_le_len fmt x hfmt
  have hx : x ≠ [] := by intro h; rw [h] at hn2; simp at hn2
  have hBv2 : 2 ≤ Bx p fmt x := bexp_ge_two _ _
  have hKB : Kx p fmt x < Bx p fmt x := Bx_gt_K p fmt x
  have hxBv : ∀ v ∈ x, v < Bx p fmt x := entry_lt_Bx p fmt x
  have hBiEq : Bimp Δ N main p fmt x = 2 * Bx p fmt x + 4 * (Kx p fmt x + x.length + 8) + kappa Δ N main p := rfl
  have hWEq : Wx Δ N main p fmt x = (Bx p fmt x + x.length + 1) + progLen Δ N main + Bx p fmt x + 3 * Kx p fmt x + 3 := rfl
  have hkS : progLen Δ N main + N + wordMax (opasL Δ N main) + wordMax (ftL Δ N) + p.c0 + p.c1 + p.c2 + (kE p).size + 1
      = kS Δ N main p := rfl
  have hκ : kappa Δ N main p = 1000 * kS Δ N main p := rfl
  have hκpl : progLen Δ N main < kappa Δ N main p := by omega
  have hκN : N < kappa Δ N main p := by omega
  have hκo : wordMax (opasL Δ N main) < kappa Δ N main p := by omega
  have hκf : wordMax (ftL Δ N) < kappa Δ N main p := by omega
  have hκc1 : p.c1 < kappa Δ N main p := by omega
  have hκc2 : p.c2 < kappa Δ N main p := by omega
  have hκ16 : 16 < kappa Δ N main p := by omega
  have hNp := N_le_progLen Δ N main
  have hCost := cost_total_le Δ N main p fmt x y hy
  set n := x.length with hn
  set Bv := Bx p fmt x with hBv
  set Kv := Kx p fmt x with hKv
  set κ := kappa Δ N main p with hκdef
  set Bi := Bimp Δ N main p fmt x with hBidef
  set W := Wx Δ N main p fmt x with hWdef
  set A := W + 1 with hAdef
  set σ0 : IEnv := initEnv (fun _ => A) x with hσ0
  have hAn : n ≤ A := by omega
  have hxB : ∀ v ∈ x, v < Bi := fun v hv => by have := hxBv v hv; omega
  have hL : n + 1 < Bi := by omega
  have hσ0inp : σ0.inp = x := rfl
  have hσ0arr : ∀ a, σ0.arrs a = List.replicate A 0 := fun a => rfl
  have hσ0out : σ0.out = [] := rfl
  -- phase 1: read
  obtain ⟨σ1, hr1, hread, hv1, ha1, ho1⟩ := read_phase fmt (Bi := Bi) hx hAn hxB hL hfmt (σ := σ0) hσ0inp
    (by rw [hσ0arr]; exact replicate_eq_arrOf _ _)
  have hi1 : σ1.vars "i" = n := hread.2
  have hha1 : σ1.arrs "HA" = arrOf A (fun j => x.getD j 0) := by
    rw [hread.1.1.ha, hi1]
    exact arrOf_congr (fun j _ => by
      by_cases hj : j < n
      · simp [hj]
      · rw [if_neg hj, getD_of_ge x (show x.length ≤ j by omega)])
  have hM1 : σ1.vars "M" = wordMax x := by
    have := hread.1.1.hM
    rw [hi1, hn, List.take_length] at this
    exact this
  -- phase 2: K, B
  have hidx : x.getD 0 0 * x.getD 0 0 + fmt.off < n := idx_lt fmt x hfmt
  have r2 := setKB_run (x := x) (A := A) (Bi := Bi) (off := fmt.off) p h0 h1 h2 hAn hxB hidx
    (by omega) (by omega) (show Kx p fmt x < Bi by omega) (show Bx p fmt x < Bi by omega) hi1 hha1 hM1
  set σ2 := afterKB x fmt.off p σ1 with hσ2
  have hσ2len : σ2.vars "len" = n := by simp [hσ2, afterKB]; rfl
  have hσ2B : σ2.vars "B" = Bv := by simp [hσ2, afterKB]; rfl
  have hσ2a : ∀ a, σ2.arrs a = σ1.arrs a := fun a => rfl
  have hσ2o : σ2.out = σ1.out := rfl
  have hσ2v : ∀ y, y ≠ "len" → y ≠ "kw" → y ≠ "K" → y ≠ "B" → σ2.vars y = σ1.vars y := by
    intro y a b c d; simp [hσ2, afterKB, a, b, c, d]
  -- phase 3: HB
  obtain ⟨σ3, hr3, hq3⟩ := (hbCom_spec (A := A) (Bv := Bv) (n := n) (Bi := Bi) hAn (by omega) (by omega)
    (by omega)).run (σ := σ2) ⟨hσ2len, hσ2B, by rw [hσ2a, ha1 "HB" (by decide), hσ0arr "HB"]; exact replicate_eq_arrOf _ _⟩
  have hv3 : ∀ y, y ≠ "tot" → y ≠ "i" → σ3.vars y = σ2.vars y := fun y a b =>
    hr3.frame_var y (by simp [hbCom, hbLoop, hbBody, bump, Com.wvars, a, b])
  have ha3 : ∀ a, a ≠ "HB" → σ3.arrs a = σ2.arrs a := fun a ha =>
    hr3.frame_arr a (by simp [hbCom, hbLoop, hbBody, Com.warrs, ha])
  have ho3 : σ3.out = σ2.out := hr3.out_eq (by simp [hbCom, hbLoop, hbBody, bump, Com.NoWrite])
  have hB3 : σ3.vars "B" = Bv := hq3.1.2.2.1
  have hlen3 : σ3.vars "len" = n := hq3.2.2
  have hi3 : σ3.vars "i" = n - 1 := hq3.2.1
  have hHB3 : σ3.arrs "HB" = arrOf A (fun j => if j < n - 1 then Bv + j + 1 else 0) := by
    have := hq3.1.2.2.2; rw [hi3] at this; exact this
  -- phase 4: scalars
  have hSTK3 : σ3.arrs "STK" = List.replicate A 0 := by
    rw [ha3 _ (by decide), hσ2a, ha1 _ (by decide), hσ0arr]
  have hr4 := setup_run (Bi := Bi) (n := n) (Bv := Bv) (by omega) (σ := σ3) hlen3 hB3 (by omega) (by omega)
    (by rw [hSTK3]; simp; omega)
  set σ4 := afterSetup n Bv σ3 with hσ4
  have hz : ∀ a, a ≠ "HA" → a ≠ "HB" → a ≠ "STK" → σ4.arrs a = List.replicate A 0 := by
    intro a a1 a2 a3'
    simp only [hσ4, afterSetup, arrs_setArr, arrs_setVar, a3', if_false]
    rw [ha3 a a2, hσ2a, ha1 a a1, hσ0arr]
  have hv4 : ∀ y, y ≠ "sp" → y ≠ "hp" → y ≠ "run" → σ4.vars y = σ3.vars y := by
    intro y a b c; simp [hσ4, afterSetup, a, b, c]
  -- phases 5-7: the code arrays
  have hopsB : ∀ v ∈ opsL Δ N main, v < Bi := fun v hv => by have := opsL_lt Δ N main v hv; omega
  have hopasB : ∀ v ∈ opasL Δ N main, v < Bi := fun v hv => by have := le_wordMax_of_mem hv; omega
  have hftB : ∀ v ∈ ftL Δ N, v < Bi := fun v hv => by have := le_wordMax_of_mem hv; omega
  have hlo : (opsL Δ N main).length = progLen Δ N main := opsL_length Δ N main
  have hla : (opasL Δ N main).length = progLen Δ N main := opasL_length Δ N main
  have hlf : (ftL Δ N).length = N := ftL_length Δ N
  obtain ⟨σ5, hr5, ha5, hv5, hi5, ho5, hb5⟩ := storeSeq_run0 (Bi := Bi) "OP" (opsL Δ N main) σ4 A
    (hz "OP" (by decide) (by decide) (by decide)) (by omega) hopsB (by omega)
  obtain ⟨σ6, hr6, ha6, hv6, hi6, ho6, hb6⟩ := storeSeq_run0 (Bi := Bi) "OA" (opasL Δ N main) σ5 A
    (by rw [hb5 _ (by decide)]; exact hz "OA" (by decide) (by decide) (by decide)) (by omega) hopasB (by omega)
  obtain ⟨σ7, hr7, ha7, hv7, hi7, ho7, hb7⟩ := storeSeq_run0 (Bi := Bi) "FT" (ftL Δ N) σ6 A
    (by rw [hb6 _ (by decide), hb5 _ (by decide)]; exact hz "FT" (by decide) (by decide) (by decide)) (by omega) hftB
    (by omega)
  have hv47 : σ7.vars = σ4.vars := by rw [hv7, hv6, hv5]
  have hLoaded : Loaded Δ N main x Bv A σ7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv47, hv4 _ (by decide) (by decide) (by decide), hv3 _ (by decide) (by decide),
        hσ2v _ (by decide) (by decide) (by decide) (by decide), hv1 _ (by decide)]; rfl
    · rw [hv47]; simp [hσ4, afterSetup]
    · rw [hv47, hv4 _ (by decide) (by decide) (by decide), hv3 _ (by decide) (by decide),
        hσ2v _ (by decide) (by decide) (by decide) (by decide), hv1 _ (by decide)]; rfl
    · rw [hv47]; simp [hσ4, afterSetup]; rfl
    · rw [hv47, hv4 _ (by decide) (by decide) (by decide), hB3]
    · rw [hv47]; simp [hσ4, afterSetup]
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide)]
      simp only [hσ4, afterSetup, arrs_setArr, arrs_setVar]
      rw [if_neg (by decide), ha3 _ (by decide), hσ2a, hha1]
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide)]
      simp only [hσ4, afterSetup, arrs_setArr, arrs_setVar]
      rw [if_neg (by decide), hHB3]
      exact arrOf_congr (fun j _ => by unfold hbF; split_ifs <;> first | rfl | (exfalso; omega))
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide)]
      simp only [hσ4, afterSetup, arrs_setArr, arrs_setVar]
      rw [if_true, hSTK3, replicate_eq_arrOf, set_arrOf]
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide), hz "RETPC" (by decide) (by decide) (by decide)]
      simp
    · rw [hb7 _ (by decide), hb6 _ (by decide), hb5 _ (by decide), hz "RETH" (by decide) (by decide) (by decide)]
      simp
    · rw [hb7 _ (by decide), hb6 _ (by decide)]; exact ha5
    · rw [hb7 _ (by decide)]; exact ha6
    · exact ha7
  -- the VM run
  have hWeq' : W = (Bv + n + 1) + (mkProgF Δ N main 1 Bv).len + Bv + 3 * Kv + 3 := hWEq
  have hAbs7 : Abs ⟨0, [Bv] ++ [], [], heapOf x Bv⟩ σ7 := abs_of_loaded hLoaded hAn (by omega) hx
  have hCst7 : Cst (mkProgF Δ N main 1 Bv) ((Bv + n + 1) + (mkProgF Δ N main 1 Bv).len + Bv + 3 * Kv + 3) Bi σ7 := by
    rw [← hWeq']
    exact cst_of_loaded hLoaded (W := W) rfl (by omega) (by omega) (by omega)
  have hrep : RepL Bv (heapOf x Bv) [Bv] [toVal x] := RepL.cons (rep_input (by omega) hxBv hx) RepL.nil
  have hbd : St.Bd (Bv + n + 1) ⟨0, [Bv] ++ [], [], heapOf x Bv⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 0 ≤ _; omega
    · simp
    · intro w hw; simp at hw; omega
    · simp
    · intro q hq; simp at hq
    · show (heapOf x Bv).length ≤ Bv + n + 1
      rw [heapOf_length]; omega
    · intro q hq
      simp only [heapOf, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      have := getD_lt (B := Bv) (x := x) (by omega) hxBv j
      unfold hbF
      constructor
      · omega
      · split_ifs <;> omega
  obtain ⟨w, H', σ8, hr8, hA8, hC8, hrun8, hext, hrep8, hlen8⟩ := vm_ram_correctF Δ hN hBv2 (main := main)
    (xs := [toVal x]) (y := toVal y) (c := Kv) hruns hrep hbd hAbs7 hCst7 hLoaded.run
  rw [heapOf_length] at hlen8
  have hrep8' : Rep Bv H' w (listVal y) := by rw [← toVal_list]; exact hrep8
  have hstk8 : (σ8.arrs "STK")[0]? = some w := by
    have := hA8.result.2
    simpa using this
  obtain ⟨σ9, hr9, ho9⟩ := wrCom_run (Bi := Bi) (B := Bv) (w := w) (H := H') (l := y) (σ := σ8) (by omega)
    (by omega) hrep8' hstk8 hC8.tb hA8.ha hA8.hb
  refine ⟨σ9, ?_, ?_⟩
  · exact ((hr1.seq (r2.seq (hr3.seq (hr4.seq (hr5.seq (hr6.seq (hr7.seq (hr8.seq hr9)))))))).mono
      (by have := hCost; omega))
  · rw [ho9]
    have e8 : σ8.out = σ7.out := hr8.out_eq noWrite_vmLoop
    have e4 : σ4.out = σ3.out := rfl
    rw [e8, ho7, ho6, ho5, e4, ho3, hσ2o, ho1]
    simp [σ0, initEnv]

end Lax689794Proofs.Fun.Load

end

/-! ### `Lax689794Proofs.Fun.VMSolve` -/

section

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram ToVal

open Lax808846Proofs.Transfer

theorem solve_solves (Δ : ℕ → Option Tm) {N : ℕ} (hN : ∀ f, N ≤ f → Δ f = none) (main : ℕ) (fmt : Fmt) (p : KP)
    (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2) {D : Set (List ℕ)} {f : List ℕ → List ℕ}
    (hfmt : ∀ x ∈ D, fmtLen fmt x = x.length)
    (hruns : ∀ x ∈ D, Runs Δ (Bx p fmt x) main [toVal x] (toVal (f x)) (Kx p fmt x))
    (hlen : ∀ x ∈ D, (f x).length ≤ Kx p fmt x) :
    Solves solveLayout (solveCom Δ N main fmt p) D f (Bimp Δ N main p fmt) (Cimp Δ N main p fmt) where
  ok := ok_solveCom Δ N main fmt p
  inp := by
    intro x hx v hv
    have := entry_lt_Bx p fmt x v hv
    unfold Bimp; omega
  run := by
    intro x hx
    obtain ⟨σ', hr, ho⟩ := solve_run Δ hN main fmt p h0 h1 h2 (hfmt x hx) (hruns x hx) (hlen x hx)
    exact ⟨_, σ', hr, ho⟩

end Lax689794Proofs.Fun.Load

end

/-! ### `Lax689794Proofs.Fun.VMSolveGuard` -/

section

/-!
# `fits_of_guard` — the word-length guard of the concept implies `Layout.FitsWords`

The concept's guard is `∀ v ∈ x, c · 2^(c e³) · (|x| + v + 1)^c ≤ 2^W`.  For the layout `Ly` (its span is
`temps + 2 + #scalars + #arrays · B`) and `Bfun c' e x = c' · 2^(c' e³) · (|x| + maxEntry x + 1)^c'` the fitting condition
`1 < B`, `B ≤ 2^W`, `span B ≤ 2^W` follows once `c ≥ (temps + 2 + #scalars + #arrays) · c'`.
-/

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram

/-- The IMP+ value bound of the concept-level statements (`c'`, exponent parameter `e`). -/
def Bfun (c' e : ℕ) (x : List ℕ) : ℕ := c' * 2 ^ (c' * e ^ 3) * (x.length + maxEntry x + 1) ^ c'

theorem maxEntry_mem : ∀ {x : List ℕ}, x ≠ [] → maxEntry x ∈ x := by
  intro x
  induction x with
  | nil => intro h; exact absurd rfl h
  | cons a l ih =>
    intro _
    by_cases hl : l = []
    · subst hl; simp [maxEntry]
    · have := ih hl
      simp only [maxEntry, List.foldr_cons] at this ⊢
      rcases max_choice a (l.foldr max 0) with h | h
      · rw [h]; simp
      · rw [h]; exact List.mem_cons_of_mem _ this

theorem fits_of_guard {Ly : Layout} {c' c W e : ℕ} {x : List ℕ} (hx : x ≠ []) (hc' : 1 ≤ c')
    (hc : (Ly.temps + 2 + Ly.scalars.length + Ly.arrays.length) * c' ≤ c)
    (hg : ∀ v ∈ x, c * 2 ^ (c * e ^ 3) * (x.length + v + 1) ^ c ≤ 2 ^ W) :
    Ly.FitsWords (Bfun c' e x) W := by
  have hg' := hg _ (maxEntry_mem hx)
  set m := Ly.temps + 2 + Ly.scalars.length + Ly.arrays.length with hm
  set X := x.length + maxEntry x + 1 with hX
  have hxl : 1 ≤ x.length := List.length_pos_iff.mpr hx
  have hX2 : 2 ≤ X := by omega
  have hm1 : 1 ≤ m := by omega
  have hc'c : c' ≤ c := by nlinarith
  have hp1 : 2 ^ (c' * e ^ 3) ≤ 2 ^ (c * e ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc'c)
  have hp2 : X ^ c' ≤ X ^ c := Nat.pow_le_pow_right (by omega) hc'c
  have hB1 : 1 ≤ 2 ^ (c' * e ^ 3) := Nat.one_le_two_pow
  have hXB : X ≤ X ^ c' := Nat.le_self_pow (by omega) X
  set B := Bfun c' e x with hB
  have hBdef : B = c' * 2 ^ (c' * e ^ 3) * X ^ c' := rfl
  have hB2 : 2 ≤ B := by
    rw [hBdef]
    have : 1 * 1 * 2 ≤ c' * 2 ^ (c' * e ^ 3) * X ^ c' :=
      Nat.mul_le_mul (Nat.mul_le_mul hc' hB1) (le_trans hX2 hXB)
    omega
  have hmB : m * B ≤ 2 ^ W := by
    calc m * B = (m * c') * 2 ^ (c' * e ^ 3) * X ^ c' := by rw [hBdef]; ring
      _ ≤ c * 2 ^ (c * e ^ 3) * X ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul hc hp1) hp2
      _ ≤ 2 ^ W := hg'
  refine ⟨by omega, ?_, ?_⟩
  · calc B ≤ 1 * B := by omega
      _ ≤ m * B := Nat.mul_le_mul_right _ hm1
      _ ≤ 2 ^ W := hmB
  · have : Ly.span B ≤ m * B := by
      unfold Layout.span
      have : Ly.temps + 2 + Ly.scalars.length ≤ (Ly.temps + 2 + Ly.scalars.length) * B := by
        nlinarith
      have e : m * B = (Ly.temps + 2 + Ly.scalars.length) * B + Ly.arrays.length * B := by rw [hm]; ring
      omega
    omega

theorem fitsWords_mono {Ly : Layout} {B B' W : ℕ} (h : Ly.FitsWords B W) (hle : B' ≤ B) (h1 : 1 < B') :
    Ly.FitsWords B' W := by
  refine ⟨h1, le_trans hle h.bound, le_trans ?_ h.span⟩
  unfold Layout.span
  have := Nat.mul_le_mul_left Ly.arrays.length hle
  omega

theorem bimp_arith (S A1 A2 Z2 K n κ κZ : ℕ) (hS : S ≤ A1) (hK : K ≤ A2) (hn : n ≤ Z2) (h1 : 1 ≤ Z2)
    (hκ : κ ≤ κZ) : 2 * (S + 1) + 4 * (K + n + 8) + κ ≤ 2 * A1 + 4 * A2 + 38 * Z2 + κZ := by omega

/-- The constant `c'` for which the IMP+ value bound of `compile_solves` is below `Bfun c'`. -/
def cB (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : ℕ :=
  2 * (1 + p.c0 * p.c2 ^ p.c3) ^ 2 + 4 * (p.c0 * p.c2 ^ p.c3) + 38 + kappa Δ N main p + 2 * p.c1 + 2 * p.c3 + 2

theorem cB_pos (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) : 1 ≤ cB Δ N main p := by unfold cB; omega

/-- **The IMP+ value bound of `compile_solves` is dominated by the concept's `Bfun`** (with `e = kw`). -/
theorem Bimp_le_Bfun (Δ : ℕ → Option Tm) (N main : ℕ) (p : KP) (fmt : Fmt) (x : List ℕ) (h0 : 1 ≤ p.c0)
    (h2 : 1 ≤ p.c2) (hn : 1 ≤ x.length) :
    Bimp Δ N main p fmt x ≤ Bfun (cB Δ N main p) (fmt.kw x) x := by
  set n := x.length with hn'
  set M := maxEntry x with hM
  set X := n + M + 1 with hX
  set e := fmt.kw x with he
  set u := p.c0 * p.c2 ^ p.c3 with hu
  set Q := 2 ^ (p.c1 * e ^ 3) with hQ
  set Z := Q * X ^ (p.c3 + 1) with hZ
  set κ := kappa Δ N main p with hκ
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by omega
  have hXM : M + 2 ≤ X := by omega
  have hZX : X ≤ Z := by
    calc X ≤ X ^ (p.c3 + 1) := Nat.le_self_pow (by omega) X
      _ = 1 * X ^ (p.c3 + 1) := by ring
      _ ≤ Q * X ^ (p.c3 + 1) := Nat.mul_le_mul_right _ hQ1
  have hR : (n + p.c2) ^ p.c3 ≤ p.c2 ^ p.c3 * X ^ p.c3 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le M]) _
  have hK : Kx p fmt x = p.c0 * Q * (n + p.c2) ^ p.c3 := rfl
  have hKu : Kx p fmt x ≤ u * Z := by
    rw [hK]
    calc p.c0 * Q * (n + p.c2) ^ p.c3 ≤ p.c0 * Q * (p.c2 ^ p.c3 * X ^ p.c3) := Nat.mul_le_mul_left _ hR
      _ = u * (Q * X ^ p.c3) := by rw [hu]; ring
      _ ≤ u * (Q * X ^ (p.c3 + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hMK : M + Kx p fmt x + 2 ≤ (1 + u) * Z := by
    have : (1 + u) * Z = Z + u * Z := by ring
    omega
  have hsq : (M + Kx p fmt x + 2) ^ 2 ≤ (1 + u) ^ 2 * Z ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hMK 2
  have hZ1 : 1 ≤ Z := le_trans hX1 hZX
  have hZ2 : Z ≤ Z ^ 2 := by
    calc Z = Z * 1 := by ring
      _ ≤ Z * Z := Nat.mul_le_mul_left _ hZ1
      _ = Z ^ 2 := by ring
  have h3 : n ≤ Z ^ 2 := by omega
  have h4 : 1 ≤ Z ^ 2 := le_trans hZ1 hZ2
  have h5 : Kx p fmt x ≤ u * Z ^ 2 := le_trans hKu (Nat.mul_le_mul_left _ hZ2)
  have h6 : κ ≤ κ * Z ^ 2 := by
    calc κ = κ * 1 := by ring
      _ ≤ κ * Z ^ 2 := Nat.mul_le_mul_left _ h4
  have h7 : Bimp Δ N main p fmt x ≤ (2 * (1 + u) ^ 2 + 4 * u + 38 + κ) * Z ^ 2 := by
    unfold Bimp Bx bexp
    rw [← hM]
    have e : (2 * (1 + u) ^ 2 + 4 * u + 38 + κ) * Z ^ 2 =
        2 * ((1 + u) ^ 2 * Z ^ 2) + 4 * (u * Z ^ 2) + 38 * Z ^ 2 + κ * Z ^ 2 := by ring
    rw [e]
    exact bimp_arith _ _ _ _ _ _ _ _ hsq h5 h3 h4 h6
  have h8 : (2 * (1 + u) ^ 2 + 4 * u + 38 + κ) * Z ^ 2 ≤ Bfun (cB Δ N main p) e x := by
    unfold Bfun
    have hcBe : cB Δ N main p = 2 * (1 + u) ^ 2 + 4 * u + 38 + κ + 2 * p.c1 + 2 * p.c3 + 2 := rfl
    have hcB : 2 * (1 + u) ^ 2 + 4 * u + 38 + κ ≤ cB Δ N main p := by omega
    have hZe : Z ^ 2 = 2 ^ (2 * p.c1 * e ^ 3) * X ^ (2 * p.c3 + 2) := by
      rw [hZ, hQ, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    have hp1 : 2 ^ (2 * p.c1 * e ^ 3) ≤ 2 ^ (cB Δ N main p * e ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have hp2 : X ^ (2 * p.c3 + 2) ≤ X ^ (cB Δ N main p) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hZe]
    calc (2 * (1 + u) ^ 2 + 4 * u + 38 + κ) * (2 ^ (2 * p.c1 * e ^ 3) * X ^ (2 * p.c3 + 2))
        ≤ cB Δ N main p * (2 ^ (cB Δ N main p * e ^ 3) * X ^ (cB Δ N main p)) :=
          Nat.mul_le_mul hcB (Nat.mul_le_mul hp1 hp2)
      _ = cB Δ N main p * 2 ^ (cB Δ N main p * e ^ 3) * X ^ (cB Δ N main p) := by ring
  exact le_trans h7 h8

end Lax689794Proofs.Fun.Load

end

end SourceModule87

-- Lax689794Proofs.Fun.Final
section SourceModule88

/-! ### `Lax689794Proofs.Fun.E6bFinal` -/

/-! ### `Lax689794Proofs.Fun.E6bAssembly` -/

/-!
# the worked assembly with E1 + E2 + E3 + E4 + E5 + E6b — `extract` in the union table

`asm6Tbl = e1Tbl ∪ e2Tbl 152 ∪ e3Tbl ∪ e4Tbl ∪ e5Tbl ∪ e6bTbl` (ids `128 … 157`, `160 … 182`, `256 … 332`, `384 … 396`,
`448 … 535`, `704 … 710`), `asm6Δ = layerΔ Lib.Δ 128 asm6Tbl`.

**How the assembler references the table.**  It needs, for its own table `T` (e.g. the union that also contains E6a's
`640 … 703`), the four inclusions `E3.asmTbl ⊑ T`, `E4.e4Tbl ⊑ T`, `E5Tbl.e5Tbl ⊑ T`, `E6b.e6bTbl ⊑ T`; then
`Ext6.of_tbl … : Ext6 (layerΔ Lib.Δ 128 T)` and every theorem of `E6bFinal` (`embeds_extract`, `E_extract`,
`extractFirst_runs`) applies to `Δ' := layerΔ Lib.Δ 128 T`.  The entry points are `fExtractUn = 709` (packed argument) and
`fExtract = 704`, `fExtractFirst = 710`.
-/

/-! ### `Lax689794Proofs.Fun.E6aDefs` -/

/-!
# the table `e6aTbl` (ids `640 … 703`) — `compress`, `niceOf`, `NT.addEverywhere`, `NT.encode` as F-functions

The functions use only the library (`Lib.Δ`); `e6aΔ = layerΔ Lib.Δ 128 e6aTbl` and every theorem is stated for an arbitrary
`Δ'` with `e6aΔ ⊑ Δ'`.

| id | function | arguments |
|---|---|---|
| 640 `fFlatKids` | `flatKids` | `[X, L]` |
| 641 `fCompress` | `compress` | `[t]` |
| 642 `fCompressC` | `compress` (`map` callee) | `[ctx, t]` |
| 643 `fBagNT` | `NT.bag` | `[nt]` |
| 644 `fIntroMany` | `introMany` | `[l, t]` |
| 645 `fForgetMany` | `forgetMany` | `[l, t]` |
| 646 `fConv` | `conv` | `[X, t]` |
| 647 `fConvNice` | `conv X (niceOf k)` (`map` callee) | `[X, k]` |
| 648 `fJoinFold` | `ts.foldl NT.join t` | `[ts, t]` |
| 649 `fNiceOf` | `niceOf` | `[t]` |
| 650 `fAddEv` | `NT.addEverywhere` | `[v, nt]` |
| 651 `fAddEvP` | `NT.addEverywhere` (tuple argument) | `[(v, nt)]` |
| 652 `fRecs` | `NT.recs` | `[b, nt]` |
| 653 `fTriple` | `[r.1, r.2.1, r.2.2]` (`flatMap` callee) | `[ctx, r]` |
| 654 `fEncode` | `NT.encode` | `[nt]` |
-/

/-! ### `Lax689794Proofs.Fun.E6aCompress` -/

/-!
# `compress` (with `flatKids`)

* `flatKids_runs` : cost `100 (s+1) · sz L` for `sz X ≤ s`;
* `compress_runs` : cost `200 (s+1)² · wt t` (`wt t = 2 size t − 1`) for `sz t ≤ s`;
* `embeds_compress` : `Embeds … fCompress … compress (400 (sz t + sz (compress t) + 1)³)`.
-/

/-! ## sizes -/

/-! ## the potential `wt t = 2 · size t − 1` -/

/-! ## `flatKids` -/

/-! ### `Lax689794Proofs.Fun.E6aNice` -/

/-!
# the building blocks of `niceOf` — `NT.bag`, `introMany`, `forgetMany`, `conv`, the join fold
-/

/-! ### `Lax689794Proofs.Fun.E6aEnc` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

namespace Lax689794Proofs.Fun

namespace E6a

open ToVal Lax689794Proofs.Chars Lax689794Proofs.Trees Lib1

theorem recs_length : ∀ (nt : NT) (b : ℕ), (NT.recs b nt).length = nt.size
  | .leaf, b => by simp [NT.recs, NT.size]
  | .intro v c, b => by simp [NT.recs, NT.size, recs_length c b]
  | .forget v c, b => by simp [NT.recs, NT.size, recs_length c b]
  | .join x y, b => by
    simp [NT.recs, NT.size, recs_length x, recs_length y]; omega

end E6a

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.E6aTop` -/

/-!
# `Embeds` for `niceOf`
-/

/-! ### `Lax689794Proofs.Fun.E6aTbl` -/

/-!
# the assembly interface and a worked union table E1 + E2 + E3 + E5 + E6a

**How the assembler references the table.**  `E6a.e6aTbl : ℕ → Option Tm` (ids `640 … 654`, all `≥ 128`).  Let `T` be the
assembled table (`layerΔ Lib.Δ 128 T` the assembled Δ).  If `E6a.e6aTbl ⊑ T` then `E6a.e6aΔ ⊑ layerΔ Lib.Δ 128 T`
(`ext_asm`) and every theorem of E6a (stated for an arbitrary `Δ'` with `hΔ : e6aΔ ⊑ Δ'`) applies to `Δ' := layerΔ Lib.Δ 128 T`.
Disjointness with another table is `e6aTbl_range` (`640 ≤ f < 655`).  The E6a functions call **only** the library
(no E1–E5 function), so no `Ext5/ExtJ/ExtIP`-style hypotheses are needed.

The worked example is `asm6Tbl = asm5Tbl ∪ e6aTbl` (`asm5Tbl` of `E5Inst` = E1 ∪ E2 ∪ E3 ∪ E5).
-/

/-! ### `Lax689794Proofs.Fun.A1Defs` -/

/-!
# the top-level table `a1Tbl` (ids `768 … 799`) and the final union table

| id | function | arguments |
|---|---|---|
| 768 `fImproveC` | `improveC (adjOfWord x) k nt` (an `Option NT`) | `[x, k, nt]` |
| 769 `fLoop` | `loopC (adjOfWord x) k j m t` for `j + m = n` (the round loop; `m = n - j` is decided by `j = n`) | `[x, k, n, j, t]` |
| 770 `fMain` | `outWord x` | `[x]` |

`finalTbl = (E1–E6b) ∪ e6aTbl ∪ a1Tbl`, `finalΔ = layerΔ Lib.Δ 128 finalTbl`.
-/

/-! ## the union table -/

/-! ### `Lax689794Proofs.Fun.A1Imp` -/

/-!
# `improveC` as an F-function

`improveC adj k nt = (extractFirst adj k nt).map (niceOf ∘ compress)` and the run of `fImproveC` on the input
`(x, k, nt)`; cost `cIC M k` for every `M ≥ |x|, sz nt, mx nt`.

Preconditions: `ExtOk x k nt` (Good, width `k + 1`, `adjOfWord x` symmetric on a set containing the vertices of `nt`).
-/

/-! ### `Lax689794Proofs.Fun.A1Loop` -/

/-!
# the round loop

`loopC adj k j m t` runs the `m` rounds `j, j+1, …, j+m-1` from the nice tree `t` (of `range j`);
`decomposeC adj k (j + m) = loopC adj k j m t` when `decomposeC adj k j = some t`.

`loop_runs`: for `j + m = n` the F-function `fLoop` evaluates `[x, k, n, j, t]` to `loopC …`
within `m · cRound M k + 10` steps.  The per-round preconditions come from the math layer:
* `addEverywhere_isNiceTD` (round `j`: `range j ↦ range (j+1)`, width `k ↦ k+1`, needs `j ∉ range j`);
* `good_of_isNiceTD`, `IsNiceTD.2.2` (Width) ⇒ `ntOk`; `symmOn` on `range n` and `under = range (j+1) ⊆ range n` ⇒ `ExtOk`;
* `size_addEverywhere_le`, `sz_nt_le_size`, the invariant `size ≤ (j+2)²` (`improveC_correct`) ⇒ `sz a ≤ M`;
* `mx_nt_le_of_wf` (`Wf` from `IsNiceTD`, vertices `< n`) ⇒ `mx a ≤ n + 3`.
-/

/-! ## the math side -/

/-! ## the run -/

/-! ### `Lax689794Proofs.Fun.A2Stmt` -/

/-!
# The shared statement between the assembly A1 and the concept statements A2/A3

`DecompRun` is what the top-level functional program must deliver (A1 proves it); the two concept statements
`niceDecomposition_computable` and `improveDecomposition` are derived from it through the compiler
(`Load.compile_computes`) by A2 and A3 without looking at the program.
-/

/-! ### `Lax689794Proofs.Fun.A1Main` -/

section

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000

/-!
# the entry `fMain`

`fMain [x] = outWord x` : read `n = x[0]`, `k = x[n²+1]`, run the `n` rounds from the empty tree, print `1 :: encode t` or `[0]`.
The correctness of the output (`outWord`) is *by definition* the value of `decomposeC` (the math layer proves that this
is a nice decomposition); this file only proves that the machine computes that value.
-/

namespace Lax689794Proofs.Fun

namespace A1

open ToVal Lax689794Proofs.Seq Lax689794Proofs.Chars Lax689794Proofs.Trees Lax689794Proofs.Trees.NT CT

open E4 (adjOfWord nOfWord ntOk)

theorem flat3_length : ∀ l : List (ℕ × ℕ × ℕ), (l.flatMap (fun r : ℕ × ℕ × ℕ => [r.1, r.2.1, r.2.2])).length
    = 3 * l.length := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp; ring

theorem encode_length (t : NT) : (NT.encode t).length = 3 * t.size + 1 := by
  unfold NT.encode
  simp only [List.length_cons, flat3_length, E6a.recs_length]

end A1

end Lax689794Proofs.Fun

end

/-! ### `Lax689794Proofs.Fun.A1Arith` -/

/-!
# the arithmetic of the total cost

All constants are treated symbolically: `C = 2^E` with `E` an arbitrary natural `≥ 829723`; nothing is ever evaluated.

* `cIC_le`    : `cIC M k ≤ 2^33 · (M+2)^62 · 2^(103680 (k+2)^3)`;
* `cMain_le`  : for `M = 8 (|x|+1)²`, `|x| = n² + 2`: `cMain n |x| M k + 3 ≤ K x` with `K x = C · 2^(C k³) · (|x|+1)^C`.
-/

/-! ### `Lax689794Proofs.Fun.A1Final` -/

/-!
# `decompose_run : A2.DecompRun`

The table `finalΔ` (ids `< 800`, `A1Defs`), the entry `fMain = 770` and `C = 2^E` (`E` an abstract natural `≥ 829723`).
For `x = g ++ [k]` with `g` the word of a graph on `Fin n`: `|x| = n² + 2`, `x[0] = n`, `x[n²+1] = k`, the adjacency read
off the word is the graph's (symmetric on `range n`), and `main_runs` (A1Main) with `M = 8 (|x|+1)²`, `Mv = maxEntry x + 3`
gives the run within `cMain`, which `cMain_le` (A1Arith) bounds by `K x - 3`.
-/

/-! ## the admissible inputs -/

/-! ## the theorem -/

/-! ### `Lax689794Proofs.Fun.A2Corr` -/

section

/-!
# correctness and arithmetic for `niceDecomposition_computable`

* `outWord_correct`  : the output word of the exact algorithm (`decomposeC`) on `g ++ [k]` is `[0]` when the graph has no tree
  decomposition of width `k` and `1 :: D` with `NiceDecomposition G k D` otherwise (`Wrap/ImproveC.decomposeC_words_final`);
* `kw_graphK`, `fmtLen_graphK` : the format facts about `x = g ++ [k]`;
* `guard_mono`, `time_arith` : the constant chase between the compiler's guard/time (`c₀`, `κ`) and the concept's (`c`).
-/

namespace Lax689794Proofs.Fun.A2

open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794.GraphWords ToVal

section format

variable {n : ℕ} {G : SimpleGraph (Fin n)} {g : List ℕ}

theorem head_getD (henc : EncodesGraph g G) (k : ℕ) : (g ++ [k]).getD 0 0 = n := by
  have h0 : 0 < g.length := by rw [henc.length_eq]; omega
  rw [List.getD_append _ _ _ _ h0]
  exact henc.head_eq

theorem getD_g (henc : EncodesGraph g G) (k i : ℕ) (hi : i < 1 + n * n) : (g ++ [k]).getD i 0 = g.getD i 0 := by
  apply List.getD_append
  rw [henc.length_eq]; exact hi

theorem kw_graphK (henc : EncodesGraph g G) (k : ℕ) : Fmt.graphK.kw (g ++ [k]) = k := by
  unfold Fmt.kw
  rw [head_getD henc k]
  have : (g ++ [k]).getD (n * n + Fmt.graphK.off) 0 = k := by
    show (g ++ [k]).getD (n * n + 1) 0 = k
    rw [List.getD_append_right _ _ _ _ (by rw [henc.length_eq]; omega)]
    rw [henc.length_eq]
    have : n * n + 1 - (1 + n * n) = 0 := by omega
    rw [this]; rfl
  exact this

theorem fmtLen_graphK (henc : EncodesGraph g G) (k : ℕ) : fmtLen Fmt.graphK (g ++ [k]) = (g ++ [k]).length := by
  show nOfWord (g ++ [k]) * nOfWord (g ++ [k]) + 2 = _
  have : nOfWord (g ++ [k]) = n := head_getD henc k
  rw [this, List.length_append, henc.length_eq]
  simp; omega

theorem mem_D2 (henc : EncodesGraph g G) (k : ℕ) : g ++ [k] ∈ D2 := ⟨n, G, g, k, rfl, henc⟩

open Classical in
theorem hadj_of_encodes (henc : EncodesGraph g G) (k : ℕ) :
    ∀ u v : Fin n, E4.adjOfWord (g ++ [k]) u.val v.val = true ↔ G.Adj u v ∨ G.Adj v u := by
  intro u v
  have hu := u.isLt
  have hv := v.isLt
  have hlt : 1 + u.val * n + v.val < 1 + n * n := by
    have : u.val * n + v.val < n * n := by
      have h1 : u.val * n + n ≤ n * n := by nlinarith
      omega
    omega
  have hn : E4.nOfWord (g ++ [k]) = n := head_getD henc k
  have e := henc.adj_eq u v
  have e2 : (g ++ [k]).getD (1 + u.val * n + v.val) 0 = if G.Adj u v then 1 else 0 := by
    rw [getD_g henc k _ hlt]; exact e
  simp only [E4.adjOfWord, hn, decide_eq_true_eq]
  rw [e2]
  constructor
  · rintro ⟨-, -, h⟩
    by_cases hA : G.Adj u v
    · exact Or.inl hA
    · simp [hA] at h
  · rintro (h | h)
    · exact ⟨hu, hv, by simp [h]⟩
    · exact ⟨hu, hv, by simp [h.symm]⟩

/-- **Correctness of the output word.** -/
theorem outWord_correct (henc : EncodesGraph g G) (k : ℕ) :
    (outWord (g ++ [k]) = [0] ∧ ¬ Lax228581.Treewidth.HasTreewidthAtMost G k) ∨
      ∃ D, outWord (g ++ [k]) = 1 :: D ∧ NiceDecomposition G k D := by
  have hadj := hadj_of_encodes henc k
  obtain ⟨h1, h2⟩ := Lax689794Proofs.Chars.decomposeC_words_final G (E4.adjOfWord (g ++ [k])) hadj k
  unfold outWord
  rw [kw_graphK henc k, head_getD henc k]
  cases hd : Lax689794Proofs.Chars.decomposeC (E4.adjOfWord (g ++ [k])) k n with
  | none =>
    left
    exact ⟨rfl, h1.1 hd⟩
  | some t =>
    right
    exact ⟨t.encode, rfl, h2 t hd⟩

end format

section arith

/-- the compiler's guard follows from the concept's when `c₀ ≤ c`. -/
theorem guard_mono {c₀ c e Y W : ℕ} (hc : c₀ ≤ c) (hY : 1 ≤ Y)
    (h : c * 2 ^ (c * e ^ 3) * Y ^ c ≤ 2 ^ W) : c₀ * 2 ^ (c₀ * e ^ 3) * Y ^ c₀ ≤ 2 ^ W := by
  refine le_trans ?_ h
  exact Nat.mul_le_mul (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc)))
    (Nat.pow_le_pow_right hY hc)

/-- the compiler's time bound `10 κ (K + |x| + 1) + 1` is below the concept's, `K = C₀ · 2^(C₁ e³) · X^C₃`. -/
theorem time_arith {κ C₀ C₁ C₃ e X X' c : ℕ} (hX : 1 ≤ X) (hXX : X ≤ X') (h3 : 1 ≤ C₃) (h1 : C₁ ≤ c) (h3c : C₃ ≤ c)
    (hc : 10 * κ * (C₀ + 1) + 1 ≤ c) :
    10 * κ * (C₀ * 2 ^ (C₁ * e ^ 3) * X ^ C₃ + X) + 1 ≤ c * 2 ^ (c * e ^ 3) * X' ^ c := by
  set S := 2 ^ (C₁ * e ^ 3) * X ^ C₃ with hS
  have hXS : X ≤ S := by
    have h1' : 1 ≤ 2 ^ (C₁ * e ^ 3) := Nat.one_le_two_pow
    calc X ≤ X ^ C₃ := Nat.le_self_pow (by omega) X
      _ = 1 * X ^ C₃ := by ring
      _ ≤ S := Nat.mul_le_mul_right _ h1'
  have hS1 : 1 ≤ S := le_trans hX hXS
  have e1 : C₀ * 2 ^ (C₁ * e ^ 3) * X ^ C₃ = C₀ * S := by rw [hS]; ring
  rw [e1]
  have e2 : 10 * κ * (C₀ * S + X) + 1 ≤ (10 * κ * (C₀ + 1) + 1) * S := by
    have : 10 * κ * (C₀ * S + X) ≤ 10 * κ * ((C₀ + 1) * S) := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith
  have e3 : S ≤ 2 ^ (c * e ^ 3) * X' ^ c :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ h1))
      (le_trans (Nat.pow_le_pow_left hXX _) (Nat.pow_le_pow_right (by omega) h3c))
  calc 10 * κ * (C₀ * S + X) + 1 ≤ (10 * κ * (C₀ + 1) + 1) * S := e2
    _ ≤ c * S := Nat.mul_le_mul_right _ hc
    _ ≤ c * (2 ^ (c * e ^ 3) * X' ^ c) := Nat.mul_le_mul_left _ e3
    _ = c * 2 ^ (c * e ^ 3) * X' ^ c := by ring

end arith

end Lax689794Proofs.Fun.A2

end

/-! ### `Lax689794Proofs.Fun.A3Defs` -/

/-!
# the statement `ImproveRun` (the analogue of `A2.DecompRun` for the improvement stage)

The input word of `improveDecomposition` is `x = g ++ [k, l] ++ D` (`g = n :: n²` entries, `D = d :: 3d` entries); it is read off
`x` by the header `n = x[0]`: `k = x[n²+1]`, `l = x[n²+2]`, `D = drop (n²+3) x`.

* `outWord1 x` = `1 :: D` when `l ≤ k` (the decomposition already has width `≤ k`), else `outWord (g ++ [k])`;
* `D1`  : the structurally admissible inputs (a graph word, `k`, `l`, and a word `D` whose length is `1 + 3 · D[0]`);
* `pC1 C` : the cost parameters of the top-level run, `K x = (C + 100) · 2^(C·l³) · (|x|+1)^C`, `l` = the parameter entry.
-/

/-! ### `Lax689794Proofs.Fun.A3Disp` -/

/-!
# the dispatcher term

The table `Δ` delivered by `DecompRun` is abstract (it need not contain the library), so the dispatcher brings its own `take`, `drop`
at fresh ids (`tk`, `dr`), copies of `Lib1.takeTm/dropTm` with the recursive id replaced.

`dispTm tk dr mn` (environment `[x]`):

    n := x[0];  m := n·n + 1;  r := drop m x   (= k :: l :: D);
    if k < l then mn (take (m+1) x) else 1 :: D          (D = tail (tail r))
-/

/-! ### `Lax689794Proofs.Fun.A3Facts` -/

/-!
# the words `x = g ++ [k, l] ++ D`, the output word, and the numeric facts

`facts_*` read `n, k, l, D, g ++ [k]` off `x`; `outWord1_eq` evaluates `outWord1`; `maxEntry_*` and the `Kx`-monotonicity lemmas
compare the two runs (`Bx (pC C) graphK y` of the exact algorithm against `Bx (pC1 C) graphKLD x` of the dispatcher).
-/

/-! ### maximal entries -/

/-! ### `Lax689794Proofs.Fun.A3Run` -/

/-!
# `improveRun_of` — the dispatcher over the exact algorithm's table

`extΔ Δ N main` adds three functions at the fresh ids `N` (dispatcher), `N + 1` (take), `N + 2` (drop) to the table of `DecompRun`
(ids `< N`), and `improveRun_of h : ImproveRun` runs the dispatcher: for `l ≤ k` it answers `1 :: D`, otherwise it calls the
old `main` on the prefix `g ++ [k]` (`take (n² + 2) x`), weakened to the larger tag bound `Bx (pC1 C) graphKLD x`.
-/

/-! ### `Lax689794Proofs.Fun.A2Main` -/

/-!
# `niceDecomposition_computable` from `DecompRun`

`niceDecomposition_computable_of h` is the exact statement of the concept axiom
`Lax689794.Bodlaender.niceDecomposition_computable`, proved from the functional run `h : DecompRun` through the compiler
(`Load.compile_computes`): the program is the compiled one, the constant `c` dominates the compiler's constant `c₀` and
`10 κ (C + 1) + 1`, and the set of admissible inputs handed to the compiler is the singleton `{g ++ [k]}` (the concept's guard
is per input, the compiler's is per set).
-/

/-! ### `Lax689794Proofs.Fun.A3Main` -/

/-!
# `improveDecomposition` from `DecompRun`

* `NiceDecomposition.mono_width` : a nice decomposition of width `l ≤ k` is one of width `k`;
* `improveDecomposition_of h` : the exact statement of the concept axiom `Lax689794.BodlaenderKloks.improveDecomposition`, from
  `improveRun_of h` (the dispatcher) through the compiler `Load.compile_computes` with the format `graphKLD` (parameter entry `l`).

-/

/-! ### `Lax689794Proofs.Fun.Final` -/

/-!
# The two concept statements, proved

`niceDecomposition_computable` (Bodlaender–Kloks, a nice tree decomposition of width at most `k` in time
`c·2^(c·k³)·(|g|+2)^c`) and `improveDecomposition` (Bodlaender–Kloks' improvement step, in time
`c·2^(c·ℓ³)·(|input|+2)^c`), from the exact algorithm.

The algorithm is the vertex-by-vertex wrapper `decomposeC` around Bodlaender–Kloks' dynamic programming over
characteristics of partial decompositions (typical sequences, normal form, introduce/forget/join, extraction of a decomposition
from a table entry).  Its correctness is `Wrap/ImproveC` and `Chars/*`; its running time is obtained by running the
Lean functions themselves on a verified virtual machine for a first-order functional fragment (`Fun/*`), compiled to a word RAM
program by the archive's verified pipeline; the cost analysis is in `Fun/E*` and `Fun/A1*`, the concept-level transfer in `Fun/A2*`, `Fun/A3*`.
-/

end SourceModule88

-- Solutions.CourcelleRAMHeader
section SourceModule89

namespace MetricMSO.Archive

open Lax808846.Ram

def sequential : Instr → Bool
  | .inputLength _ | .inputLoad _ _ => false
  | _ => true

def shiftLabel : Instr → Instr
  | .jump l => .jump (l+2)
  | .jzero a l => .jzero a (l+2)
  | .jeof l => .jeof (l+2)
  | i => i

/-- Read the extra length word and clear the scratch cell before entering the relocated code. -/
def skipHeader (p : Program) : Program := .read 0 :: .set 0 0 :: p.map shiftLabel

private def relocate (header : ℕ) (s : State) : State :=
  { s with pc := s.pc+2, input := header :: s.input }

private theorem shift_effect (i : Instr) (hi : sequential i = true) (w h : ℕ) (s : State) :
    (shiftLabel i).effect w (relocate h s) = (i.effect w s).map (relocate h) := by
  cases i <;> simp only [sequential,Bool.false_eq_true] at hi <;> try contradiction
  all_goals first | rfl | skip
  all_goals simp only [shiftLabel,Instr.effect,relocate,Option.map_some,Option.map_map,Function.comp_def]
  all_goals first | rfl | split <;> rfl

private theorem shift_step (p : Program) (seq : ∀ i ∈ p, sequential i = true) (w h : ℕ) (s : State) :
    step w (skipHeader p) (relocate h s) = (step w p s).map (relocate h) := by
  simp only [step,skipHeader,relocate,List.getElem?_cons_succ,List.getElem?_map]
  cases e : p[s.pc]? with
  | none => rfl
  | some i => exact shift_effect i (seq i (List.mem_of_getElem? e)) w h s

private theorem shift_run (p : Program) (seq : ∀ i ∈ p, sequential i = true) (w h t : ℕ) (s : State) :
    run w (skipHeader p) t (relocate h s) = (run w p t s).map (relocate h) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [run,run,shift_step _ seq]
    cases e : step w p s with
    | none => rfl
    | some a => exact ih a

private theorem header_run (p : Program) (w h : ℕ) (xs : List ℕ) (t : ℕ) :
    run w (skipHeader p) (t+2) (initState (h::xs)) =
      run w (skipHeader p) t (relocate h (initState xs)) := by
  have mem : setCell w (setCell w (fun _ => 0) 0 h) 0 0 = fun _ => 0 := by
    funext a
    by_cases h0 : a=0 <;> simp [setCell,h0]
  simp only [run,step,skipHeader,initState,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.bind_some,Instr.effect,List.head?_cons,Option.map_some,List.tail_cons,mem,relocate]

private theorem terminal_shift (p : Program) (s : State) (h : ℕ) :
    terminalCost (skipHeader p) (relocate h s) = terminalCost p s := by
  simp [terminalCost,skipHeader,relocate]

/-- At every word width, a sequential program on an arbitrary raw word runs on a
length-prefixed input with exactly two additional word-RAM instructions. -/
theorem sequential_skip_header (p : Program) (hp : ∀ i ∈ p, sequential i = true)
    (w header : ℕ) (x y : List ℕ) (t : ℕ) (hr : RunsTo w p x y t) :
    RunsTo w (skipHeader p) (header::x) y (t+2) := by
  obtain ⟨n,s,hs,hh,ho,ht⟩ := hr
  refine ⟨n+2,relocate header s,?_,?_,ho,?_⟩
  · rw [header_run,shift_run _ hp,hs]; rfl
  · rw [shift_step _ hp,hh]; rfl
  · rw [ht,terminal_shift]; omega

end MetricMSO.Archive

end SourceModule89

-- Solutions.CourcelleSequentialCompiler
section SourceModule90

namespace MetricMSO.Archive

open Lax808846.Ram Lax808846Proofs.Imp Lax808846Proofs.Compile

private theorem binary_sequential (op : Bop) (d : ℕ) : (binCode op d).all sequential = true := by
  cases op <;> rfl

private theorem address_sequential (L : Layout) (a : String) (d : ℕ) :
    (L.idxCode a d).all sequential = true := rfl

private theorem expr_sequential (L : Layout) (e : Expr) (d : ℕ) :
    (compileExpr L e d).all sequential = true := by
  induction e generalizing d with
  | lit => rfl
  | var => rfl
  | get a i ih => simp [compileExpr,ih,address_sequential,sequential]
  | bin op e f ie jf => simp [compileExpr,ie,jf,binary_sequential]

private theorem commands_sequential (L : Layout) (c : Com) (a : ℕ) :
    (compile L c a).all sequential = true := by
  induction c generalizing a <;>
    simp_all only [compile,compileCond,expr_sequential,address_sequential,List.all_append,
      List.all_cons,List.all_nil,sequential,Bool.true_and,Bool.and_true]

/-- Every program emitted by the archive's verified imperative compiler is sequential,
including its compiled implementation of the tree-decomposition dynamic program. -/
theorem compiled_program_sequential (L : Layout) (c : Com) :
    ∀ i ∈ compileProgram L c, sequential i = true := by
  apply List.all_eq_true.mp
  simp [compileProgram,commands_sequential,sequential]

end MetricMSO.Archive

end SourceModule90

-- Solutions.CourcelleBodlaenderMachine
section SourceModule91

namespace Lax689794Proofs.Fun.Load

open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax689794Proofs.Fun.VM Lax689794Proofs.Fun.VM.Ram

open Lax808846.Ram Lax808846.RamComputes Lax689794Proofs.Fun.ToVal

theorem compile_computes_sequential (Δ : ℕ → Option Tm) {N : ℕ} (hN : ∀ f, N ≤ f → Δ f = none) (main : ℕ) (fmt : Fmt)
    (p : KP) (h0 : 1 ≤ p.c0) (h1 : 1 ≤ p.c1) (h2 : 1 ≤ p.c2) :
    ∃ (prog : Program) (c : ℕ), (∀ i ∈ prog, MetricMSO.Archive.sequential i = true) ∧ ∀ (D : Set (List ℕ)) (f : List ℕ → List ℕ),
      (∀ x ∈ D, fmtLen fmt x = x.length) →
      (∀ x ∈ D, Runs Δ (Bx p fmt x) main [Lax689794Proofs.Fun.ToVal.toVal x] (Lax689794Proofs.Fun.ToVal.toVal (f x)) (Kx p fmt x)) →
      (∀ x ∈ D, (f x).length ≤ Kx p fmt x) →
      ∀ w, (∀ x ∈ D, ∀ v ∈ x, c * 2 ^ (c * (fmt.kw x) ^ 3) * (x.length + v + 1) ^ c ≤ 2 ^ w) →
        ComputesInTime w prog D f (fun x => 10 * kappa Δ N main p * (Kx p fmt x + x.length + 1) + 1) := by
  refine ⟨compileProgram solveLayout (solveCom Δ N main fmt p),
    (solveLayout.temps + 2 + solveLayout.scalars.length + solveLayout.arrays.length) * cB Δ N main p,
    MetricMSO.Archive.compiled_program_sequential _ _, fun D f hfmt hruns hlen w hg => ?_⟩
  have hS := solve_solves Δ hN main fmt p h0 h1 h2 hfmt hruns hlen
  refine Lax808846Proofs.Transfer.computesInTime_of_solves hS (fun x hx => ?_) (fun x hx => ?_)
  · have hx0 : x ≠ [] := by
      intro h; have := two_le_len fmt x (hfmt x hx); rw [h] at this; simp at this
    have hfit := fits_of_guard (Ly := solveLayout) (c' := cB Δ N main p) (e := fmt.kw x) (W := w) hx0
      (cB_pos Δ N main p) le_rfl (hg x hx)
    refine fitsWords_mono hfit (Bimp_le_Bfun Δ N main p fmt x h0 h2 (List.length_pos_iff.mpr hx0)) ?_
    have : 2 ≤ Bx p fmt x := bexp_ge_two _ _
    unfold Bimp; omega
  · have : solveLayout.const = 10 := rfl
    rw [this]; unfold Cimp; rw [Nat.mul_assoc]

end Lax689794Proofs.Fun.Load

namespace Lax689794Proofs.Fun.A2

open Lax689794Proofs.Fun Lax689794Proofs.Fun.Load Lax689794.GraphWords ToVal Lax808846.Ram Lax808846.RamComputes

open Classical in
theorem canonical_decomposition_program :
    ∃ (prog : Program) (c : ℕ), (∀ i ∈ prog, MetricMSO.Archive.sequential i = true) ∧ ∀ (W k n : ℕ) (G : SimpleGraph (Fin n)) (g : List ℕ),
      EncodesGraph g G →
      (∀ v ∈ g ++ [k], c * 2 ^ (c * k ^ 3) * ((g ++ [k]).length + v + 1) ^ c ≤ 2 ^ W) →
      ∃ (out : List ℕ) (t : ℕ), t ≤ c * 2 ^ (c * k ^ 3) * (g.length + 2) ^ c ∧
        RunsTo W prog (g ++ [k]) out t ∧ out = outWord (g ++ [k]) ∧
        (out = [0] ∧ ¬ Lax228581.Treewidth.HasTreewidthAtMost G k ∨
          ∃ D, out = 1 :: D ∧ NiceDecomposition G k D) := by
  obtain ⟨Δ, N, main, C, hC, hN, hrun⟩ := A1.decompose_run
  obtain ⟨prog, c₀, hseq, H⟩ := compile_computes_sequential Δ hN main Fmt.graphK (pC C) hC hC (le_refl 1)
  refine ⟨prog, max c₀ (max C (10 * kappa Δ N main (pC C) * (C + 1) + 1)), hseq, ?_⟩
  intro W k n G g henc hg
  set c := max c₀ (max C (10 * kappa Δ N main (pC C) * (C + 1) + 1)) with hcdef
  have hc0 : c₀ ≤ c := le_max_left _ _
  have hcC : C ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hcK : 10 * kappa Δ N main (pC C) * (C + 1) + 1 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  set x := g ++ [k] with hx
  have hD2 : x ∈ D2 := mem_D2 henc k
  have hkw : Fmt.graphK.kw x = k := kw_graphK henc k
  have hlen : x.length = g.length + 1 := by rw [hx, List.length_append]; simp
  obtain ⟨hr, hl⟩ := hrun x hD2
  have hcomp := H {x} outWord (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact fmtLen_graphK henc k)
    (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hr)
    (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hl) W
    (fun y hy v hv => by
      rw [Set.mem_singleton_iff.1 hy] at hv ⊢
      rw [hkw]
      exact guard_mono hc0 (by omega) (hg v hv))
  obtain ⟨t, ht, hrt⟩ := hcomp x rfl
  refine ⟨outWord x, t, ?_, hrt, rfl, ?_⟩
  · refine le_trans ht ?_
    have hK : Kx (pC C) Fmt.graphK x = C * 2 ^ (C * k ^ 3) * (g.length + 2) ^ C := by
      unfold Kx
      rw [hkw]
      show C * 2 ^ (C * k ^ 3) * (x.length + 1) ^ C = _
      rw [hlen]
    have := time_arith (κ := kappa Δ N main (pC C)) (C₀ := C) (C₁ := C) (C₃ := C) (e := k) (X := g.length + 2)
      (X' := g.length + 2) (c := c) (by omega) le_rfl hC hcC hcC hcK
    show 10 * kappa Δ N main (pC C) * (Kx (pC C) Fmt.graphK x + x.length + 1) + 1 ≤ _
    rw [hK, hlen]
    have e : C * 2 ^ (C * k ^ 3) * (g.length + 2) ^ C + (g.length + 1) + 1
        = C * 2 ^ (C * k ^ 3) * (g.length + 2) ^ C + (g.length + 2) := by ring
    rw [e]
    exact this
  · exact outWord_correct henc k

end Lax689794Proofs.Fun.A2

end SourceModule91

-- Solutions.CourcelleDecompositionOutput
section SourceModule92

namespace MetricMSO.Archive

open Lax689794.GraphWords Lax689794Proofs.Trees Lax689794Proofs.Chars Lax689794Proofs.Fun

private theorem records_bound (t : NT) (a m : ℕ) (vertices : ∀ v ∈ t.mentioned, v ≤ m) :
    ∀ r ∈ NT.recs a t, r.1 ≤ 3 ∧ r.2.1 ≤ m ∧ r.2.2 ≤ a+t.size := by
  induction t generalizing a with
  | leaf => simp [NT.recs,NT.size]
  | intro v t ih | forget v t ih =>
    have hv := vertices v (by simp [NT.mentioned])
    have child := ih a (fun u hu => vertices u (by simp [NT.mentioned,hu]))
    intro r hr
    rcases List.mem_append.mp hr with hin|last
    · have h := child r hin
      simp only [NT.size]; omega
    · simp at last; subst r
      exact ⟨by dsimp; omega,hv,Nat.zero_le _⟩
  | join l r il ir =>
    have hl (v) (h : v ∈ l.mentioned) := vertices v (by simp [NT.mentioned,h])
    have hr (v) (h : v ∈ r.mentioned) := vertices v (by simp [NT.mentioned,h])
    have len := E6a.recs_length r a
    intro e he
    simp only [NT.recs,List.mem_append,List.mem_singleton] at he
    rcases he with (h|h)|last
    · have h := ir a hr e h
      simp only [NT.size]; omega
    · have h := il (a+(NT.recs a r).length) hl e h
      simp only [NT.size]; omega
    · subst e; simp [NT.size]; omega

private theorem code_bound (t : NT) (n : ℕ) (hv : ∀ v ∈ t.mentioned, v ≤ n) :
    ∀ u ∈ t.encode, u ≤ 3+n+t.size := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|tail
  · rw [E6a.recs_length]; omega
  · obtain ⟨r,hr,hh⟩ := List.mem_flatMap.mp tail
    obtain ⟨h1,h2,h3⟩ := records_bound t 0 n hv r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl|rfl <;> omega

/-- Canonical outputs contain only bounded vertex numbers, node numbers and record tags.
This supplies the output-word hypothesis of the independently formalized RAM simulator. -/
theorem decomposition_output_word_bound {n : ℕ} {G : SimpleGraph (Fin n)} {g : List ℕ}
    (h : EncodesGraph g G) (k : ℕ) :
    ∀ u ∈ A2.outWord (g ++ [k]), u ≤ 3+n+(n+2)^2 := by
  have adj := A2.hadj_of_encodes h k
  have facts := decomposeC_correct_final (E4.adjOfWord (g++[k])) (Finset.range n)
    (symmOn_of_encodes adj) k n (Finset.Subset.refl _)
  unfold A2.outWord
  rw [A2.kw_graphK h k,A2.head_getD h k]
  cases e : decomposeC (E4.adjOfWord (g++[k])) k n with
  | none => simp
  | some t =>
    obtain ⟨hd,sz⟩ := facts.2 t e
    have vertices (v : ℕ) (hh : v ∈ t.mentioned) : v ≤ n := by
      have vmem := mentioned_subset_under_of_wf t hd.1 hh
      rw [NT.under_eq_vs] at vmem
      change v ∈ t.toRT.verts at vmem
      rw [hd.2.1.verts_eq] at vmem
      exact (Finset.mem_range.mp vmem).le
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hm
    · omega
    · have b := code_bound t n vertices u hm
      rw [pow_two]; omega

theorem decomposition_output_length {n : ℕ} {G : SimpleGraph (Fin n)} {g : List ℕ}
    (h : EncodesGraph g G) (k : ℕ) : (A2.outWord (g ++ [k])).length ≤ 3*(n+2)^2+2 := by
  have adj := A2.hadj_of_encodes h k
  have facts := decomposeC_correct_final (E4.adjOfWord (g++[k])) (Finset.range n)
    (symmOn_of_encodes adj) k n (Finset.Subset.refl _)
  unfold A2.outWord
  rw [A2.kw_graphK h k,A2.head_getD h k]
  cases e : decomposeC (E4.adjOfWord (g++[k])) k n with
  | none => simp
  | some t =>
    have sz := (facts.2 t e).2
    simp only [List.length_cons,A1.encode_length,pow_two]
    omega

end MetricMSO.Archive

end SourceModule92

open Lax689794.GraphWords Lax808846.Ram Lax689794Proofs.Fun MetricMSO.Archive
theorem solution :
    ∃ (P : Program) (c : ℕ) (answer : List ℕ → List ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (g : List ℕ) (k : ℕ), EncodesGraph g G →
        let x := g ++ [k]
        let out := answer x
        out.length ≤ 3*(n+2)^2+2 ∧ (∀ v ∈ out, v ≤ 3+n+(n+2)^2) ∧
        ∀ W : ℕ, (∀ v ∈ x, c * 2^(c*k^3) * (x.length+v+1)^c ≤ 2^W) →
          ∃ t ≤ c * 2^(c*k^3) * (g.length+2)^c + 2,
            RunsTo W P (x.length::x) out t ∧
            (out = [0] ∧ ¬ Lax228581.Treewidth.HasTreewidthAtMost G k ∨
              ∃ D, out = 1::D ∧ NiceDecomposition G k D) := by
  obtain ⟨P,c,seq,run⟩ := A2.canonical_decomposition_program
  refine ⟨skipHeader P,c,A2.outWord,?_⟩
  intro n G g k enc
  refine ⟨decomposition_output_length enc k,decomposition_output_word_bound enc k,?_⟩
  intro W guard
  obtain ⟨o,t,time,steps,rfl,correct⟩ := run W k n G g enc guard
  exact ⟨t+2,Nat.add_le_add_right time 2,sequential_skip_header P seq _ _ _ _ _ steps,correct⟩

/-
Source attribution
The treewidth algorithm and its correctness proof are from yuvalyitz/treewidth-lax, commit b6743cf02087f552d8f023581f4718e68c42e444. The word-RAM semantics are from lax-archive/lax-submissions, commit 9394e531cc51cb67a0214bca3f9264dfe97ba5c7, word-ram/. The local streaming header and uniform output bounds extend these sources. Project-local proof tactics have been expanded into ordinary Lean proof steps.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
