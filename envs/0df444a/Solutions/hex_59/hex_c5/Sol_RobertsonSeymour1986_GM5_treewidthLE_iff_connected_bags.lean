-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.treewidthLE_iff_connected_bags
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:29:48.453426+00:00
-- url     : https://prove2.me/submissions/54489931-67db-40b4-9a88-008f0091f7eb

import Mathlib
import Definitions.hex_52.hex_94.Def_RobertsonSeymour1986_GM5_TreewidthLE

namespace RobertsonSeymour1986.GM5

open SimpleGraph

/-- The path and connected-bag versions of the running-intersection condition agree
on the same decomposition tree, with exactly the same bags. -/
theorem isTreeDecomposition_iff_connected_bags {V T : Type} [DecidableEq V]
    (G : SimpleGraph V) (tree : SimpleGraph T) (bag : T → Finset V) :
    IsTreeDecomposition G tree bag ↔ tree.IsTree ∧
      (∀ v, ∃ t, v ∈ bag t) ∧ (∀ x y, G.Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t) ∧
      ∀ v, (tree.induce {t | v ∈ bag t}).Connected := by
  classical
  constructor
  · rintro ⟨ht,hv,he,hpath⟩
    refine ⟨ht,hv,he,?_⟩
    intro v
    obtain ⟨u,hu⟩ := hv v
    letI : Nonempty {t : T | v ∈ bag t} := ⟨⟨u,hu⟩⟩
    constructor
    intro x y
    obtain ⟨p,hp⟩ := ht.connected.exists_isPath x.val y.val
    have inside : ∀ z ∈ p.support, z ∈ {t | v ∈ bag t} := fun z hz =>
      hpath x.val z y.val p hp hz (Finset.mem_inter.mpr ⟨x.property,y.property⟩)
    exact ⟨p.induce _ inside⟩
  · rintro ⟨ht,hv,he,hconn⟩
    refine ⟨ht,hv,he,?_⟩
    intro x z y p hp hz v hvxy
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hvxy
    let S : Set T := {t | v ∈ bag t}
    obtain ⟨q,hq⟩ := (hconn v).exists_isPath (⟨x,hx⟩ : S) (⟨y,hy⟩ : S)
    let emb := SimpleGraph.Embedding.induce (G := tree) S
    have hmap : (q.map emb.toHom).IsPath := hq.map emb.injective
    have eqpath : q.map emb.toHom = p :=
      congrArg Subtype.val (ht.isAcyclic.path_unique ⟨_,hmap⟩ ⟨p,hp⟩)
    erw [← eqpath,SimpleGraph.Walk.support_map] at hz
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hz
    exact ha ▸ a.property

/-- Width bounds transfer unchanged to a decomposition specified by connected occurrence sets. -/
theorem certified_treewidthLE_iff_connected_bags {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    TreewidthLE G k ↔ ∃ (T : Type) (_ : Fintype T) (tree : SimpleGraph T) (bag : T → Finset V),
      tree.IsTree ∧ (∀ v, ∃ t, v ∈ bag t) ∧
      (∀ x y, G.Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t) ∧
      (∀ v, (tree.induce {t | v ∈ bag t}).Connected) ∧ ∀ t, (bag t).card ≤ k+1 := by
  constructor
  · rintro ⟨T,ht,tr,b,decomp,width⟩
    obtain ⟨tree,hv,he,hc⟩ := (isTreeDecomposition_iff_connected_bags G tr b).mp decomp
    exact ⟨T,ht,tr,b,tree,hv,he,hc,width⟩
  · rintro ⟨T,ht,tr,b,tree,hv,he,hc,width⟩
    exact ⟨T,ht,tr,b,(isTreeDecomposition_iff_connected_bags G tr b).mpr ⟨tree,hv,he,hc⟩,width⟩

end RobertsonSeymour1986.GM5

open RobertsonSeymour1986.GM5


theorem solution {V : Type} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    TreewidthLE G k ↔ ∃ (T : Type) (_ : Fintype T) (tree : SimpleGraph T) (bag : T → Finset V),
      tree.IsTree ∧ (∀ v, ∃ t, v ∈ bag t) ∧
      (∀ x y, G.Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t) ∧
      (∀ v, (tree.induce {t | v ∈ bag t}).Connected) ∧ ∀ t, (bag t).card ≤ k+1 := by
  apply RobertsonSeymour1986.GM5.certified_treewidthLE_iff_connected_bags <;> assumption
