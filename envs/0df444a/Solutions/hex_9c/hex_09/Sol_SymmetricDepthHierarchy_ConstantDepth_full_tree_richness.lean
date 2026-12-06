-- Prove2me | solution 1 for SymmetricDepthHierarchy.ConstantDepth.full_tree_richness
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T03:59:58.731026+00:00
-- url     : https://prove2.me/submissions/fdfbadbd-920f-4672-baaf-dfbf304e8139

import Mathlib
import Definitions.hex_38.hex_bd.Def_SymmetricDepthHierarchy_ConstantDepth_Pattern
import Definitions.hex_ef.hex_7d.Def_SymmetricDepthHierarchy_ConstantDepth_Richness

open scoped Classical

namespace SymmetricDepthHierarchy.ConstantDepth

namespace B12Proof

open SimpleGraph

/-- A subgraph that is the surjective homomorphic image of a connected graph is connected. -/
theorem subgraph_connected_of_surj {V W : Type} {G0 : SimpleGraph V} {G : SimpleGraph W}
    (H : G.Subgraph) (h : G0 →g H.coe) (hs : Function.Surjective h) (hc : G0.Connected) :
    H.Connected :=
  ⟨hc.map h hs⟩

/-- Richness transfers along injective homomorphisms. -/
theorem richConn_of_inj (k : ℕ) : ∀ (Δ : ℕ) {V W : Type} [Finite W] (G : SimpleGraph V)
    (G' : SimpleGraph W) (f : G →g G'), Function.Injective f →
    RichConn Δ k V G → RichConn Δ k W G'
  | 0, _, _, _, _, _, _, _, h => h.elim
  | 1, _, _, _, _, _, f, hf, h => by
    simp only [RichConn] at h ⊢
    exact h.trans (Nat.card_le_card_of_injective f hf)
  | Δ + 2, V, W, _, G, G', f, hf, h => by
    simp only [RichConn] at h ⊢
    obtain ⟨H, hconn, hdisj, hrich⟩ := h
    refine ⟨fun i => (H i).map f, ?_, ?_, ?_⟩
    · intro i
      let g : (H i).coe →g ((H i).map f).coe :=
        { toFun := fun x => ⟨f x, ⟨x, x.2, rfl⟩⟩
          map_rel' := fun {a b} hab => by
            show ((H i).map f).Adj (f a) (f b)
            rw [Subgraph.map_adj]
            exact ⟨a, b, hab, rfl, rfl⟩ }
      refine subgraph_connected_of_surj _ g ?_ (hconn i).coe
      rintro ⟨y, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · intro i j hij
      simp only [Subgraph.map_verts]
      exact (Set.disjoint_image_iff hf).mpr (hdisj hij)
    · intro i
      obtain ⟨c, hc⟩ := hrich i
      let g : (H i).coe →g ((H i).map f).coe :=
        { toFun := fun x => ⟨f x, ⟨x, x.2, rfl⟩⟩
          map_rel' := fun {a b} hab => by
            show ((H i).map f).Adj (f a) (f b)
            rw [Subgraph.map_adj]
            exact ⟨a, b, hab, rfl, rfl⟩ }
      have hg : Function.Injective g := by
        intro a b hab
        have : f a = f b := congrArg Subtype.val hab
        exact Subtype.ext (hf this)
      refine ⟨c.map g, ?_⟩
      have hmem : ∀ x : c.supp, g x.1 ∈ (c.map g).supp := by
        intro x
        rw [ConnectedComponent.mem_supp_iff]
        have e := (ConnectedComponent.mem_supp_iff c x.1).mp x.2
        calc _ = ConnectedComponent.map g ((H i).coe.connectedComponentMk x.1) :=
              (ConnectedComponent.map_mk _ _).symm
          _ = _ := congrArg _ e
      let h' : ((H i).coe.induce c.supp) →g (((H i).map f).coe.induce (c.map g).supp) :=
        { toFun := fun x => ⟨g x.1, hmem x⟩
          map_rel' := fun {a b} hab => by
            simp only [comap_adj, Function.Embedding.coe_subtype] at hab ⊢
            exact g.map_rel hab }
      have hh' : Function.Injective h' := by
        intro a b hab
        have : g a.1 = g b.1 := congrArg Subtype.val hab
        exact Subtype.ext (hg this)
      exact richConn_of_inj k (Δ + 1) _ _ h' hh' hc

/-! ### The full tree -/

/-- Vertices of the tree are determined by their words. -/
theorem tv_ext {Δ k : ℕ} {u v : TreeVertex Δ k} (h : u.2.toList = v.2.toList) : u = v := by
  obtain ⟨⟨j, hj⟩, ⟨L, hL⟩⟩ := u
  obtain ⟨⟨j', hj'⟩, ⟨L', hL'⟩⟩ := v
  simp only [List.Vector.toList_mk] at h
  subst h
  have : j = j' := hL.symm.trans hL'
  subst this
  rfl

def root (Δ k : ℕ) : TreeVertex Δ k := ⟨0, List.Vector.nil⟩

/-- Prepend the letter `i`. -/
def ext {Δ k : ℕ} (i : Fin k) (v : TreeVertex Δ k) : TreeVertex (Δ + 1) k :=
  ⟨⟨v.1.val + 1, by omega⟩, i ::ᵥ v.2⟩

theorem ext_toList {Δ k : ℕ} (i : Fin k) (v : TreeVertex Δ k) :
    (ext i v).2.toList = i :: v.2.toList := by
  simp [ext]

theorem ext_injective {Δ k : ℕ} (i : Fin k) : Function.Injective (ext (Δ := Δ) i) := by
  intro u v h
  apply tv_ext
  have := congrArg (fun x => x.2.toList) h
  simpa [ext_toList] using this

theorem ext_ne {Δ k : ℕ} {i i' : Fin k} (hii : i ≠ i') (u v : TreeVertex Δ k) :
    ext i u ≠ ext i' v := by
  intro h
  have := congrArg (fun x => x.2.toList) h
  simp only [ext_toList, List.cons.injEq] at this
  exact hii this.1

def extHom {Δ k : ℕ} (i : Fin k) : fullTree Δ k →g fullTree (Δ + 1) k where
  toFun := ext i
  map_rel' := fun {u v} huv => by
    simp only [fullTree, fromRel_adj] at huv ⊢
    refine ⟨fun h => huv.1 (ext_injective i h), ?_⟩
    rcases huv.2 with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, by simp [ext_toList, ha]⟩
    · exact Or.inr ⟨a, by simp [ext_toList, ha]⟩

/-- Every vertex is reachable from the root. -/
theorem reach_root' (Δ k : ℕ) (L : List (Fin k)) (hj : L.length < Δ + 1) :
    (fullTree Δ k).Reachable (root Δ k) ⟨⟨L.length, hj⟩, ⟨L, rfl⟩⟩ := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L a ih =>
    have hL : L.length < Δ + 1 := by simp at hj; omega
    refine (ih hL).trans (Adj.reachable ?_)
    simp only [fullTree, fromRel_adj]
    refine ⟨?_, Or.inl ⟨a, by simp⟩⟩
    intro h
    have := congrArg (fun x => x.2.toList) h
    simp at this

theorem reach_root (Δ k : ℕ) (v : TreeVertex Δ k) : (fullTree Δ k).Reachable (root Δ k) v := by
  have hv : v.2.toList.length < Δ + 1 := by
    rw [List.Vector.toList_length]; exact v.1.2
  have := reach_root' Δ k v.2.toList hv
  have e : (⟨⟨v.2.toList.length, hv⟩, ⟨v.2.toList, rfl⟩⟩ : TreeVertex Δ k) = v := tv_ext rfl
  rwa [e] at this

theorem fullTree_connected (Δ k : ℕ) : (fullTree Δ k).Connected :=
  have : Nonempty (TreeVertex Δ k) := ⟨root Δ k⟩
  Connected.mk fun u v => (reach_root Δ k u).symm.trans (reach_root Δ k v)

theorem richConn_tree (k : ℕ) : ∀ Δ : ℕ,
    RichConn (Δ + 1) k (TreeVertex (Δ + 1) (k + 1)) (fullTree (Δ + 1) (k + 1))
  | 0 => by
    simp only [RichConn, zero_add]
    have : Function.Injective (fun a : Fin (k + 1) => ext a (root 0 (k + 1))) :=
      fun a b h => by
        by_contra hab
        exact ext_ne hab _ _ h
    have := Nat.card_le_card_of_injective _ this
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact this
  | Δ + 1 => by
    have ih := richConn_tree k Δ
    simp only [RichConn]
    let T := fullTree (Δ + 1) (k + 1)
    let H : Fin (k + 1) → (fullTree (Δ + 2) (k + 1)).Subgraph := fun i => (⊤ : T.Subgraph).map (extHom i)
    have hmemH : ∀ i (v : TreeVertex (Δ + 1) (k + 1)), ext i v ∈ (H i).verts := fun i v =>
      ⟨v, trivial, rfl⟩
    let g : ∀ i, T →g (H i).coe := fun i =>
      { toFun := fun v => ⟨ext i v, hmemH i v⟩
        map_rel' := fun {a b} hab => by
          show (H i).Adj (ext i a) (ext i b)
          simp only [H, Subgraph.map_adj]
          exact ⟨a, b, hab, rfl, rfl⟩ }
    have hgs : ∀ i, Function.Surjective (g i) := by
      rintro i ⟨y, hy⟩
      simp only [H, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ, Set.mem_range] at hy
      obtain ⟨v, rfl⟩ := hy
      exact ⟨v, rfl⟩
    refine ⟨H, fun i => subgraph_connected_of_surj _ (g i) (hgs i) (fullTree_connected _ _), ?_, ?_⟩
    · intro i j hij
      simp only [H, Subgraph.map_verts, Subgraph.verts_top, Set.image_univ]
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      exact ext_ne hij u v hv.symm
    · intro i
      refine ⟨(H i).coe.connectedComponentMk (g i (root _ _)), ?_⟩
      have hmem : ∀ v, g i v ∈ ((H i).coe.connectedComponentMk (g i (root _ _))).supp := by
        intro v
        rw [ConnectedComponent.mem_supp_iff]
        exact ConnectedComponent.sound ((reach_root _ _ v).map (g i)).symm
      let f : T →g ((H i).coe.induce ((H i).coe.connectedComponentMk (g i (root _ _))).supp) :=
        { toFun := fun v => ⟨g i v, hmem v⟩
          map_rel' := fun {a b} hab => by
            simp only [comap_adj, Function.Embedding.coe_subtype]
            exact (g i).map_rel hab }
      have hf : Function.Injective f := by
        intro a b hab
        have : (g i a).1 = (g i b).1 := congrArg (fun x => x.1.1) hab
        exact ext_injective i this
      exact richConn_of_inj k (Δ + 1) _ _ f hf ih

theorem full_tree_richness (Δ k : ℕ) (hΔ : 1 ≤ Δ) (_hk : 1 ≤ k) :
    Rich Δ k (fullTree Δ (k + 1)) := by
  obtain ⟨Δ, rfl⟩ : ∃ Δ', Δ = Δ' + 1 := ⟨Δ - 1, by omega⟩
  refine ⟨(fullTree (Δ + 1) (k + 1)).connectedComponentMk (root _ _), ?_⟩
  have hmem : ∀ v, v ∈ ((fullTree (Δ + 1) (k + 1)).connectedComponentMk (root _ _)).supp := by
    intro v
    rw [ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (reach_root _ _ v).symm
  let f : fullTree (Δ + 1) (k + 1) →g (fullTree (Δ + 1) (k + 1)).induce
      ((fullTree (Δ + 1) (k + 1)).connectedComponentMk (root _ _)).supp :=
    { toFun := fun v => ⟨v, hmem v⟩
      map_rel' := fun {a b} hab => by
        simp only [comap_adj, Function.Embedding.coe_subtype]
        exact hab }
  have hf : Function.Injective f := fun a b h => congrArg Subtype.val h
  exact richConn_of_inj k (Δ + 1) _ _ f hf (richConn_tree k Δ)

end B12Proof

end SymmetricDepthHierarchy.ConstantDepth

open SymmetricDepthHierarchy.ConstantDepth in
theorem solution (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) :
    Rich Δ k (fullTree Δ (k + 1)) :=
  B12Proof.full_tree_richness Δ k hΔ hk

