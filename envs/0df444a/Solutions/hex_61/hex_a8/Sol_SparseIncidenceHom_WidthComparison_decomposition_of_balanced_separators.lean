-- Prove2me | solution 1 for SparseIncidenceHom.WidthComparison.decomposition_of_balanced_separators
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:33:41.509807+00:00
-- url     : https://prove2.me/submissions/d3338953-0c81-44d4-b198-ffc9e51505ee

import Mathlib
import Definitions.hex_66.hex_43.Def_SparseIncidenceHom_WidthComparison_Separators

open Finset

noncomputable section

namespace SparseIncidenceHom.WidthComparison.DecLemma

open Classical

/-! ### Generic forest gluing (adapted from the CC0 Lanzinger formalization) -/

def forestGraph {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i)) :
    SimpleGraph (Sigma V) where
  Adj a b := ∃ h : a.1 = b.1, (G a.1).Adj a.2 (h.symm ▸ b.2)
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨h, hab⟩
    cases h
    exact ⟨rfl, hab.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, a⟩ ⟨h, ha⟩
    exact (G i).loopless.irrefl a ha⟩

def forestFiberIso {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i)) (i : I) :
    ((forestGraph G).induce {a | a.1 = i}) ≃g G i where
  toFun a := a.property ▸ a.val.2
  invFun a := ⟨⟨i, a⟩, rfl⟩
  left_inv := by rintro ⟨⟨j, a⟩, h⟩; cases h; rfl
  right_inv := by intro a; rfl
  map_rel_iff' := by
    rintro ⟨⟨j, a⟩, ha⟩ ⟨⟨k, b⟩, hb⟩
    cases ha
    cases hb
    change (G j).Adj a b ↔ ∃ h : j = j, (G j).Adj a (h.symm ▸ b)
    simp

theorem forest_acyclic {I : Type*} {V : I → Type*} (G : ∀ i, SimpleGraph (V i))
    (hG : ∀ i, (G i).IsAcyclic) : (forestGraph G).IsAcyclic := by
  have hsupp : ∀ {a b : Sigma V} (p : (forestGraph G).Walk a b),
      ∀ z ∈ p.support, z.1 = a.1 := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b c hab p ih =>
      intro z hz
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · rfl
      · exact (ih z hz).trans hab.choose.symm
  intro a p hp
  let q := p.induce {z : Sigma V | z.1 = a.1} (hsupp p)
  have hq : q.IsCycle := by
    apply (SimpleGraph.Walk.map_isCycle_iff_of_injective
      (f := (SimpleGraph.Embedding.induce {z : Sigma V | z.1 = a.1}).toHom)
      (by intro a b h; exact Subtype.ext h)).mp
    have heq : q.map (SimpleGraph.Embedding.induce {z : Sigma V | z.1 = a.1}).toHom = p :=
      SimpleGraph.Walk.map_induce p _
    rw [heq]
    exact hp
  exact hG a.1 _ (hq.map (f := (forestFiberIso G a.1).toHom)
    (forestFiberIso G a.1).injective)

theorem rooted_forest_tree {I : Type*} {V : I → Type*}
    (G : ∀ i, SimpleGraph (V i)) (hG : ∀ i, (G i).IsTree)
    (root : ∀ i, V i) (o : I) :
    ∃ F : SimpleGraph (Sigma V), F.IsTree ∧ forestGraph G ≤ F ∧
      ∀ i, i ≠ o → F.Adj ⟨o, root o⟩ ⟨i, root i⟩ := by
  let c : Sigma V := ⟨o, root o⟩
  let q : I → Sigma V := fun i => ⟨i, root i⟩
  let A := forestGraph G
  let M := A ⊔ ⨆ i, SimpleGraph.edge c (q i)
  have hedge (i : I) (hi : i ≠ o) : M.Adj c (q i) := by
    apply Or.inr
    rw [SimpleGraph.iSup_adj]
    refine ⟨i, (SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
    intro heq
    exact hi (congrArg Sigma.fst heq).symm
  have hinside (i : I) (a b : V i) : M.Reachable ⟨i, a⟩ ⟨i, b⟩ := by
    let f : G i →g A := {
      toFun := fun v => ⟨i, v⟩
      map_rel' := fun h => ⟨rfl, h⟩ }
    exact (((hG i).connected a b).map f).mono le_sup_left
  have htoc (a : Sigma V) : M.Reachable a c := by
    have hh := hinside a.1 a.2 (root a.1)
    by_cases hi : a.1 = o
    · cases a with
      | mk i v =>
        dsimp at hi
        subst i
        exact hh
    · exact hh.trans (hedge a.1 hi).symm.reachable
  letI : Nonempty (Sigma V) := ⟨c⟩
  have hM : M.Connected := ⟨fun a b => (htoc a).trans (htoc b).symm⟩
  obtain ⟨F, hAF, hFM, hF⟩ := hM.exists_isTree_le_of_le_of_isAcyclic
    (H := A) le_sup_left (forest_acyclic G (fun i => (hG i).isAcyclic))
  refine ⟨F, hF, hAF, ?_⟩
  intro i hi
  by_contra hn
  have hstay {a b : Sigma V} (ha : a.1 = i) (hab : F.Adj a b) : b.1 = i := by
    rcases hFM hab with hab' | hab'
    · obtain ⟨heq, _⟩ := hab'
      exact heq.symm.trans ha
    · rw [SimpleGraph.iSup_adj] at hab'
      obtain ⟨j, hj⟩ := hab'
      rcases ((SimpleGraph.edge_adj _ _ _ _).mp hj).1 with ⟨hac, hbq⟩ | ⟨haq, hbc⟩
      · exact (hi (ha.symm.trans (congrArg Sigma.fst hac))).elim
      · have hji : j = i := (congrArg Sigma.fst haq).symm.trans ha
        subst j
        have hh : F.Adj (q i) c := by simpa only [haq, hbc] using hab
        exact (hn hh.symm).elim
  have hpath {a b : Sigma V} (p : F.Walk a b) (ha : a.1 = i) : b.1 = i := by
    induction p with
    | nil => exact ha
    | cons hab p ih => exact ih (hstay ha hab)
  exact hi (hpath (hF.connected (q i) c).some rfl).symm

lemma unit_isTree : (⊥ : SimpleGraph Unit).IsTree :=
  ⟨⟨fun a b => by cases a; cases b; exact SimpleGraph.Reachable.refl _⟩,
    SimpleGraph.isAcyclic_bot⟩

lemma unit_preconnected (s : Set Unit) : ((⊥ : SimpleGraph Unit).induce s).Preconnected := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  cases a; cases b
  exact SimpleGraph.Reachable.refl _

lemma walk_of_induce' {W : Type} {G : SimpleGraph W} {S : Set W} :
    ∀ {a b : S} (q : (G.induce S).Walk a b), ∃ p : G.Walk a.1 b.1, ∀ u ∈ p.support, u ∈ S
  | _, _, .nil => ⟨.nil, by simp⟩
  | a, _, .cons (v := m) hadj q => by
      obtain ⟨p, hp⟩ := walk_of_induce' q
      have hadj' : G.Adj a.1 m.1 := hadj
      refine ⟨.cons hadj' p, fun u hu => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact a.2
      · exact hp u hu

/-! ### Rooted pieces and gluing -/

variable {V : Type} [Fintype V]

structure Piece (V : Type) where
  T : Type
  fin : Fintype T
  G : SimpleGraph T
  bag : T → Finset V
  root : T
  isTree : G.IsTree
  run : ∀ v, (G.induce {t | v ∈ bag t}).Preconnected

def leaf (W : Finset V) : Piece V where
  T := Unit
  fin := inferInstance
  G := ⊥
  bag := fun _ => W
  root := ()
  isTree := unit_isTree
  run := fun _ => unit_preconnected _

section Glue

variable {I : Type} [Fintype I] (P : I → Piece V) (B : Finset V)

def GFam : Option I → Type
  | none => Unit
  | some i => (P i).T

def GGraph : ∀ o, SimpleGraph (GFam P o)
  | none => (⊥ : SimpleGraph Unit)
  | some i => (P i).G

def GBag : ∀ o, GFam P o → Finset V
  | none => fun _ => B
  | some i => (P i).bag

def GRoot : ∀ o, GFam P o
  | none => ()
  | some i => (P i).root

def GFin : ∀ o, Fintype (GFam P o)
  | none => (inferInstance : Fintype Unit)
  | some i => (P i).fin

lemma GGraph_tree : ∀ o, (GGraph P o).IsTree
  | none => unit_isTree
  | some i => (P i).isTree

def GForest : SimpleGraph (Sigma (GFam P)) :=
  (rooted_forest_tree (GGraph P) (GGraph_tree P) (GRoot P) none).choose

lemma GForest_spec : (GForest P).IsTree ∧ forestGraph (GGraph P) ≤ GForest P ∧
    ∀ i, i ≠ none → (GForest P).Adj ⟨none, GRoot P none⟩ ⟨i, GRoot P i⟩ :=
  (rooted_forest_tree (GGraph P) (GGraph_tree P) (GRoot P) none).choose_spec

lemma glue_run
    (hlocal : ∀ i t, (P i).bag t ∩ B ⊆ (P i).bag (P i).root)
    (hoverlap : ∀ i j, i ≠ j → ∀ a c, (P i).bag a ∩ (P j).bag c ⊆ B) (v : V) :
    ((GForest P).induce {t : Sigma (GFam P) | v ∈ GBag P B t.1 t.2}).Preconnected := by
  obtain ⟨hF, hGF, hstar⟩ := GForest_spec P
  set F := GForest P
  have hwithin (o : Option I) (x y : GFam P o) (hx : v ∈ GBag P B o x) (hy : v ∈ GBag P B o y) :
      (F.induce {t : Sigma (GFam P) | v ∈ GBag P B t.1 t.2}).Reachable
        ⟨⟨o, x⟩, hx⟩ ⟨⟨o, y⟩, hy⟩ := by
    cases o with
    | none =>
      have : x = y := by cases x; cases y; rfl
      subst this
      exact SimpleGraph.Reachable.refl _
    | some i =>
      let g : (P i).G.induce {t | v ∈ (P i).bag t} →g
          F.induce {t : Sigma (GFam P) | v ∈ GBag P B t.1 t.2} := {
        toFun := fun t => ⟨⟨some i, t.val⟩, t.property⟩
        map_rel' := fun hab => hGF ⟨rfl, hab⟩ }
      exact ((P i).run v ⟨x, hx⟩ ⟨y, hy⟩).map g
  have hvroot_of (o : Option I) (x : GFam P o) (hx : v ∈ GBag P B o x)
      (hB : v ∈ B) : (F.induce {t : Sigma (GFam P) | v ∈ GBag P B t.1 t.2}).Reachable
        ⟨⟨o, x⟩, hx⟩ ⟨⟨none, ()⟩, hB⟩ := by
    cases o with
    | none => exact hwithin none x () hx hB
    | some i =>
      have hri : v ∈ (P i).bag (P i).root := hlocal i x (mem_inter.mpr ⟨hx, hB⟩)
      have hh := hwithin (some i) x (P i).root hx hri
      refine hh.trans (SimpleGraph.Adj.reachable ?_)
      exact (hstar (some i) (by simp)).symm
  rintro ⟨⟨o₁, x⟩, hx⟩ ⟨⟨o₂, y⟩, hy⟩
  by_cases ho : o₁ = o₂
  · subst ho
    exact hwithin o₁ x y hx hy
  · have hB : v ∈ B := by
      cases o₁ with
      | none => exact hx
      | some i =>
        cases o₂ with
        | none => exact hy
        | some j =>
          exact hoverlap i j (fun h => ho (by rw [h])) x y (mem_inter.mpr ⟨hx, hy⟩)
    exact (hvroot_of o₁ x hx hB).trans (hvroot_of o₂ y hy hB).symm

def glue (hlocal : ∀ i t, (P i).bag t ∩ B ⊆ (P i).bag (P i).root)
    (hoverlap : ∀ i j, i ≠ j → ∀ a c, (P i).bag a ∩ (P j).bag c ⊆ B) : Piece V where
  T := Sigma (GFam P)
  fin := by letI : ∀ o, Fintype (GFam P o) := GFin P; infer_instance
  G := GForest P
  bag := fun t => GBag P B t.1 t.2
  root := ⟨none, ()⟩
  isTree := (GForest_spec P).1
  run := glue_run P B hlocal hoverlap

end Glue

/-! ### Components inside a finite vertex set -/

variable (H : FiniteHypergraph V)

def Rch (U : Finset V) (a u : V) : Prop :=
  ∃ (ha : a ∈ U) (hu : u ∈ U),
    ((primal H).induce (U : Set V)).Reachable ⟨a, ha⟩ ⟨u, hu⟩

lemma Rch_refl {U : Finset V} {a : V} (ha : a ∈ U) : Rch H U a a :=
  ⟨ha, ha, SimpleGraph.Reachable.refl _⟩

lemma Rch_symm {U : Finset V} {a b : V} (h : Rch H U a b) : Rch H U b a := by
  obtain ⟨ha, hb, h⟩ := h
  exact ⟨hb, ha, h.symm⟩

lemma Rch_trans {U : Finset V} {a b c : V} (h1 : Rch H U a b) (h2 : Rch H U b c) :
    Rch H U a c := by
  obtain ⟨ha, hb, h1⟩ := h1
  obtain ⟨hb', hc, h2⟩ := h2
  exact ⟨ha, hc, h1.trans h2⟩

lemma Rch_adj {U : Finset V} {a x y : V} (h : Rch H U a x) (hy : y ∈ U)
    (hadj : (primal H).Adj x y) : Rch H U a y := by
  obtain ⟨ha, hx, h⟩ := h
  refine ⟨ha, hy, h.trans (SimpleGraph.Adj.reachable ?_)⟩
  exact hadj

def comp (U : Finset V) (a : V) : Finset V := U.filter (Rch H U a)

lemma mem_comp {U : Finset V} {a u : V} : u ∈ comp H U a ↔ Rch H U a u := by
  unfold comp
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

lemma comp_subset (U : Finset V) (a : V) : comp H U a ⊆ U := filter_subset _ _

def comps (U : Finset V) : Finset (Finset V) := U.image (comp H U)

lemma comp_eq_of_mem {U : Finset V} {a u : V} (h : u ∈ comp H U a) :
    comp H U u = comp H U a := by
  rw [mem_comp] at h
  ext x
  rw [mem_comp, mem_comp]
  exact ⟨fun hx => Rch_trans H h hx, fun hx => Rch_trans H (Rch_symm H h) hx⟩

lemma comps_eq_of_mem {U : Finset V} {K L : Finset V} (hK : K ∈ comps H U)
    (hL : L ∈ comps H U) {x : V} (hxK : x ∈ K) (hxL : x ∈ L) : K = L := by
  unfold comps at hK hL
  obtain ⟨a, -, rfl⟩ := mem_image.1 hK
  obtain ⟨b, -, rfl⟩ := mem_image.1 hL
  rw [← comp_eq_of_mem H hxK, ← comp_eq_of_mem H hxL]

lemma comps_adj {U : Finset V} {K : Finset V} (hK : K ∈ comps H U) {x y : V} (hx : x ∈ K)
    (hy : y ∈ U) (hadj : (primal H).Adj x y) : y ∈ K := by
  unfold comps at hK
  obtain ⟨a, -, rfl⟩ := mem_image.1 hK
  rw [mem_comp] at hx ⊢
  exact Rch_adj H hx hy hadj

lemma mem_comps_self {U : Finset V} {a : V} (ha : a ∈ U) :
    comp H U a ∈ comps H U ∧ a ∈ comp H U a :=
  ⟨mem_image.2 ⟨a, ha, rfl⟩, (mem_comp H).2 (Rch_refl H ha)⟩

/-- A connected piece avoiding `S` lies in one component after deleting `S`. -/
lemma comps_in_component {U : Finset V} {S : Set V} (hUS : ∀ x ∈ U, x ∉ S)
    {K : Finset V} (hK : K ∈ comps H U) :
    ∃ C : Set V, IsComponentAfter H S C ∧ (∀ x ∈ K, x ∈ C) ∧
      ∀ x ∈ C, ∀ z, z ∉ S → (primal H).Adj x z → z ∈ C := by
  unfold comps at hK
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hK
  have haS : a ∉ S := hUS a ha
  refine ⟨{u | ∃ hu : u ∉ S, ((primal H).induce {u | u ∉ S}).Reachable ⟨a, haS⟩ ⟨u, hu⟩},
    ⟨⟨a, haS⟩, rfl⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨ha', hx', hr⟩ := (mem_comp H).1 hx
    have hle : (U : Set V) ≤ {u | u ∉ S} := fun y hy => hUS y hy
    exact ⟨hUS x hx', hr.map (SimpleGraph.induceHomOfLE (primal H) hle).toHom⟩
  · rintro x ⟨hxS, hr⟩ z hzS hadj
    refine ⟨hzS, hr.trans (SimpleGraph.Adj.reachable ?_)⟩
    exact hadj

def bd (B K : Finset V) : Finset V := B.filter (fun z => ∃ k ∈ K, (primal H).Adj z k)

lemma bd_subset (B K : Finset V) : bd H B K ⊆ B := filter_subset _ _

/-! ### Rooted decompositions -/

variable (f : Set V → ℝ)

def Good (M : ℝ) (P : Piece V) (W Z : Finset V) : Prop :=
  (∀ t, P.bag t ⊆ W) ∧ Z ⊆ P.bag P.root ∧
    (∀ e : Edge H, e.val ⊆ (W : Set V) → ∃ t, e.val ⊆ (P.bag t : Set V)) ∧
    (∀ v ∈ W, ∃ t, v ∈ P.bag t) ∧ ∀ t, f (P.bag t : Set V) ≤ M

lemma good_leaf (M : ℝ) {W Z : Finset V} (hZ : Z ⊆ W) (hW : f (W : Set V) ≤ M) :
    Good H f M (leaf W) W Z :=
  ⟨fun _ => subset_rfl, hZ, fun _ he => ⟨(), he⟩, fun _ hv => ⟨(), hv⟩, fun _ => hW⟩

lemma assemble (M : ℝ) {W Z B : Finset V} (hZB : Z ⊆ B) (hBW : B ⊆ W)
    (hB : f (B : Set V) ≤ M)
    (hchild : ∀ K ∈ comps H (W \ B), ∃ P : Piece V, Good H f M P (K ∪ bd H B K) (bd H B K)) :
    ∃ P : Piece V, Good H f M P W Z := by
  let I := {K // K ∈ comps H (W \ B)}
  let P : I → Piece V := fun K => (hchild K.1 K.2).choose
  have hP : ∀ K : I, Good H f M (P K) (K.1 ∪ bd H B K.1) (bd H B K.1) :=
    fun K => (hchild K.1 K.2).choose_spec
  have hKsub : ∀ K : I, K.1 ⊆ W \ B := by
    intro K
    obtain ⟨a, -, ha⟩ := mem_image.1 K.2
    rw [← ha]
    exact comp_subset H _ _
  have hlocal : ∀ i t, (P i).bag t ∩ B ⊆ (P i).bag (P i).root := by
    intro i t x hx
    rw [mem_inter] at hx
    have h1 := (hP i).1 t hx.1
    rw [mem_union] at h1
    rcases h1 with h1 | h1
    · exact absurd hx.2 (mem_sdiff.1 (hKsub i h1)).2
    · exact (hP i).2.1 h1
  have hoverlap : ∀ i j, i ≠ j → ∀ a c, (P i).bag a ∩ (P j).bag c ⊆ B := by
    intro i j hij a c x hx
    rw [mem_inter] at hx
    have h1 := (hP i).1 a hx.1
    have h2 := (hP j).1 c hx.2
    rw [mem_union] at h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (Subtype.ext (comps_eq_of_mem H i.2 j.2 h1 h2)) hij
      · exact bd_subset H _ _ h2
    · exact bd_subset H _ _ h1
  refine ⟨glue P B hlocal hoverlap, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨o, t⟩
    cases o with
    | none => exact hBW
    | some i =>
      intro x hx
      have h1 := (hP i).1 t hx
      rw [mem_union] at h1
      rcases h1 with h1 | h1
      · exact (mem_sdiff.1 (hKsub i h1)).1
      · exact hBW (bd_subset H _ _ h1)
  · exact hZB
  · intro e he
    by_cases heB : e.val ⊆ (B : Set V)
    · exact ⟨⟨none, ()⟩, heB⟩
    · obtain ⟨x, hxe, hxB⟩ := Set.not_subset.1 heB
      have hxU : x ∈ W \ B := mem_sdiff.2 ⟨he hxe, hxB⟩
      obtain ⟨hKc, hxK⟩ := mem_comps_self H hxU
      let K : I := ⟨_, hKc⟩
      have hsub : e.val ⊆ ((K.1 ∪ bd H B K.1 : Finset V) : Set V) := by
        intro y hy
        rw [Finset.coe_union, Set.mem_union]
        by_cases hyx : y = x
        · subst hyx; exact Or.inl hxK
        · have hadj : (primal H).Adj x y := ⟨fun h => hyx h.symm, e.val, e.prop, hxe, hy⟩
          by_cases hyB : y ∈ B
          · right
            exact mem_filter.2 ⟨hyB, x, hxK, hadj.symm⟩
          · left
            exact comps_adj H hKc hxK (mem_sdiff.2 ⟨he hy, hyB⟩) hadj
      obtain ⟨t, ht⟩ := (hP K).2.2.1 e hsub
      exact ⟨⟨some K, t⟩, ht⟩
  · intro v hv
    by_cases hvB : v ∈ B
    · exact ⟨⟨none, ()⟩, hvB⟩
    · have hvU : v ∈ W \ B := mem_sdiff.2 ⟨hv, hvB⟩
      obtain ⟨hKc, hvK⟩ := mem_comps_self H hvU
      obtain ⟨t, ht⟩ := (hP ⟨_, hKc⟩).2.2.2.1 v (mem_union.2 (Or.inl hvK))
      exact ⟨⟨some ⟨_, hKc⟩, t⟩, ht⟩
  · rintro ⟨o, t⟩
    cases o with
    | none => exact hB
    | some i => exact (hP i).2.2.2.2 t

/-! ### The recursion -/

variable {f}

lemma measure_lt {W Z K X : Finset V} (hK : K.card < (W \ Z).card) :
    K.card * (Fintype.card V + 1) + X.card < (W \ Z).card * (Fintype.card V + 1) + W.card := by
  have h1 : X.card ≤ Fintype.card V := card_le_univ X
  have h2 : (K.card + 1) * (Fintype.card V + 1) ≤ (W \ Z).card * (Fintype.card V + 1) :=
    Nat.mul_le_mul_right _ hK
  nlinarith

theorem rooted (η r : ℝ) (hη : 0 < η ∧ η < 1) (hr : 0 < r)
    (hf_nonneg : ∀ X, 0 ≤ f X)
    (hf_mono : Monotone f) (hf_subadd : ∀ A B, f (A ∪ B) ≤ f A + f B)
    (hsep : ∀ X : Set V, ∃ S : Set V, f S ≤ r ∧
      ∀ C : Set V, IsComponentAfter H S C → f (C ∩ X) ≤ η * f X) :
    ∀ m : ℕ, ∀ W Z : Finset V,
      (W \ Z).card * (Fintype.card V + 1) + W.card < m → Z ⊆ W →
      f (Z : Set V) ≤ 2 * r / (1 - η) →
      ∃ P : Piece V, Good H f (2 * r / (1 - η) + r) P W Z := by
  have h1η : 0 < 1 - η := by linarith [hη.2]
  set A := 2 * r / (1 - η) with hA
  have hrA : r / (1 - η) + r ≤ A := by
    rw [hA, div_add' _ _ _ h1η.ne', div_le_div_iff_of_pos_right h1η]
    nlinarith [hη.1]
  have hrA' : r ≤ r / (1 - η) := by
    rw [le_div_iff₀ h1η]; nlinarith [hη.1]
  have hsingle : ∀ u : V, f {u} ≤ r := by
    intro u
    obtain ⟨S, hS, hC⟩ := hsep {u}
    by_cases hu : u ∈ S
    · exact (hf_mono (Set.singleton_subset_iff.2 hu)).trans hS
    · have hc := hC {x | ∃ hx : x ∉ S, ((primal H).induce {x | x ∉ S}).Reachable ⟨u, hu⟩ ⟨x, hx⟩}
        ⟨⟨u, hu⟩, rfl⟩
      have heq : {x | ∃ hx : x ∉ S, ((primal H).induce {x | x ∉ S}).Reachable ⟨u, hu⟩ ⟨x, hx⟩}
          ∩ {u} = {u} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨⟨hu, SimpleGraph.Reachable.refl _⟩, rfl⟩
      rw [heq] at hc
      have := hf_nonneg {u}
      nlinarith [hη.2]
  intro m
  induction m with
  | zero => intro W Z h; omega
  | succ m ih =>
    intro W Z hm hZW hfZ
    have hmeas : ∀ K X : Finset V, (K.card < (W \ Z).card ∨
        (K.card = (W \ Z).card ∧ X.card < W.card)) →
        K.card * (Fintype.card V + 1) + X.card < m := by
      intro K X h
      rcases h with h | ⟨h1, h2⟩
      · have := measure_lt (X := X) h; omega
      · rw [h1]; omega
    by_cases hWZ : W \ Z = ∅
    · have hWZ' : W ⊆ Z := sdiff_eq_empty_iff_subset.1 hWZ
      refine ⟨leaf W, good_leaf H f _ hZW ?_⟩
      have := hf_mono (Finset.coe_subset.2 hWZ')
      linarith
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hWZ
    -- common facts about children of a bag B
    have hchildK : ∀ B : Finset V, ∀ K ∈ comps H (W \ B),
        (K ∪ bd H B K) \ bd H B K = K ∧ K ⊆ W \ B ∧ (K ∪ bd H B K).card ≤ K.card + (bd H B K).card := by
      intro B K hK
      have hKs : K ⊆ W \ B := by
        obtain ⟨a, -, rfl⟩ := mem_image.1 hK
        exact comp_subset H _ _
      refine ⟨?_, hKs, card_union_le _ _⟩
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact h
        · exact absurd h h'
      · intro hx
        refine ⟨Or.inl hx, fun hb => ?_⟩
        exact (mem_sdiff.1 (hKs hx)).2 (bd_subset H _ _ hb)
    by_cases hsmall : f (Z : Set V) ≤ r / (1 - η)
    · -- add one vertex
      let B := Z ∪ {u}
      have hfB : f (B : Set V) ≤ r / (1 - η) + r := by
        have := hf_subadd (Z : Set V) {u}
        have h2 := hsingle u
        simp only [B, Finset.coe_union, Finset.coe_singleton]
        linarith
      refine assemble H f _ (B := B) subset_union_left
        (union_subset hZW (singleton_subset_iff.2 (mem_sdiff.1 hu).1)) (by linarith) ?_
      intro K hK
      obtain ⟨hdiff, hKs, -⟩ := hchildK B K hK
      have hlt : K.card < (W \ Z).card := by
        refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
        · have := mem_sdiff.1 (hKs hx)
          exact mem_sdiff.2 ⟨this.1, fun hz => this.2 (mem_union_left _ hz)⟩
        · have := mem_sdiff.1 (hKs (h hu))
          exact this.2 (mem_union_right _ (mem_singleton_self u))
      refine ih _ _ ?_ subset_union_right ?_
      · rw [hdiff]; exact hmeas _ _ (Or.inl hlt)
      · have := hf_mono (Finset.coe_subset.2 (bd_subset H B K))
        linarith
    · -- use the separator of Z
      obtain ⟨S, hS, hC⟩ := hsep (Z : Set V)
      let S' := W.filter (· ∈ S)
      have hS' : f (S' : Set V) ≤ r := by
        refine (hf_mono ?_).trans hS
        intro x hx
        exact (mem_filter.1 (Finset.mem_coe.1 hx)).2
      let B := Z ∪ S'
      have hfB : f (B : Set V) ≤ A + r := by
        have := hf_subadd (Z : Set V) S'
        simp only [B, Finset.coe_union]
        linarith
      refine assemble H f _ (B := B) subset_union_left (union_subset hZW (filter_subset _ _))
        hfB ?_
      intro K hK
      obtain ⟨hdiff, hKs, hcard⟩ := hchildK B K hK
      have hUS : ∀ x ∈ W \ B, x ∉ S := by
        intro x hx hxS
        have := mem_sdiff.1 hx
        exact this.2 (mem_union_right _ (mem_filter.2 ⟨this.1, hxS⟩))
      obtain ⟨C, hCcomp, hKC, hCadj⟩ := comps_in_component H hUS hK
      have hbdsub : (bd H B K : Set V) ⊆ (C ∩ (Z : Set V)) ∪ (S' : Set V) := by
        intro z hz
        obtain ⟨hzB, k, hkK, hadj⟩ := mem_filter.1 (Finset.mem_coe.1 hz)
        rcases mem_union.1 hzB with hzZ | hzS
        · by_cases hzS : z ∈ S
          · exact Or.inr (mem_filter.2 ⟨hZW hzZ, hzS⟩)
          · exact Or.inl ⟨hCadj k (hKC k hkK) z hzS hadj.symm, hzZ⟩
        · exact Or.inr hzS
      have hfbd : f (bd H B K : Set V) ≤ η * f (Z : Set V) + r := by
        have h1 := hf_mono hbdsub
        have h2 := hf_subadd (C ∩ (Z : Set V)) S'
        have h3 := hC C hCcomp
        linarith
      have hfbdA : f (bd H B K : Set V) ≤ A := by
        have : η * f (Z : Set V) ≤ η * A := mul_le_mul_of_nonneg_left hfZ hη.1.le
        have hηA : η * A + r ≤ A := by
          rw [hA]; field_simp; nlinarith [hη.1]
        linarith
      refine ih _ _ ?_ subset_union_right hfbdA
      rw [hdiff]
      apply hmeas
      have hKWZ : K ⊆ W \ Z := fun x hx => by
        have := mem_sdiff.1 (hKs hx)
        exact mem_sdiff.2 ⟨this.1, fun hz => this.2 (mem_union_left _ hz)⟩
      by_cases hlt : K.card < (W \ Z).card
      · exact Or.inl hlt
      · right
        have hKeq : K = W \ Z := eq_of_subset_of_card_le hKWZ (by omega)
        refine ⟨by rw [hKeq], ?_⟩
        -- S' ⊆ Z here, and the boundary is a proper subset of Z
        have hS'Z : S' ⊆ Z := by
          intro s hs
          by_contra hsZ
          have hsWZ : s ∈ W \ Z := mem_sdiff.2 ⟨(mem_filter.1 hs).1, hsZ⟩
          rw [← hKeq] at hsWZ
          exact (mem_sdiff.1 (hKs hsWZ)).2 (mem_union_right _ hs)
        have hbdZ : bd H B K ⊆ Z := (bd_subset H B K).trans (union_subset subset_rfl hS'Z)
        have hne : bd H B K ≠ Z := by
          intro heq
          rw [heq] at hfbd
          apply hsmall
          rw [le_div_iff₀ h1η]
          linarith
        have hbdlt : (bd H B K).card < Z.card := card_lt_card (ssubset_of_subset_of_ne hbdZ hne)
        have hWc : W.card = (W \ Z).card + Z.card := by
          rw [card_sdiff_of_subset hZW]
          have := card_le_card hZW
          omega
        have hKc : K.card = (W \ Z).card := by rw [hKeq]
        omega

end SparseIncidenceHom.WidthComparison.DecLemma

open SparseIncidenceHom.WidthComparison SparseIncidenceHom.WidthComparison.DecLemma in
theorem solution {V : Type} [Fintype V]
    (H : FiniteHypergraph V) (η r : ℝ) (hη : 0 < η ∧ η < 1) (hr : 0 < r)
    (f : Set V → ℝ) (hf_nonneg : ∀ X, 0 ≤ f X)
    (hf_mono : Monotone f) (hf_subadd : ∀ A B, f (A ∪ B) ≤ f A + f B)
    (hsep : ∀ X : Set V, ∃ S : Set V, f S ≤ r ∧
      ∀ C : Set V, IsComponentAfter H S C → f (C ∩ X) ≤ η * f X) :
    ∃ (n : ℕ) (D : TreeDecomposition H n),
      ∀ t, f (D.bag t) ≤ 2 * r / (1 - η) + r := by
  classical
  have h1η : 0 < 1 - η := by linarith [hη.2]
  have hf0 : f ((∅ : Finset V) : Set V) ≤ 2 * r / (1 - η) := by
    obtain ⟨S, hS, -⟩ := hsep ∅
    have h1 := hf_mono (show ((∅ : Finset V) : Set V) ⊆ S by simp)
    have h2 : r ≤ 2 * r / (1 - η) := by
      rw [le_div_iff₀ h1η]; nlinarith [hη.1]
    linarith
  obtain ⟨P, hsub, -, hedge, hvert, hwidth⟩ := rooted H η r hη hr hf_nonneg hf_mono hf_subadd hsep
    _ Finset.univ ∅ (Nat.lt_succ_self _) (empty_subset _) hf0
  letI : Fintype P.T := P.fin
  haveI : Nonempty P.T := ⟨P.root⟩
  let n := Fintype.card P.T - 1
  have hcard : Fintype.card P.T = n + 1 := by
    have := Fintype.card_pos (α := P.T)
    omega
  let e : Fin (n + 1) ≃ P.T := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨n, {
    tree := P.G.comap e
    isTree := (SimpleGraph.Iso.comap e P.G).isTree_iff.mpr P.isTree
    bag := fun t => (P.bag (e t) : Set V)
    edge_covered := ?_
    vertex_covered := ?_
    vertex_connected := ?_ }, fun t => hwidth (e t)⟩
  · intro ed
    obtain ⟨t, ht⟩ := hedge ed (by simp)
    exact ⟨e.symm t, by simpa using ht⟩
  · intro v
    obtain ⟨t, ht⟩ := hvert v (mem_univ v)
    exact ⟨e.symm t, by simpa using ht⟩
  · intro v s t hs ht
    let g : P.G.induce {x | v ∈ P.bag x} →g
        (P.G.comap e).induce {x | v ∈ P.bag (e x)} := {
      toFun := fun x => ⟨e.symm x, by
        change v ∈ P.bag (e (e.symm x.val))
        rw [e.apply_symm_apply]
        exact x.property⟩
      map_rel' := by
        intro a b hab
        change P.G.Adj (e (e.symm a.val)) (e (e.symm b.val))
        rw [e.apply_symm_apply, e.apply_symm_apply]
        exact hab }
    have hh := (P.run v ⟨e s, hs⟩ ⟨e t, ht⟩).map g
    have ha : g ⟨e s, hs⟩ = ⟨s, hs⟩ := Subtype.ext (e.symm_apply_apply s)
    have hc : g ⟨e t, ht⟩ = ⟨t, ht⟩ := Subtype.ext (e.symm_apply_apply t)
    rw [ha, hc] at hh
    obtain ⟨q⟩ := hh
    obtain ⟨p, hp⟩ := walk_of_induce' q
    exact ⟨p, hp⟩
