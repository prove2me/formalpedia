-- Prove2me | solution 1 for EFXMultigraph.lemma_G_4_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:32:16.539527+00:00
-- url     : https://prove2.me/submissions/079e999b-f9dc-4f93-8aee-3c9fe2509b6b

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_9a.hex_21.Thm_EFXMultigraph_lemma_G_1_core_v2

set_option autoImplicit false

open Classical

namespace EFXMultigraph.GB

open EFXMultigraph

section Core

variable {n m : ℕ}

lemma mem_Eij {Γ : Multigraph n m} {i j : Fin n} {g : Fin m} :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp only [mem_Eij, Sym2.eq_swap]

lemma mem_E {Γ : Multigraph n m} {i : Fin n} {g : Fin m} : g ∈ Γ.E i ↔ i ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_subset_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left i j

lemma Eij_disj {Γ : Multigraph n m} {i j k : Fin n} (h : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_Eij] at h1 h2; rw [h1] at h2; exact h (Sym2.congr_right.1 h2)

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g; simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (h ▸ Sym2.mk_isDiag_iff.2 rfl)

/-- Goods of `E_{i,j}` lying in `E_y` force `y ∈ {i, j}`. -/
lemma mem_Eij_E {Γ : Multigraph n m} {i j y : Fin n} {g : Fin m} (h1 : g ∈ Γ.Eij i j)
    (h2 : g ∈ Γ.E y) : y = i ∨ y = j := by
  rw [mem_Eij] at h1; rw [mem_E, h1] at h2; exact Sym2.mem_iff.1 h2

lemma holder {Γ : Multigraph n m} {X : Alloc n m} (hO : IsOrientation Γ X) {i j y : Fin n}
    {g : Fin m} (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ X y) : y = i ∨ y = j :=
  mem_Eij_E h1 (hO.2 y h2)

lemma mem_allocated {X : Alloc n m} {g : Fin m} : g ∈ allocated X ↔ ∃ y, g ∈ X y := by
  simp [allocated]

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left
lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right
lemma b_eq (i j : Fin n) : U.b i j = I.graph.Eij i j \ U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_left, (U.disjoint i j).symm.sdiff_eq_left]
lemma a_eq (i j : Fin n) : U.a i j = I.graph.Eij i j \ U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_right, (U.disjoint i j).sdiff_eq_left]

lemma mono {i : Fin n} {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T := I.mono i S T h

lemma resents_iff {X : Alloc n m} {u w : Fin n} :
    Resents U X u w ↔ u ≠ w ∧ I.v u (X u) < I.v u (U.a u w) := Iff.rfl

/-- A height-one allocation stays height-one when resentment only shrinks and resented agents keep
their bundles. -/
lemma heightOne_of_sub {X Y : Alloc n m} (hX : IsHeightOne U X) (hO : IsOrientation I.graph Y)
    (hU : IsUnitary U Y) (hsub : ∀ u w, Resents U Y u w → Resents U X u w)
    (hfix : ∀ u w, Resents U Y u w → Y w = X w) : IsHeightOne U Y := by
  obtain ⟨⟨_, _, ⟨hac, h2⟩, h4⟩, hh⟩ := hX
  refine ⟨⟨hO, hU, ⟨hac.anti ?_, fun u w h h' => h2 u w (hsub u w h) (hsub w u h')⟩,
    fun i j h => (hfix i j h).trans (h4 i j (hsub i j h))⟩,
    fun u w z h h' => hh u w z (hsub u w h) (hsub w z h')⟩
  intro u w; simp only [SimpleGraph.fromRel_adj]
  rintro ⟨hne, h | h⟩
  · exact ⟨hne, Or.inl (hsub _ _ h)⟩
  · exact ⟨hne, Or.inr (hsub _ _ h)⟩

end Core

end EFXMultigraph.GB
namespace EFXMultigraph.GB

open EFXMultigraph

section Gen

variable {n m : ℕ}

lemma acyc_of_rank {R : Fin n → Fin n → Prop} (f : Fin n → ℕ) (hf : ∀ u w, R u w → f w < f u)
    (hin : ∀ w u u', R u w → R u' w → u = u') : (SimpleGraph.fromRel R).IsAcyclic := by
  intro v c hc
  obtain ⟨x, hx, hmin⟩ := c.support.toFinset.exists_min_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  set d := c.rotate x hx
  have hmin' : ∀ y ∈ d.support, f x ≤ f y := by
    intro y hy
    exact hmin y (List.mem_toFinset.2 ((c.mem_support_rotate_iff x hx).1 hy))
  have hnn := hc'.not_nil
  have hy := SimpleGraph.Walk.adj_snd hnn
  have hz := SimpleGraph.Walk.adj_penultimate hnn
  have hne := hc'.snd_ne_penultimate
  have hfy := hmin' _ (d.getVert_mem_support 1)
  have hfz := hmin' _ (d.getVert_mem_support (d.length - 1))
  rw [SimpleGraph.fromRel_adj] at hy hz
  have ry : R d.snd x := by
    rcases hy.2 with h | h
    · exact absurd (hf _ _ h) (not_lt.2 hfy)
    · exact h
  have rz : R d.penultimate x := by
    rcases hz.2 with h | h
    · exact h
    · exact absurd (hf _ _ h) (not_lt.2 hfz)
  exact hne (hin x _ _ ry rz)

/-- Goods of `E_{k,l}` are not incident to an agent `i ∉ {k, l}`. -/
lemma Eij_E_disj {Γ : Multigraph n m} {i k l : Fin n} (hk : i ≠ k) (hl : i ≠ l) :
    Disjoint (Γ.Eij k l) (Γ.E i) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rcases mem_Eij_E h1 h2 with h | h
  · exact hk h
  · exact hl h

lemma Eij_disj2 {Γ : Multigraph n m} {i j k l : Fin n} (hk : i ≠ k) (hl : i ≠ l) :
    Disjoint (Γ.Eij i j) (Γ.Eij k l) :=
  Finset.disjoint_of_subset_left (Eij_subset_E Γ i j) (Eij_E_disj hk hl).symm

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma v_empty_le (x : Fin n) (S : Finset (Fin m)) : I.v x ∅ ≤ I.v x S :=
  mono (Finset.empty_subset _)

lemma v_of_disj {x : Fin n} {C : Finset (Fin m)} (h : Disjoint C (I.graph.E x)) :
    I.v x C = I.v x ∅ := by
  rw [I.supported x C, Finset.disjoint_iff_inter_eq_empty.1 h]

lemma Bset_sub (t : Fin n) : Bset U t ⊆ I.graph.E t := by
  intro g hg
  simp only [Bset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  obtain ⟨k, -, hk⟩ := hg
  have h1 : g ∈ I.graph.Eij t k := by rw [Eij_comm]; exact b_sub U k t hk
  exact Eij_subset_E _ _ _ h1

lemma Bset_inter {t k : Fin n} (hk : k ≠ t) : Bset U t ∩ I.graph.Eij t k = U.b k t := by
  ext g
  simp only [Bset, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨k', -, hg⟩, hE⟩
    have : k' = k := by
      by_contra hne
      have h1 : g ∈ I.graph.Eij t k' := by rw [Eij_comm]; exact b_sub U k' t hg
      exact Finset.disjoint_left.1 (Eij_disj hne) h1 hE
    subst this; exact hg
  · intro hg
    exact ⟨⟨k, hk, hg⟩, by rw [Eij_comm]; exact b_sub U k t hg⟩

/-- The four shapes of a unit bundle seen from agent `x`. -/
lemma unit_cases {C : Finset (Fin m)} (hC : U.IsUnit C) (x : Fin n) :
    Disjoint C (I.graph.E x) ∨
      ∃ k, k ≠ x ∧ (C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) := by
  obtain ⟨i, j, hij, hC⟩ := hC
  by_cases hx : x = i
  · subst hx; right; exact ⟨j, hij.symm, by rcases hC with h | h <;> simp [h]⟩
  by_cases hy : x = j
  · subst hy; right; exact ⟨i, hij, by rcases hC with h | h <;> simp [h]⟩
  left
  rcases hC with h | h <;> rw [h]
  · exact Finset.disjoint_of_subset_left (a_sub U i j) (Eij_E_disj hx hy)
  · exact Finset.disjoint_of_subset_left (b_sub U i j) (Eij_E_disj hx hy)

lemma unit_sub {x k : Fin n} {C : Finset (Fin m)}
    (h : C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) : C ⊆ I.graph.Eij x k := by
  rcases h with h | h | h | h <;> rw [h]
  · exact a_sub U x k
  · exact b_sub U x k
  · rw [Eij_comm]; exact a_sub U k x
  · rw [Eij_comm]; exact b_sub U k x

lemma unit_le_a {x k : Fin n} {C : Finset (Fin m)}
    (h : C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) :
    I.v x C ≤ I.v x (U.a x k) := by
  rcases h with h | h | h | h <;> subst h
  · exact le_refl (I.v x (U.a x k))
  · exact U.a_ge_b x k
  · exact (le_max_left (I.v x (U.a k x)) (I.v x (U.b k x))).trans (U.balanced x k).1
  · exact (le_max_right (I.v x (U.a k x)) (I.v x (U.b k x))).trans (U.balanced x k).1

/-- Second half of unitarity, agent by agent and pair by pair. -/
lemma unitary2_of {Y : Alloc n m} {x : Fin n}
    (h : ∀ k, k ≠ x → I.v x (U.a x k) ≤ I.v x (Y x) ∨
      ∀ C : Finset (Fin m), C ⊆ I.graph.Eij x k → Disjoint C (allocated Y) →
        (C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) → I.v x C ≤ I.v x (Y x)) :
    ∀ C, U.IsUnit C → Disjoint C (allocated Y) → I.v x C ≤ I.v x (Y x) := by
  intro C hC hd
  rcases unit_cases U hC x with h0 | ⟨k, hk, hCk⟩
  · rw [v_of_disj h0]; exact v_empty_le _ _
  rcases h k hk with h1 | h1
  · exact (unit_le_a U hCk).trans h1
  · exact h1 C (unit_sub U hCk) hd hCk

/-- Freeness transfers between two orientations agreeing (up to inclusion) on `E_{x,k}`. -/
lemma free_transfer {X Y : Alloc n m} (hOX : IsOrientation I.graph X) {x k : Fin n}
    {C : Finset (Fin m)} (hC : C ⊆ I.graph.Eij x k) (h1 : X x ∩ I.graph.Eij x k ⊆ Y x)
    (h2 : X k ∩ I.graph.Eij x k ⊆ Y k) (hfree : Disjoint C (allocated Y)) :
    Disjoint C (allocated X) := by
  rw [Finset.disjoint_left]; intro g hgC hg
  rw [mem_allocated] at hg; obtain ⟨y, hy⟩ := hg
  have hE := hC hgC
  apply Finset.disjoint_left.1 hfree hgC
  rw [mem_allocated]
  rcases holder hOX hE hy with rfl | rfl
  · exact ⟨y, h1 (Finset.mem_inter.2 ⟨hy, hE⟩)⟩
  · exact ⟨y, h2 (Finset.mem_inter.2 ⟨hy, hE⟩)⟩

/-- In a unitary orientation nobody resents an agent holding an empty `a`-bundle from them. -/
lemma no_resent_empty {X : Alloc n m} (hO : IsOrientation I.graph X) (hU : IsUnitary U X)
    {x y : Fin n} (hy : X y = U.a y x) (ha : U.a y x = ∅) : ¬ Resents U X x y := by
  rintro ⟨hne, hlt⟩
  have hb : U.b y x = I.graph.Eij y x := by rw [b_eq, ha, Finset.sdiff_empty]
  rcases (hU x).1 y hne.symm with h | h | h <;> unfold Holds at h
  · exact absurd (mono (h ▸ Finset.inter_subset_left)) (not_le.2 hlt)
  · refine absurd (mono ?_) (not_le.2 hlt)
    intro g hg
    have hgE : g ∈ I.graph.Eij x y := a_sub U x y hg
    have : g ∈ U.b y x := by rw [hb, Eij_comm]; exact hgE
    rw [← h] at this; exact (Finset.mem_inter.1 this).1
  · refine absurd ((hU x).2 (U.a x y) ⟨x, y, hne, Or.inl rfl⟩ ?_) (not_le.2 hlt)
    rw [Finset.disjoint_left]; intro g hg hgA
    rw [mem_allocated] at hgA; obtain ⟨z, hz⟩ := hgA
    have hgE := a_sub U x y hg
    rcases holder hO hgE hz with rfl | rfl
    · have : g ∈ X z ∩ I.graph.Eij z y := Finset.mem_inter.2 ⟨hz, hgE⟩
      rw [h] at this; simp at this
    · rw [hy, ha] at hz; simp at hz

/-- Two `a`-bundles of the same agent toward different agents can only coincide when empty. -/
lemma a_eq_empty {x y z : Fin n} (hyz : y ≠ z) (h : U.a x y = U.a x z) : U.a x y = ∅ := by
  have h1 := a_sub U x y
  have h2 : U.a x y ⊆ I.graph.Eij x z := h ▸ a_sub U x z
  exact Finset.subset_empty.1 (fun g hg =>
    absurd (h2 hg) (Finset.disjoint_left.1 (Eij_disj hyz) (h1 hg)))

/-- A single unit bundle satisfies the first half of unitarity. -/
lemma holds_single {Y : Alloc n m} {x k0 : Fin n} (hk0 : k0 ≠ x)
    (h : Y x = U.a x k0 ∨ Y x = U.b k0 x) :
    ∀ k, k ≠ x → Holds I.graph Y x k (U.a x k) ∨ Holds I.graph Y x k (U.b k x) ∨
      Holds I.graph Y x k ∅ := by
  have hsub : Y x ⊆ I.graph.Eij x k0 := by
    rcases h with h | h <;> rw [h]
    · exact a_sub U x k0
    · rw [Eij_comm]; exact b_sub U k0 x
  intro k hk; unfold Holds
  by_cases hkk : k = k0
  · subst hkk; rw [Finset.inter_eq_left.2 hsub]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    exact Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left hsub (Eij_disj (Ne.symm hkk)))

lemma single_sub {Y : Alloc n m} {x k0 : Fin n} (h : Y x = U.a x k0 ∨ Y x = U.b k0 x) :
    Y x ⊆ I.graph.Eij x k0 := by
  rcases h with h | h <;> rw [h]
  · exact a_sub U x k0
  · rw [Eij_comm]; exact b_sub U k0 x

end Gen

end EFXMultigraph.GB

namespace EFXMultigraph.GB

open EFXMultigraph

section Pw

variable {n m : ℕ}

lemma inter_E_eq (Γ : Multigraph n m) (i : Fin n) (S : Finset (Fin m)) :
    S ∩ Γ.E i = Finset.univ.biUnion (fun j => S ∩ Γ.Eij i j) := by
  ext g
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_E, mem_Eij]
  constructor
  · rintro ⟨hS, hi⟩
    obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.mp hi
    exact ⟨j, hS, hj⟩
  · rintro ⟨j, hS, hj⟩
    exact ⟨hS, by rw [hj]; exact Sym2.mem_mk_left _ _⟩

/-- Piecewise comparison over the edge classes `E_{i,j}` (iterated Observation 2.1). -/
lemma pw (I : MultigraphInstance n m) (i : Fin n) (hi : IsCancelable (I.v i))
    (S T : Finset (Fin m))
    (h : ∀ j, I.v i (S ∩ I.graph.Eij i j) ≤ I.v i (T ∩ I.graph.Eij i j)) :
    I.v i S ≤ I.v i T := by
  rw [I.supported i S, I.supported i T, inter_E_eq, inter_E_eq]
  have key : ∀ J : Finset (Fin n), I.v i (J.biUnion fun j => S ∩ I.graph.Eij i j) ≤
      I.v i (J.biUnion fun j => T ∩ I.graph.Eij i j) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj ih =>
      rw [Finset.biUnion_insert, Finset.biUnion_insert]
      refine observation_2_1 I.toFairDivisionInstance i hi _ _ _ _ (h j) ih ?_
      rw [Finset.disjoint_left]
      intro g hg hg'
      have hgE : g ∈ I.graph.Eij i j := by
        rcases Finset.mem_union.mp hg with h | h <;> exact (Finset.mem_inter.mp h).2
      obtain ⟨j', hj', hg2⟩ : ∃ j' ∈ J, g ∈ I.graph.Eij i j' := by
        simp only [Finset.mem_union, Finset.mem_biUnion] at hg'
        rcases hg' with ⟨j', h1, h2⟩ | ⟨j', h1, h2⟩ <;> exact ⟨j', h1, (Finset.mem_inter.mp h2).2⟩
      have hne : j ≠ j' := fun e => hj (e ▸ hj')
      exact Finset.disjoint_left.mp (Eij_disj hne) hgE hg2
  exact key _

variable {I : MultigraphInstance n m}

lemma Aset_inter (U : UnitBundles I) (X : Alloc n m) (r j : Fin n) (hj : j ≠ r) :
    Aset U X r ∩ I.graph.Eij r j =
      if X r ∩ I.graph.Eij r j = ∅ then
        (if X j ∩ I.graph.Eij r j = ∅ then U.a r j else I.graph.Eij r j \ X j) else ∅ := by
  ext g
  constructor
  · intro hg
    obtain ⟨hA, hE⟩ := Finset.mem_inter.mp hg
    simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hA
    rcases hA with ⟨j', ⟨-, h1, h2⟩, hga⟩ | ⟨j', ⟨-, h1, h2⟩, hga⟩
    · have hgE' : g ∈ I.graph.Eij r j' := a_sub U r j' hga
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj hne) hgE' hE
      subst this
      simp [h1, h2, hga]
    · have hgE' : g ∈ I.graph.Eij r j' := (Finset.mem_sdiff.mp hga).1
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj hne) hgE' hE
      subst this
      rw [if_pos h1, if_neg (Finset.nonempty_iff_ne_empty.mp h2)]
      exact hga
  · intro hg
    split_ifs at hg with h1 h2
    · refine Finset.mem_inter.mpr ⟨?_, a_sub U r j hg⟩
      simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inl ⟨j, ⟨hj, h1, h2⟩, hg⟩
    · refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_sdiff.mp hg).1⟩
      simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨j, ⟨hj, h1, Finset.nonempty_iff_ne_empty.mpr h2⟩, hg⟩
    · simp at hg

end Pw

end EFXMultigraph.GB

namespace EFXMultigraph.GU

open EFXMultigraph EFXMultigraph.GB

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

/-- Unfolded membership in `A_p(X)`. -/
lemma mem_Aset {X : Alloc n m} {p : Fin n} {g : Fin m} (hg : g ∈ Aset U X p) :
    ∃ j, j ≠ p ∧ g ∈ I.graph.Eij p j ∧ X p ∩ I.graph.Eij p j = ∅ ∧ g ∉ X j := by
  simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_sdiff] at hg
  rcases hg with ⟨j, ⟨h1, h2, h3⟩, hga⟩ | ⟨j, ⟨h1, h2, -⟩, hgE, hgX⟩
  · refine ⟨j, h1, a_sub U p j hga, h2, fun hX => ?_⟩
    have : g ∈ X j ∩ I.graph.Eij p j := Finset.mem_inter.2 ⟨hX, a_sub U p j hga⟩
    rw [h3] at this; simp at this
  · exact ⟨j, h1, hgE, h2, hgX⟩

lemma Aset_sub_E (X : Alloc n m) (p : Fin n) : Aset U X p ⊆ I.graph.E p := by
  intro g hg
  obtain ⟨j, -, hgE, -⟩ := mem_Aset U hg
  exact Eij_subset_E _ p j hgE

lemma Aset_disj {X : Alloc n m} (hO : IsOrientation I.graph X) (p y : Fin n) :
    Disjoint (Aset U X p) (X y) := by
  rw [Finset.disjoint_left]; intro g hg hgy
  obtain ⟨j, -, hgE, h0, hgj⟩ := mem_Aset U hg
  rcases holder hO hgE hgy with rfl | rfl
  · have : g ∈ X y ∩ I.graph.Eij y j := Finset.mem_inter.2 ⟨hgy, hgE⟩
    rw [h0] at this; simp at this
  · exact hgj hgy

lemma unalloc_mono {X Y : Alloc n m} (h : ∀ x, X x ⊆ Y x) {C : Finset (Fin m)}
    (hC : Disjoint C (allocated Y)) : Disjoint C (allocated X) := by
  refine Finset.disjoint_of_subset_right ?_ hC
  intro g hg; rw [mem_allocated] at hg ⊢; obtain ⟨y, hy⟩ := hg; exact ⟨y, h y hy⟩

lemma holds_congr {X Y : Alloc n m} {x : Fin n} (h : Y x = X x) (j : Fin n) (B : Finset (Fin m)) :
    Holds I.graph Y x j B ↔ Holds I.graph X x j B := by
  unfold Holds; rw [h]

lemma resents_congr {X Y : Alloc n m} {x : Fin n} (h : Y x = X x) (w : Fin n) :
    Resents U Y x w ↔ Resents U X x w := by
  unfold Resents; rw [h]

lemma sdiff_inter_eq (E S : Finset (Fin m)) : E \ S = E \ (S ∩ E) := by
  ext g; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- Adding `A_p(X)` to `X_p` keeps a unitary orientation unitary and an orientation. -/
lemma upd_orient {X : Alloc n m} (hO : IsOrientation I.graph X) (p : Fin n) :
    IsOrientation I.graph (Function.update X p (Aset U X p ∪ X p)) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = p
    · subst hx
      rw [Function.update_self, Function.update_of_ne (Ne.symm hxy)]
      exact Finset.disjoint_union_left.2 ⟨Aset_disj U hO x y, hO.1 hxy⟩
    by_cases hy : y = p
    · subst hy
      rw [Function.update_self, Function.update_of_ne hxy]
      exact (Finset.disjoint_union_left.2 ⟨Aset_disj U hO y x, hO.1 (Ne.symm hxy)⟩).symm
    rw [Function.update_of_ne hx, Function.update_of_ne hy]; exact hO.1 hxy
  · intro x
    by_cases hx : x = p
    · subst hx; rw [Function.update_self]
      exact Finset.union_subset (Aset_sub_E U X x) (hO.2 x)
    · rw [Function.update_of_ne hx]; exact hO.2 x

lemma upd_sub (X : Alloc n m) (p x : Fin n) : X x ⊆ Function.update X p (Aset U X p ∪ X p) x := by
  by_cases hx : x = p
  · subst hx; rw [Function.update_self]; exact Finset.subset_union_right
  · rw [Function.update_of_ne hx]

lemma upd_unitary {X : Alloc n m} (hO : IsOrientation I.graph X) (hU : IsUnitary U X) (p : Fin n) :
    IsUnitary U (Function.update X p (Aset U X p ∪ X p)) := by
  set Y := Function.update X p (Aset U X p ∪ X p) with hYdef
  intro x
  refine ⟨?_, fun B hB hd => (((hU x).2 B hB (unalloc_mono (upd_sub U X p) hd))).trans
    (mono (upd_sub U X p x))⟩
  intro j hjx
  by_cases hx : x = p
  · subst hx
    unfold Holds
    rw [hYdef, Function.update_self, Finset.union_inter_distrib_right]
    by_cases h0 : X x ∩ I.graph.Eij x j = ∅
    · rw [h0, Finset.union_empty, Aset_inter U X x j hjx, if_pos h0]
      split_ifs with h1
      · exact Or.inl rfl
      · rcases (hU j).1 x (Ne.symm hjx) with h | h | h <;> unfold Holds at h
        · right; left
          rw [sdiff_inter_eq, Eij_comm I.graph x j, h, b_eq]
        · left
          rw [sdiff_inter_eq, Eij_comm I.graph x j, h, Eij_comm I.graph j x, a_eq]
        · exact absurd (by rw [Eij_comm]; exact h) h1
    · rw [Aset_inter U X x j hjx, if_neg h0, Finset.empty_union]
      exact (hU x).1 j hjx
  · rw [holds_congr (Function.update_of_ne hx _ _), holds_congr (Function.update_of_ne hx _ _),
      holds_congr (Function.update_of_ne hx _ _)]
    exact (hU x).1 j hjx

end EFXMultigraph.GU
namespace EFXMultigraph.G4

open EFXMultigraph EFXMultigraph.GB EFXMultigraph.GU

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

theorem pre (hI : I.Cancelable) (X : Alloc n m) (k u v p q : Fin n) (hnd : [k, u, v].Nodup)
    (hH : IsHeightOne U X) (hk : ¬ IsResented U X k)
    (h3 : ∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k)
    (h4 : FP4 U X u v) (h5 : FP5 U X k u v)
    (hpq : MostResents U X p q) (hpk : p ≠ k)
    (hlt : I.v p (U.a p q) < I.v p (Aset U X p ∪ X p)) :
    IsHeightOne U (Function.update X p (Aset U X p ∪ X p)) ∧
      ∃ s t k : Fin n, [s, t, k].Nodup ∧
        IsSupportPair U (Function.update X p (Aset U X p ∪ X p)) s t ∧
        (∀ y, ¬ Resents U (Function.update X p (Aset U X p ∪ X p)) s y) ∧
        (∀ y, ¬ Resents U (Function.update X p (Aset U X p ∪ X p)) t y) ∧
        ¬ IsResented U (Function.update X p (Aset U X p ∪ X p)) k ∧
        (Possesses I.graph (Function.update X p (Aset U X p ∪ X p)) k t (U.a k t) →
          U.a k t = U.b t k) ∧
        ∀ j, Possesses I.graph (Function.update X p (Aset U X p ∪ X p)) k j (U.a k j) →
          U.a k j ≠ U.b j k →
          I.v j ((Aset U (Function.update X p (Aset U X p ∪ X p)) j \ I.graph.Eij j k) ∪ U.a k j) ≤
            I.v j ((Function.update X p (Aset U X p ∪ X p)) j) := by
  set Y := Function.update X p (Aset U X p ∪ X p) with hYdef
  have hO := hH.1.1
  have hU := hH.1.2.1
  have hYp : Y p = Aset U X p ∪ X p := by rw [hYdef, Function.update_self]
  have hYo : ∀ x, x ≠ p → Y x = X x := fun x hx => by rw [hYdef, Function.update_of_ne hx]
  have hsub : ∀ x, X x ⊆ Y x := upd_sub U X p
  have hpres : Resents U X p q := hpq.1
  have hqp : q ≠ p := Ne.symm hpres.1
  -- p resents nobody in Y
  have pY : ∀ w, ¬ Resents U Y p w := by
    rintro w ⟨hpw, hw⟩
    rw [hYp] at hw
    exact absurd (hw.trans_le (hpq.2 w (Ne.symm hpw))) (not_lt.2 hlt.le)
  have hsubR : ∀ x w, Resents U Y x w → Resents U X x w := by
    intro x w h
    by_cases hx : x = p
    · subst hx; exact absurd h (pY w)
    · exact (resents_congr U (hYo x hx) w).1 h
  have pnotres : ¬ IsResented U X p := fun ⟨w, hw⟩ => hH.2 w p q hw hpres
  have hfix : ∀ x w, Resents U Y x w → Y w = X w := by
    intro x w h
    have hwp : w ≠ p := by rintro rfl; exact pnotres ⟨x, hsubR x w h⟩
    exact hYo w hwp
  have hHY : IsHeightOne U Y :=
    heightOne_of_sub U hH (upd_orient U hO p) (upd_unitary U hO hU p) hsubR hfix
  have hup : u ≠ p := by rintro rfl; exact h4.1.2.1 q hpres
  have hqk : q ≠ k := by rintro rfl; exact hk ⟨p, hpres⟩
  have hYq : Y q = U.a q p := (hYo q hqp).trans (hH.1.2.2.2 p q hpres)
  have hkY : ¬ IsResented U Y k := fun ⟨w, hw⟩ => hk ⟨w, hsubR w k hw⟩
  have hYk : Y k = X k := hYo k (Ne.symm hpk)
  have hposs : ∀ j B, Possesses I.graph Y k j B ↔ Possesses I.graph X k j B := by
    intro j B; unfold Possesses; rw [holds_congr hYk]
  refine ⟨hHY, q, p, k, ?_, ⟨hqp, ?_, fun ⟨w, hw⟩ => pnotres ⟨w, hsubR w p hw⟩, Or.inl hYq⟩,
    fun y hy => hH.2 p q y hpres (hsubR q y hy), pY, hkY,
    fun h => h3 p (Ne.symm hup) ((hposs p _).1 h), ?_⟩
  · simp [hqp, hqk, hpk]
  · rintro ⟨w, hw⟩
    have hw' := hsubR w q hw
    have hwp : w ≠ p := by rintro rfl; exact pY q hw
    have e : U.a q w = U.a q p := by rw [← hH.1.2.2.2 w q hw', ← hH.1.2.2.2 p q hpres]
    exact no_resent_empty U hO hU (hH.1.2.2.2 p q hpres) (e ▸ a_eq_empty U hwp e) hpres
  · intro j hj hne
    have hju : j = u := by
      by_contra hju; exact hne (h3 j hju ((hposs j _).1 hj))
    subst hju
    obtain ⟨hwmr, -⟩ := h4
    have hku : k ≠ j := by intro h; simp [h] at hnd
    have hkv : k ≠ v := by intro h; simp [h] at hnd
    have hjv : j ≠ v := by intro h; simp [h] at hnd
    rw [hYo j hup]
    refine le_trans ?_ h5
    apply pw I j (hI j)
    intro c
    by_cases hcj : c = j
    · subst hcj; rw [Eij_self, Finset.inter_empty, Finset.inter_empty]
    by_cases hck : c = k
    · subst hck
      have h1 : ((Aset U Y j \ I.graph.Eij j c) ∪ U.a c j) ∩ I.graph.Eij j c ⊆ U.a c j := by
        intro g hg
        rcases Finset.mem_union.1 (Finset.mem_inter.1 hg).1 with h | h
        · exact absurd (Finset.mem_inter.1 hg).2 (Finset.mem_sdiff.1 h).2
        · exact h
      have h2 : U.a j c ⊆ ((Aset U X j \ (I.graph.Eij j v ∪ I.graph.Eij j c)) ∪ U.b v j ∪ U.a j c) ∩
          I.graph.Eij j c := fun g hg =>
        Finset.mem_inter.2 ⟨Finset.mem_union_right _ hg, a_sub U j c hg⟩
      exact (mono h1).trans ((le_max_left _ _).trans (U.balanced j c).1 |>.trans (mono h2))
    have hS : ((Aset U Y j \ I.graph.Eij j k) ∪ U.a k j) ∩ I.graph.Eij j c ⊆
        Aset U Y j ∩ I.graph.Eij j c := by
      intro g hg
      obtain ⟨hg1, hg2⟩ := Finset.mem_inter.1 hg
      rcases Finset.mem_union.1 hg1 with h | h
      · exact Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 h).1, hg2⟩
      · have : g ∈ I.graph.Eij j k := by rw [Eij_comm]; exact a_sub U k j h
        exact absurd hg2 (Finset.disjoint_left.1 (Eij_disj (Ne.symm hck)) this)
    refine (mono hS).trans ?_
    by_cases hcv : c = v
    · subst hcv
      have hT : U.b c j ⊆ ((Aset U X j \ (I.graph.Eij j c ∪ I.graph.Eij j k)) ∪ U.b c j ∪ U.a j k) ∩
          I.graph.Eij j c := fun g hg =>
        Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hg),
          by rw [Eij_comm]; exact b_sub U c j hg⟩
      refine le_trans ?_ (mono hT)
      by_cases h0 : (X j ∩ I.graph.Eij j c).Nonempty
      · have : Aset U Y j ∩ I.graph.Eij j c = ∅ := by
          rw [Aset_inter U Y j c hcj, hYo j hup, if_neg (Finset.nonempty_iff_ne_empty.1 h0)]
        rw [this]; exact v_empty_le _ _
      · rw [Finset.not_nonempty_iff_eq_empty] at h0
        have ha : U.a j c = ∅ := by
          rw [← h0, hwmr.2.2.1, Finset.inter_eq_left.2 (a_sub U j c)]
        have hb : U.b j c = I.graph.Eij j c := by rw [b_eq, ha, Finset.sdiff_empty]
        refine le_trans (mono (Finset.inter_subset_right.trans hb.symm.subset)) ?_
        exact (U.balanced j c).2.trans (min_le_right _ _)
    · have hT : Aset U X j ∩ I.graph.Eij j c ⊆
          ((Aset U X j \ (I.graph.Eij j v ∪ I.graph.Eij j k)) ∪ U.b v j ∪ U.a j k) ∩
            I.graph.Eij j c := by
        intro g hg
        obtain ⟨hg1, hg2⟩ := Finset.mem_inter.1 hg
        refine Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.2 ⟨hg1, ?_⟩)), hg2⟩
        rw [Finset.mem_union]; rintro (h | h)
        · exact Finset.disjoint_left.1 (Eij_disj hcv) hg2 h
        · exact Finset.disjoint_left.1 (Eij_disj hck) hg2 h
      refine le_trans ?_ (mono hT)
      rw [Aset_inter U Y j c hcj, Aset_inter U X j c hcj, hYo j hup]
      by_cases h0 : X j ∩ I.graph.Eij j c = ∅
      · rw [if_pos h0, if_pos h0]
        by_cases h1 : Y c ∩ I.graph.Eij j c = ∅
        · have h2 : X c ∩ I.graph.Eij j c = ∅ :=
            Finset.subset_empty.1 (h1 ▸ Finset.inter_subset_inter_right (hsub c))
          rw [if_pos h1, if_pos h2]
        · rw [if_neg h1]
          by_cases h2 : X c ∩ I.graph.Eij j c = ∅
          · rw [if_pos h2]
            have hcp : c = p := by
              by_contra hcp; rw [hYo c hcp] at h1; exact h1 h2
            subst hcp
            have hpc : X c ∩ I.graph.Eij c j = ∅ := by rw [Eij_comm]; exact h2
            have hjc : X j ∩ I.graph.Eij c j = ∅ := by rw [Eij_comm]; exact h0
            have ha : U.a c j ⊆ Y c := by
              rw [hYp]; intro g hg
              have : g ∈ Aset U X c ∩ I.graph.Eij c j := by
                rw [Aset_inter U X c j (Ne.symm hcj), if_pos hpc,
                  if_pos hjc]; exact hg
              exact Finset.mem_union_left _ (Finset.mem_inter.1 this).1
            have hsd : I.graph.Eij j c \ Y c ⊆ U.b c j := by
              intro g hg
              obtain ⟨hgE, hgY⟩ := Finset.mem_sdiff.1 hg
              rw [b_eq]; refine Finset.mem_sdiff.2 ⟨by rw [Eij_comm]; exact hgE, fun h => hgY (ha h)⟩
            exact (mono hsd).trans ((le_max_right _ _).trans (U.balanced j c).1)
          · rw [if_neg h2]
            exact mono (Finset.sdiff_subset_sdiff (le_refl _) (hsub c))
      · rw [if_neg h0, if_neg h0]

end EFXMultigraph.G4
namespace EFXMultigraph.G4

open EFXMultigraph EFXMultigraph.GB

noncomputable def AsetR {n m : ℕ} (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

def G1P {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) : Prop :=
  IsHeightOne U X ∧ ∃ s t k : Fin n, [s, t, k].Nodup ∧ IsSupportPair U X s t ∧
    (∀ y, ¬ Resents U X s y) ∧ (∀ y, ¬ Resents U X t y) ∧ ¬ IsResented U X k ∧
    (Possesses I.graph X k t (U.a k t) → U.a k t = U.b t k) ∧
    ∀ j, Possesses I.graph X k j (U.a k j) → U.a k j ≠ U.b j k →
      I.v j ((Aset U X j \ I.graph.Eij j k) ∪ U.a k j) ≤ I.v j (X j)

theorem main_thm :
    PolyTimeEFXFrom fun n m I U X =>
      ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP1 U X ∧ FP2 U X k ∧
        (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
        FP4 U X u v ∧ FP5 U X k u v ∧
        ∃ p q : Fin n, Resents U X p q ∧ p ≠ k ∧ MostResents U X p q ∧
          I.v p (U.a p q) < I.v p (Aset U X p ∪ X p) := by
  obtain ⟨A, pA, hA⟩ := lemma_G_1_core_v2
  have h4 : PolyTimeEFXFrom4 (fun n m I U X p q _ _ =>
      G1P U (Function.update X p (Aset U X p ∪ X p))) :=
    ⟨fun n m Γ a b X p q _ _ => A n m Γ a b (Function.update X p (AsetR Γ a X p ∪ X p)), pA,
      fun n m I U X p q _ _ hI hP => hA n m I U _ hI hP⟩
  refine (PolyTimeEFXFrom4.exists h4).mono ?_
  rintro n m I U X hI ⟨k, u, v, hnd, h1, h2, h3, h4, h5, p, q, -, hpk, hpq, hlt⟩
  exact ⟨p, q, p, p, pre U hI X k u v p q hnd h1 h2.1 h3 h4 h5 hpq hpk hlt⟩

end EFXMultigraph.G4

theorem solution :
    EFXMultigraph.PolyTimeEFXFrom fun n m I U X =>
      ∃ k u v : Fin n, [k, u, v].Nodup ∧ EFXMultigraph.FP1 U X ∧ EFXMultigraph.FP2 U X k ∧
        (∀ p, p ≠ u → EFXMultigraph.Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
        EFXMultigraph.FP4 U X u v ∧ EFXMultigraph.FP5 U X k u v ∧
        ∃ p q : Fin n, EFXMultigraph.Resents U X p q ∧ p ≠ k ∧ EFXMultigraph.MostResents U X p q ∧
          I.v p (U.a p q) < I.v p (EFXMultigraph.Aset U X p ∪ X p) :=
  EFXMultigraph.G4.main_thm
