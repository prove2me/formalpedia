-- Prove2me | solution 1 for EFXMultigraph.lemma_G_6_poly_v3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:27:48.398648+00:00
-- url     : https://prove2.me/submissions/c21b9634-a73f-4610-8461-6c122f3cb8fd

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_8d.hex_97.Thm_EFXMultigraph_reduceTrees_poly
import Theorems.hex_d7.hex_1c.Thm_EFXMultigraph_lemma_G_3_step
import Theorems.hex_a3.hex_65.Thm_EFXMultigraph_lemma_G_4_v2
import Theorems.hex_f9.hex_a9.Thm_EFXMultigraph_lemma_G_5_v2
import Theorems.hex_e1.hex_38.Thm_EFXMultigraph_lemma_D_2_ne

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

namespace EFXMultigraph.G6

open EFXMultigraph EFXMultigraph.GB

variable {n m : ℕ}

noncomputable def AsetG (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

lemma AsetG_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i : Fin n) :
    AsetG I.graph U.a X i = Aset U X i := rfl

noncomputable def BsetG (b : Fin n → Fin n → Finset (Fin m)) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i).biUnion fun j => b j i

noncomputable def f1G (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i j k : Fin n) : Alloc n m :=
  fun r =>
    if r = k then a k j ∪ (BsetG b k \ Γ.Eij k j)
    else if r = j then a j i
    else if r = i then ∅
    else if X r ⊆ Γ.Eij r k then a r k
    else X r

lemma f1G_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i j k : Fin n) :
    f1G I.graph U.a U.b X i j k = f1Assign U X i j k := rfl

def ResW (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (x y : Fin n) : Prop := x ≠ y ∧ w x (X x) < w x (a x y)

noncomputable def DW (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (w : Fin n → Finset (Fin m) → ℝ) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun y => ∃ x, ResW a X w x y).biUnion fun j => b j i

def MostW (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (x y : Fin n) : Prop := ResW a X w x y ∧ ∀ j, j ≠ x → w x (a x j) ≤ w x (a x y)

def WMRW (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (j i : Fin n) : Prop :=
  (¬ ∃ x, ResW a X w x j) ∧ (∀ z, ¬ ResW a X w i z) ∧ X i = a i j ∧ ∀ l, w j (a j l) ≤ w j (a j i)

noncomputable def L1 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).flatMap fun x => (List.finRange n).flatMap fun y =>
    [(x, X x), (x, a x y), (x, AsetG Γ a X x ∪ X x), (x, AsetG Γ a X x ∪ b y x)]

noncomputable def L2 (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (w : Fin n → Finset (Fin m) → ℝ) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).flatMap fun x => (List.finRange n).flatMap fun y =>
    [(x, a y x ∪ DW a b X w x), (x, a x y ∪ DW a b X w x)]

lemma L1_length (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (L1 Γ a b X).length = n * (n * 4) := by
  simp [L1, List.length_flatMap, List.sum_replicate]

lemma L2_length (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (w : Fin n → Finset (Fin m) → ℝ) : (L2 a b X w).length = n * (n * 2) := by
  simp [L2, List.length_flatMap, List.sum_replicate]

section W

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma w1_mem (x y : Fin n) (z : Fin n × Finset (Fin m))
    (hz : z ∈ [(x, X x), (x, U.a x y), (x, AsetG I.graph U.a X x ∪ X x),
      (x, AsetG I.graph U.a X x ∪ U.b y x)]) :
    OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v z.1 z.2 = I.v z.1 z.2 :=
  OracleProg.restrictTo_of_mem (List.mem_flatMap.mpr ⟨x, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨y, List.mem_finRange _, hz⟩⟩)

lemma w1X (x : Fin n) : OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v x (X x) = I.v x (X x) :=
  w1_mem U X x x (x, X x) (by simp)

lemma w1a (x y : Fin n) :
    OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v x (U.a x y) = I.v x (U.a x y) :=
  w1_mem U X x y (x, U.a x y) (by simp)

lemma w1A (x : Fin n) :
    OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v x (Aset U X x ∪ X x) =
      I.v x (Aset U X x ∪ X x) :=
  w1_mem U X x x (x, AsetG I.graph U.a X x ∪ X x) (by simp)

lemma w1Ab (x y : Fin n) :
    OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v x (Aset U X x ∪ U.b y x) =
      I.v x (Aset U X x ∪ U.b y x) :=
  w1_mem U X x y (x, AsetG I.graph U.a X x ∪ U.b y x) (by simp)

lemma ResW_iff (x y : Fin n) :
    ResW U.a X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) x y ↔ Resents U X x y := by
  simp only [ResW, Resents, w1X, w1a]

lemma DW_eq (i : Fin n) :
    DW U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) i = Dset U X i := by
  unfold DW Dset resentedSet IsResented
  congr 1; ext y; simp [ResW_iff]

lemma MostW_iff (x y : Fin n) :
    MostW U.a X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) x y ↔ MostResents U X x y := by
  simp only [MostW, MostResents, ResW_iff, w1a]

lemma WMRW_iff (j i : Fin n) :
    WMRW U.a X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) j i ↔
      WeakMostResents U X j i := by
  simp only [WMRW, WeakMostResents, ResW_iff, w1a, IsResented]

lemma w2_mem (w : Fin n → Finset (Fin m) → ℝ) (x y : Fin n) (z : Fin n × Finset (Fin m))
    (hz : z ∈ [(x, U.a y x ∪ DW U.a U.b X w x), (x, U.a x y ∪ DW U.a U.b X w x)]) :
    OracleProg.restrictTo (L2 U.a U.b X w) I.v z.1 z.2 = I.v z.1 z.2 :=
  OracleProg.restrictTo_of_mem (List.mem_flatMap.mpr ⟨x, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨y, List.mem_finRange _, hz⟩⟩)

lemma w2a1 (x y : Fin n) :
    OracleProg.restrictTo (L2 U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)) I.v x
        (U.a y x ∪ DW U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) x) =
      I.v x (U.a y x ∪ Dset U X x) := by
  have h := w2_mem U X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) x y
    (x, U.a y x ∪ DW U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) x) (by simp)
  simp only at h; rw [h, DW_eq]

lemma w2a2 (x y : Fin n) :
    OracleProg.restrictTo (L2 U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)) I.v x
        (U.a x y ∪ DW U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) x) =
      I.v x (U.a x y ∪ Dset U X x) := by
  have h := w2_mem U X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) x y
    (x, U.a x y ∪ DW U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v) x) (by simp)
  simp only at h; rw [h, DW_eq]

end W

end EFXMultigraph.G6

namespace EFXMultigraph.G6

open EFXMultigraph

variable {n m : ℕ}

abbrev ChooseT (n m : ℕ) := Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
  (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → OracleProg n m (Finset (Fin m))

abbrev RTT (n m : ℕ) := Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
  (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → OracleProg n m (Alloc n m)

abbrev AET (n m : ℕ) := Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
  (Fin n → Fin n → Finset (Fin m)) → Alloc n m → OracleProg n m (Alloc n m)

noncomputable def runF1 (C : ChooseT n m) (RT : RTT n m) (Γ : Multigraph n m)
    (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (i j k : Fin n) :
    OracleProg n m (Alloc n m) :=
  OracleProg.bind (C Γ a b (f1G Γ a b X i j k) i) fun B =>
    RT Γ a b (Function.update (f1G Γ a b X i j k) i B) i

def stopW (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (k : Fin n)
    (w1 w2 : Fin n → Finset (Fin m) → ℝ) : Prop :=
  (∃ p q, MostW a X w1 p q ∧ p ≠ k ∧ w1 p (a p q) < w1 p (AsetG Γ a X p ∪ X p)) ∨
  (∃ r, ResW a X w1 k r ∧ w1 r (X r) < w1 r (AsetG Γ a X r ∪ b k r)) ∨
  (∃ r j i, ResW a X w1 k r ∧ WMRW a X w1 j i ∧ j ≠ k ∧ w1 r (X r) < w2 r (a j r ∪ DW a b X w1 r))

def viol7W (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (k : Fin n)
    (w1 w2 : Fin n → Finset (Fin m) → ℝ) (j i : Fin n) : Prop :=
  MostW a X w1 j i ∧ j ≠ k ∧ w1 k (X k) < w2 k (a j k ∪ DW a b X w1 k) ∧
    ¬ Possesses Γ X k j (a k j)

def initW (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (w1 w2 : Fin n → Finset (Fin m) → ℝ) (j k i : Fin n) : Prop :=
  MostW a X w1 j i ∧ (¬ ∃ x, ResW a X w1 x k) ∧ k ≠ j ∧ ¬ Possesses Γ X k j (a k j) ∧
    w1 k (X k) < w2 k (a k j ∪ DW a b X w1 k)

noncomputable def stepG (C : ChooseT n m) (RT : RTT n m) (Γ : Multigraph n m)
    (a b : Fin n → Fin n → Finset (Fin m)) (s : Alloc n m × Fin n) :
    OracleProg n m (Option (Alloc n m × Fin n)) :=
  OracleProg.bind (OracleProg.ask (L1 Γ a b s.1)) fun w1 =>
  OracleProg.bind (OracleProg.ask (L2 a b s.1 w1)) fun w2 =>
  if stopW Γ a b s.1 s.2 w1 w2 then OracleProg.ret none
  else if h : ∃ j i, viol7W Γ a b s.1 s.2 w1 w2 j i then
    OracleProg.bind (runF1 C RT Γ a b s.1 h.choose_spec.choose h.choose s.2)
      fun X' => OracleProg.ret (some (X', s.2))
  else OracleProg.ret none

noncomputable def initG (C : ChooseT n m) (RT : RTT n m) (Γ : Multigraph n m)
    (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    OracleProg n m (Option (Alloc n m × Fin n)) :=
  OracleProg.bind (OracleProg.ask (L1 Γ a b X)) fun w1 =>
  OracleProg.bind (OracleProg.ask (L2 a b X w1)) fun w2 =>
  if h : ∃ j k i, initW Γ a b X w1 w2 j k i then
    OracleProg.bind (runF1 C RT Γ a b X h.choose_spec.choose_spec.choose h.choose
      h.choose_spec.choose) fun X' => OracleProg.ret (some (X', h.choose_spec.choose))
  else OracleProg.ret none

noncomputable def finG (AE : AET n m) (pE : ℕ) (Γ : Multigraph n m)
    (a b : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.limit pE (AE Γ a b Y)) fun r => match r with
    | none => OracleProg.ret Y
    | some Z => OracleProg.bind (verifyEFX Z) fun ok =>
        if ok then OracleProg.ret Z else OracleProg.ret Y

noncomputable def progG (C : ChooseT n m) (RT : RTT n m) (AE : AET n m) (pE : ℕ)
    (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    OracleProg n m (Alloc n m) :=
  OracleProg.bind (initG C RT Γ a b X) fun o => match o with
    | none => OracleProg.ret X
    | some s => OracleProg.bind (OracleProg.loop (stepG C RT Γ a b) (n + 2) s)
        fun s' => finG AE pE Γ a b s'.1

end EFXMultigraph.G6

namespace EFXMultigraph.G6

open EFXMultigraph EFXMultigraph.GB

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

lemma swapA (hI : I.Cancelable) (X : Alloc n m) {j r : Fin n} (hj : ¬ IsResented U X j) :
    I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (U.a r j ∪ Dset U X r) := by
  have hS : U.a j r ∪ U.a r j ⊆ I.graph.Eij r j :=
    Finset.union_subset (by rw [Eij_comm]; exact a_sub U j r) (a_sub U r j)
  have hdisj : Disjoint (U.a j r ∪ U.a r j) (Dset U X r ∪ Dset U X r) := by
    rw [Finset.union_self, Finset.disjoint_left]
    intro g hg hgD
    simp only [Dset, Finset.mem_biUnion, resentedSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hgD
    obtain ⟨y, hy, hgy⟩ := hgD
    have hyj : y ≠ j := fun e => hj (e ▸ hy)
    have hgE : g ∈ I.graph.Eij r y := by rw [Eij_comm]; exact b_sub U y r hgy
    exact Finset.disjoint_left.1 (Eij_disj hyj.symm) (hS hg) hgE
  exact observation_2_1 I.toFairDivisionInstance r (hI r) _ _ _ _
    ((le_max_left _ _).trans (U.balanced r j).1) le_rfl hdisj

lemma notres_of_res {X : Alloc n m} (hH : IsHeightOne U X) {j i : Fin n} (h : Resents U X j i) :
    ¬ IsResented U X j := fun ⟨x, hx⟩ => hH.2 x j i hx h

lemma exists_most (X : Alloc n m) {j i : Fin n} (h : Resents U X j i) :
    ∃ i', MostResents U X j i' := by
  obtain ⟨i', hi', hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun l => l ≠ j)
    (fun l => I.v j (U.a j l)) ⟨i, by simp [h.1.symm]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' hmax
  exact ⟨i', ⟨Ne.symm hi', lt_of_lt_of_le h.2 (hmax i h.1.symm)⟩, fun l hl => hmax l hl⟩

def InvK (X : Alloc n m) (k : Fin n) : Prop :=
  ∃ u v : Fin n, [k, u, v].Nodup ∧ IsHeightOne U X ∧ ¬ IsResented U X k ∧
    (∀ x, x ≠ k → HoldsExactlyOneUnit U X x) ∧
    (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧
    FP4 U X u v ∧ FP5 U X k u v

def FP8ne (X : Alloc n m) (k : Fin n) : Prop :=
  ∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i → j ≠ k →
    I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)

def Done (X : Alloc n m) (k : Fin n) : Prop :=
  ((∃ p q, MostResents U X p q ∧ p ≠ k ∧ I.v p (U.a p q) < I.v p (Aset U X p ∪ X p)) ∨
   (∃ r, Resents U X k r ∧ I.v r (X r) < I.v r (Aset U X r ∪ U.b k r)) ∨
   (∃ r j i, Resents U X k r ∧ WeakMostResents U X j i ∧ j ≠ k ∧
      I.v r (X r) < I.v r (U.a j r ∪ Dset U X r))) ∨
  (FP6 U X k ∧ FP7 U X k ∧ FP8ne U X k)

def RR (s s' : Alloc n m × Fin n) : Prop :=
  s'.2 = s.2 ∧ I.v s.2 (s.1 s.2) < I.v s.2 (s'.1 s.2) ∧
    ∃ j, s'.1 s.2 = U.a s.2 j ∪ (Bset U s.2 \ I.graph.Eij s.2 j)

lemma inv_of_F1 {X X' : Alloc n m} {i j k : Fin n}
    (h : [k, j, i].Nodup ∧ IsHeightOne U X' ∧ ¬ IsResented U X' k ∧
      (∀ x, x ≠ k → HoldsExactlyOneUnit U X' x) ∧
      X' k = U.a k j ∪ (Bset U k \ I.graph.Eij k j) ∧ I.v k (X k) < I.v k (X' k) ∧
      FP4 U X' j i ∧ FP5 U X' k j i) :
    InvK U X' k := by
  obtain ⟨hnd, hH, hk, hone, hXk, -, h4, h5⟩ := h
  refine ⟨j, i, hnd, hH, hk, hone, fun p hpj hpos => ?_, h4, h5⟩
  have hpk : p ≠ k := by
    rintro rfl
    obtain ⟨g, hg⟩ := hpos.1
    have := a_sub U p p hg
    rw [Eij_self] at this; simp at this
  have h2 := hpos.2
  unfold Holds at h2
  rw [← h2, hXk]
  ext g
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨h | ⟨hB, -⟩, hE⟩
    · exact absurd hE (Finset.disjoint_left.1 (Eij_disj (Ne.symm hpj)) (a_sub U k j h))
    · have : g ∈ Bset U k ∩ I.graph.Eij k p := Finset.mem_inter.2 ⟨hB, hE⟩
      rw [Bset_inter U hpk] at this; exact this
  · intro hg
    have hE : g ∈ I.graph.Eij k p := by rw [Eij_comm]; exact b_sub U p k hg
    refine ⟨Or.inr ⟨?_, fun hj => ?_⟩, hE⟩
    · have : g ∈ Bset U k ∩ I.graph.Eij k p := by rw [Bset_inter U hpk]; exact hg
      exact (Finset.mem_inter.1 this).1
    · exact Finset.disjoint_left.1 (Eij_disj (Ne.symm hpj)) hj hE

lemma stop_iff (X : Alloc n m) (k : Fin n) :
    stopW I.graph U.a U.b X k (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)
      (OracleProg.restrictTo (L2 U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)) I.v) ↔
      ((∃ p q, MostResents U X p q ∧ p ≠ k ∧ I.v p (U.a p q) < I.v p (Aset U X p ∪ X p)) ∨
      (∃ r, Resents U X k r ∧ I.v r (X r) < I.v r (Aset U X r ∪ U.b k r)) ∨
      (∃ r j i, Resents U X k r ∧ WeakMostResents U X j i ∧ j ≠ k ∧
        I.v r (X r) < I.v r (U.a j r ∪ Dset U X r))) := by
  simp only [stopW, AsetG_eq, MostW_iff, ResW_iff, WMRW_iff, w1a, w1A, w1Ab, w1X, w2a1]

lemma viol_iff (X : Alloc n m) (k j i : Fin n) :
    viol7W I.graph U.a U.b X k (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)
      (OracleProg.restrictTo (L2 U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)) I.v)
      j i ↔
      MostResents U X j i ∧ j ≠ k ∧ I.v k (X k) < I.v k (U.a j k ∪ Dset U X k) ∧
        ¬ Possesses I.graph X k j (U.a k j) := by
  simp only [viol7W, MostW_iff, w1X, w2a1]

lemma init_iff (X : Alloc n m) (j k i : Fin n) :
    initW I.graph U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)
      (OracleProg.restrictTo (L2 U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)) I.v)
      j k i ↔
      MostResents U X j i ∧ ¬ IsResented U X k ∧ k ≠ j ∧ ¬ Possesses I.graph X k j (U.a k j) ∧
        I.v k (X k) < I.v k (U.a k j ∪ Dset U X k) := by
  simp only [initW, MostW_iff, ResW_iff, w1X, w2a2, IsResented]

section Prog

variable {C : ChooseT n m} {RT : RTT n m} {cC cRT : ℕ}

lemma runF1_spec (hI : I.Cancelable)
    (hC : ∀ (Y : Alloc n m) (i : Fin n), IsChoose U Y i ((C I.graph U.a U.b Y i).eval I.v) ∧
      (C I.graph U.a U.b Y i).queries I.v ≤ cC)
    (hRT : ∀ (Y : Alloc n m) (h0 : Fin n),
      (∀ len Xs roots, ReduceTreesPrefix U Y h0 len Xs roots → len ≤ n) →
      (∀ len Xs roots, ReduceTreesPrefix U Y h0 len Xs roots →
        TreeHeightGtOne U (Xs len) (roots len) →
          ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) →
      (∃ len, ReduceTreesRun U Y h0 ((RT I.graph U.a U.b Y h0).eval I.v) len) ∧
        (RT I.graph U.a U.b Y h0).queries I.v ≤ cRT)
    {X : Alloc n m} {i j k : Fin n}
    (hH : IsHeightOne U X) (hkj : k ≠ j) (hji : MostResents U X j i)
    (hk : ¬ IsResented U X k) (hlt : I.v k (X k) < I.v k (U.a k j ∪ Dset U X k))
    (hposs : ¬ Possesses I.graph X k j (U.a k j))
    (hone : ∀ x, x ≠ k → HoldsAtMostOneUnit U X x)
    (hprop : ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q)) :
    (∀ X', (runF1 C RT I.graph U.a U.b X i j k).eval I.v = X' →
      [k, j, i].Nodup ∧ IsHeightOne U X' ∧ ¬ IsResented U X' k ∧
      (∀ x, x ≠ k → HoldsExactlyOneUnit U X' x) ∧
      X' k = U.a k j ∪ (Bset U k \ I.graph.Eij k j) ∧ I.v k (X k) < I.v k (X' k) ∧
      FP4 U X' j i ∧ FP5 U X' k j i) ∧
    (runF1 C RT I.graph U.a U.b X i j k).queries I.v ≤ cC + cRT := by
  simp only [runF1, OracleProg.eval_bind, OracleProg.queries_bind, f1G_eq]
  obtain ⟨hB, hq1⟩ := hC (f1Assign U X i j k) i
  have hst := lemma_G_3_step I hI U X i j k hH hkj hji hk hlt hposs hone hprop _ hB
  obtain ⟨⟨len, hrun⟩, hq2⟩ := hRT _ i hst.1 hst.2.1
  refine ⟨fun X' hX' => ?_, by omega⟩
  subst hX'
  exact hst.2.2 _ len hrun

end Prog

end EFXMultigraph.G6

namespace EFXMultigraph.G6

open EFXMultigraph EFXMultigraph.GB

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

section Spec

variable {C : ChooseT n m} {RT : RTT n m} {cC cRT : ℕ}

lemma step_spec (hI : I.Cancelable)
    (hC : ∀ (Y : Alloc n m) (i : Fin n), IsChoose U Y i ((C I.graph U.a U.b Y i).eval I.v) ∧
      (C I.graph U.a U.b Y i).queries I.v ≤ cC)
    (hRT : ∀ (Y : Alloc n m) (h0 : Fin n),
      (∀ len Xs roots, ReduceTreesPrefix U Y h0 len Xs roots → len ≤ n) →
      (∀ len Xs roots, ReduceTreesPrefix U Y h0 len Xs roots →
        TreeHeightGtOne U (Xs len) (roots len) →
          ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) →
      (∃ len, ReduceTreesRun U Y h0 ((RT I.graph U.a U.b Y h0).eval I.v) len) ∧
        (RT I.graph U.a U.b Y h0).queries I.v ≤ cRT)
    (s : Alloc n m × Fin n) (hs : InvK U s.1 s.2) :
    (∀ s', (stepG C RT I.graph U.a U.b s).eval I.v = some s' → RR U s s' ∧ InvK U s'.1 s'.2) ∧
    ((stepG C RT I.graph U.a U.b s).eval I.v = none → Done U s.1 s.2) ∧
    (stepG C RT I.graph U.a U.b s).queries I.v ≤ n * (n * 4) + n * (n * 2) + (cC + cRT) := by
  rcases s with ⟨X, k⟩
  obtain ⟨u, v, hnd, hH, hk, hone, -, -, -⟩ := hs
  simp only [stepG, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.queries_bind,
    OracleProg.queries_ask, L1_length, L2_length]
  by_cases hst : stopW I.graph U.a U.b X k (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)
      (OracleProg.restrictTo (L2 U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)) I.v)
  · simp only [if_pos hst, OracleProg.eval_ret, OracleProg.queries_ret]
    exact ⟨fun s' h => by simp at h, fun _ => Or.inl ((stop_iff U X k).1 hst), by omega⟩
  simp only [if_neg hst]
  have hprop : ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q) := by
    intro p q _ hpk hmost
    by_contra hlt
    exact hst ((stop_iff U X k).2 (Or.inl ⟨p, q, hmost, hpk, not_le.1 hlt⟩))
  split_ifs with hv
  · obtain ⟨hmost, hjk, hlt, hposs⟩ := (viol_iff U X k _ _).1 hv.choose_spec.choose_spec
    have hlt' := lt_of_lt_of_le hlt (swapA U hI X (notres_of_res U hH hmost.1))
    obtain ⟨hres, hq⟩ := runF1_spec U hI hC hRT hH (Ne.symm hjk) hmost hk hlt' hposs
      (fun x hx => Or.inr (hone x hx)) hprop
    have hres' := hres _ rfl
    simp only [OracleProg.eval_bind, OracleProg.eval_ret, OracleProg.queries_bind,
      OracleProg.queries_ret]
    refine ⟨fun s' hs' => ?_, fun h => by simp at h, ?_⟩
    swap
    · exact le_of_le_of_eq (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hq 0) _) _)
        (by ring)
    obtain rfl := Option.some.inj hs'
    exact ⟨⟨rfl, hres'.2.2.2.2.2.1, _, hres'.2.2.2.2.1⟩, inv_of_F1 U hres'⟩
  · simp only [OracleProg.eval_ret, OracleProg.queries_ret]
    refine ⟨fun s' h => by simp at h, fun _ => Or.inr ⟨?_, ?_, ?_⟩, by omega⟩
    · intro r hkr
      by_contra hlt
      exact hst ((stop_iff U X k).2 (Or.inr (Or.inl ⟨r, hkr, not_le.1 hlt⟩)))
    · intro j i hji hjk
      by_contra hcon
      push Not at hcon
      obtain ⟨i', hi'⟩ := exists_most U X hji
      exact hv ⟨j, i', (viol_iff U X k j i').2 ⟨hi', hjk, hcon.1, hcon.2⟩⟩
    · intro r j i hkr hw hjk
      by_contra hlt
      exact hst ((stop_iff U X k).2 (Or.inr (Or.inr ⟨r, j, i, hkr, hw, hjk, not_le.1 hlt⟩)))

lemma init_spec (hI : I.Cancelable)
    (hC : ∀ (Y : Alloc n m) (i : Fin n), IsChoose U Y i ((C I.graph U.a U.b Y i).eval I.v) ∧
      (C I.graph U.a U.b Y i).queries I.v ≤ cC)
    (hRT : ∀ (Y : Alloc n m) (h0 : Fin n),
      (∀ len Xs roots, ReduceTreesPrefix U Y h0 len Xs roots → len ≤ n) →
      (∀ len Xs roots, ReduceTreesPrefix U Y h0 len Xs roots →
        TreeHeightGtOne U (Xs len) (roots len) →
          ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) →
      (∃ len, ReduceTreesRun U Y h0 ((RT I.graph U.a U.b Y h0).eval I.v) len) ∧
        (RT I.graph U.a U.b Y h0).queries I.v ≤ cRT)
    (X : Alloc n m) (hX : InMainCaseF U X) :
    (∃ s, (initG C RT I.graph U.a U.b X).eval I.v = some s ∧ InvK U s.1 s.2) ∧
    (initG C RT I.graph U.a U.b X).queries I.v ≤ n * (n * 4) + n * (n * 2) + (cC + cRT) := by
  obtain ⟨⟨⟨-, hone⟩, hH⟩, -, hnB, -, -, -, hF⟩ := hX
  obtain ⟨i0, j0, k0, hnd, hji, hk, hnp, hlt⟩ := hF
  obtain ⟨i1, hi1⟩ := exists_most U X hji
  have hkj : k0 ≠ j0 := by
    intro e; subst e
    simp at hnd
  have hex : ∃ j k i, initW I.graph U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)
      (OracleProg.restrictTo (L2 U.a U.b X (OracleProg.restrictTo (L1 I.graph U.a U.b X) I.v)) I.v)
      j k i := ⟨j0, k0, i1, (init_iff U X j0 k0 i1).2 ⟨hi1, hk, hkj, hnp, hlt⟩⟩
  have hprop : ∀ k, ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q) := by
    intro k p q hpq _ _
    exact le_of_lt (not_le.1 (fun hle => hnB ⟨q, p, hpq, hle⟩))
  simp only [initG, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.queries_bind,
    OracleProg.queries_ask, L1_length, L2_length, dif_pos hex]
  obtain ⟨hmost, hk', hkj', hnp', hlt'⟩ :=
    (init_iff U X _ _ _).1 hex.choose_spec.choose_spec.choose_spec
  obtain ⟨hres, hq⟩ := runF1_spec U hI hC hRT hH hkj' hmost hk' hlt' hnp'
    (fun x hx => hone x) (hprop _)
  simp only [OracleProg.eval_bind, OracleProg.eval_ret, OracleProg.queries_bind,
    OracleProg.queries_ret]
  exact ⟨⟨_, rfl, inv_of_F1 U (hres _ rfl)⟩, by omega⟩

end Spec

lemma fin_spec {AE : AET n m} {pE : ℕ} {PE : Prop} (Y : Alloc n m)
    (hAE : PE → IsCompleteEFX I.v ((AE I.graph U.a U.b Y).eval I.v) ∧
      (AE I.graph U.a U.b Y).queries I.v ≤ pE) :
    (IsCompleteEFX I.v ((finG AE pE I.graph U.a U.b Y).eval I.v) ∨
      ((finG AE pE I.graph U.a U.b Y).eval I.v = Y ∧ ¬ PE)) ∧
    (finG AE pE I.graph U.a U.b Y).queries I.v ≤ pE + (n + n * (n * m)) := by
  have hl := OracleProg.queries_limit_le I.v pE (AE I.graph U.a U.b Y)
  simp only [finG, OracleProg.eval_bind, OracleProg.queries_bind]
  cases hr : (OracleProg.limit pE (AE I.graph U.a U.b Y)).eval I.v with
  | none =>
    simp only [OracleProg.eval_ret, OracleProg.queries_ret]
    refine ⟨Or.inr ⟨by trivial, fun hP => ?_⟩, by omega⟩
    rw [OracleProg.eval_limit_of_le _ _ _ (hAE hP).2] at hr
    cases hr
  | some Z =>
    simp only [OracleProg.eval_bind, OracleProg.queries_bind, eval_verifyEFX, queries_verifyEFX]
    by_cases hZ : IsCompleteEFX I.v Z
    · simp only [hZ, decide_true, if_true, OracleProg.eval_ret, OracleProg.queries_ret]
      exact ⟨Or.inl (by first | trivial | exact hZ), by omega⟩
    · simp only [hZ, decide_false, Bool.false_eq_true, if_false, OracleProg.eval_ret,
        OracleProg.queries_ret]
      refine ⟨Or.inr ⟨by trivial, fun hP => ?_⟩, by omega⟩
      have := OracleProg.eval_limit_some _ _ _ _ hr
      exact hZ (this ▸ (hAE hP).1)

lemma chain_bound (s : Alloc n m × Fin n) :
    ∀ (f : ℕ → Alloc n m × Fin n) (len : ℕ), f 0 = s →
      (∀ i < len, RR U (f i) (f (i + 1))) → len < n + 2 := by
  intro f len _ hf
  have hk : ∀ i ≤ len, (f i).2 = (f 0).2 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [(hf i (by omega)).1, ih (by omega)]
  set k := (f 0).2
  have hmono : ∀ i i', i < i' → i' ≤ len → I.v k ((f i).1 k) < I.v k ((f i').1 k) := by
    intro i i' hii' hi'
    induction i' with
    | zero => omega
    | succ i' ih =>
      have hR := hf i' (by omega)
      have e : (f i').2 = k := hk i' (by omega)
      simp only [RR] at hR
      rw [e] at hR
      rcases Nat.lt_succ_iff_lt_or_eq.1 hii' with h | h
      · exact (ih h (by omega)).trans hR.2.1
      · subst h; exact hR.2.1
  have hex : ∀ t : Fin len, ∃ j : Fin n,
      (f (t.1 + 1)).1 k = U.a k j ∪ (Bset U k \ I.graph.Eij k j) := by
    intro t
    have hR := hf t.1 t.2
    simp only [RR] at hR
    rw [hk t.1 (by omega)] at hR
    exact hR.2.2
  let g : Fin len → Fin n := fun t => (hex t).choose
  have hinj : Function.Injective g := by
    intro t t' h
    have e1 := (hex t).choose_spec
    have e2 := (hex t').choose_spec
    have heq : (f (t.1 + 1)).1 k = (f (t'.1 + 1)).1 k := by
      rw [e1, e2]; simp only [g] at h; rw [h]
    by_contra hne
    have hne' : t.1 ≠ t'.1 := fun e => hne (Fin.ext e)
    rcases lt_or_gt_of_ne hne' with hl | hl
    · have := hmono (t.1 + 1) (t'.1 + 1) (by omega) (by omega)
      rw [heq] at this; exact lt_irrefl _ this
    · have := hmono (t'.1 + 1) (t.1 + 1) (by omega) (by omega)
      rw [heq] at this; exact lt_irrefl _ this
  have := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at this
  omega

end EFXMultigraph.G6

namespace EFXMultigraph.G6

open EFXMultigraph

theorem main_thm : PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP1 U Y ∧ FP2 U Y k ∧
          (∀ p, p ≠ u → Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧
          FP4 U Y u v ∧ FP5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
          (∀ r j i : Fin n, Resents U Y k r → WeakMostResents U Y j i → j ≠ k →
            I.v r (U.a j r ∪ Dset U Y r) ≤ I.v r (Y r))) := by
  obtain ⟨C, pC, hC⟩ := choose_poly
  obtain ⟨RT, pRT, hRT⟩ := reduceTrees_poly
  obtain ⟨AE, pA, hAE⟩ :=
    PolyTimeEFXFrom.or lemma_G_4_v2 (PolyTimeEFXFrom.or lemma_G_5_v2 lemma_D_2_ne)
  refine ⟨fun n m Γ a b X => progG (C n m) (RT n m) (AE n m) (pA.eval (n + m)) Γ a b X,
    (Polynomial.X + 3) * (6 * Polynomial.X ^ 2 + pC + pRT) + pA + Polynomial.X +
      Polynomial.X ^ 3, ?_⟩
  intro n m I U X hI hX
  have hC' : ∀ (Y : Alloc n m) (i : Fin n),
      IsChoose U Y i ((C n m I.graph U.a U.b Y i).eval I.v) ∧
        (C n m I.graph U.a U.b Y i).queries I.v ≤ pC.eval (n + m) := fun Y i => hC n m I U Y i
  have hRT' := fun (Y : Alloc n m) (h0 : Fin n) => hRT n m I U Y h0
  obtain ⟨⟨s0, hs0, hinv0⟩, hq0⟩ := init_spec U hI hC' hRT' X hX
  obtain ⟨hI1, hD1, -, hq1⟩ := OracleProg.loop_spec I.v (stepG (C n m) (RT n m) I.graph U.a U.b)
    (fun s => InvK U s.1 s.2) (fun s => Done U s.1 s.2) (RR U)
    (n * (n * 4) + n * (n * 2) + (pC.eval (n + m) + pRT.eval (n + m)))
    (fun s hs => (step_spec U hI hC' hRT' s hs).1)
    (fun s hs => (step_spec U hI hC' hRT' s hs).2.1)
    (fun s hs => (step_spec U hI hC' hRT' s hs).2.2) (n + 2) s0 hinv0 (chain_bound U s0)
  set sf := (OracleProg.loop (stepG (C n m) (RT n m) I.graph U.a U.b) (n + 2) s0).eval I.v
    with hsf
  have hfin := fin_spec U (AE := AE n m) (pE := pA.eval (n + m)) sf.1 (hAE n m I U sf.1 hI)
  simp only [progG, OracleProg.eval_bind, OracleProg.queries_bind, hs0]
  obtain ⟨u, v, hnd, hH, hk, hone, h3, h4, h5⟩ := hI1
  refine ⟨?_, ?_⟩
  · rcases hfin.1 with hE | ⟨heq, hnP⟩
    · exact Or.inl hE
    · rw [heq]
      rcases hD1 with hbad | ⟨h6, h7, h8⟩
      · exfalso; apply hnP
        rcases hbad with ⟨p, q, hmost, hpk, hlt⟩ | ⟨r, hkr, hlt⟩ | ⟨r, j, i, hkr, hw, hjk, hlt⟩
        · exact Or.inl ⟨sf.2, u, v, hnd, hH, ⟨hk, fun x hx => Or.inr (hone x hx)⟩, h3, h4, h5,
            p, q, hmost.1, hpk, hmost, hlt⟩
        · exact Or.inr (Or.inl ⟨sf.2, u, v, hnd, hH, hk, hone, h4.1, r, hkr, hlt⟩)
        · refine Or.inr (Or.inr ⟨hH, i, r, j, sf.2, hjk, hkr, hw, fun x hx => Or.inr (hone x hx), ?_⟩)
          rw [Finset.union_comm]
          exact lt_of_lt_of_le hlt (swapA U hI sf.1 hw.1)
      · exact Or.inr ⟨sf.2, u, v, hnd, hH, ⟨hk, fun x hx => Or.inr (hone x hx)⟩, h3, h4, h5,
          h6, h7, h8⟩
  · have hq2 := hfin.2
    have hpoly : Polynomial.eval (n + m) ((Polynomial.X + 3) * (6 * Polynomial.X ^ 2 + pC + pRT) +
        pA + Polynomial.X + Polynomial.X ^ 3 : Polynomial ℕ) =
        (n + m + 3) * (6 * (n + m) ^ 2 + pC.eval (n + m) + pRT.eval (n + m)) + pA.eval (n + m) +
          (n + m) + (n + m) ^ 3 := by simp
    rw [hpoly]
    set N := n + m with hNdef
    have hN : n ≤ N := by omega
    have h6 : n * (n * 4) + n * (n * 2) ≤ 6 * N ^ 2 := by nlinarith
    have h3' : n * (n * m) ≤ N ^ 3 := by
      have : n * (n * m) ≤ N * (N * N) := Nat.mul_le_mul hN (Nat.mul_le_mul hN (by omega))
      nlinarith
    set c := n * (n * 4) + n * (n * 2) + (pC.eval N + pRT.eval N) with hc
    set c' := 6 * N ^ 2 + pC.eval N + pRT.eval N with hc'
    have hcc : c ≤ c' := by omega
    have hmul : (n + 3) * c ≤ (N + 3) * c' := Nat.mul_le_mul (by omega) hcc
    have hsplit : (n + 3) * c = c + (n + 2) * c := by ring
    rw [← hsf]
    omega

end EFXMultigraph.G6

theorem solution :
    EFXMultigraph.PolyTimeFrom (fun n m I U X => EFXMultigraph.InMainCaseF U X)
      (fun n m I U X Y => EFXMultigraph.IsCompleteEFX I.v Y ∨
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ EFXMultigraph.FP1 U Y ∧ EFXMultigraph.FP2 U Y k ∧
          (∀ p, p ≠ u → EFXMultigraph.Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧
          EFXMultigraph.FP4 U Y u v ∧ EFXMultigraph.FP5 U Y k u v ∧ EFXMultigraph.FP6 U Y k ∧
          EFXMultigraph.FP7 U Y k ∧
          (∀ r j i : Fin n, EFXMultigraph.Resents U Y k r → EFXMultigraph.WeakMostResents U Y j i →
            j ≠ k → I.v r (U.a j r ∪ EFXMultigraph.Dset U Y r) ≤ I.v r (Y r))) :=
  EFXMultigraph.G6.main_thm
