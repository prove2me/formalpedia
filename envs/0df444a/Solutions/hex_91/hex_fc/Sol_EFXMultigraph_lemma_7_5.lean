-- Prove2me | solution 1 for EFXMultigraph.lemma_7_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:12:18.069483+00:00
-- url     : https://prove2.me/submissions/01e90747-3e51-49cb-b61e-d33bcb65a7d3

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_90.hex_56.Thm_EFXMultigraph_lemma_4_3g
import Theorems.hex_99.hex_70.Thm_EFXMultigraph_lemma_4_6g
import Theorems.hex_3e.hex_fb.Thm_EFXMultigraph_reduceTrees_progress_43g
import Theorems.hex_8d.hex_97.Thm_EFXMultigraph_reduceTrees_poly
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_fa.hex_7f.Thm_EFXMultigraph_lemma_7_4

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S7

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

end EFXMultigraph.S7
namespace EFXMultigraph.S7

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

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section U2

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

lemma disj_of_E {S T : Finset (Fin m)} {i j y : Fin n} (hS : S ⊆ I.graph.Eij i j)
    (hT : T ⊆ I.graph.E y) (hi : y ≠ i) (hj : y ≠ j) : Disjoint S T := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rcases mem_Eij_E (hS h1) (hT h2) with h | h
  · exact hi h
  · exact hj h

variable {X : Alloc n m} {s t p q : Fin n}

lemma pre_ne (hpre : U2Pre U X s t p q) :
    s ≠ t ∧ p ≠ q ∧ p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t :=
  ⟨hpre.2.1.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.1⟩

lemma Y_t : u2Assign U X t p q t = U.a t p ∪ (Bset U t \ I.graph.Eij t p) := by
  simp [u2Assign]

lemma Y_p (h : p ≠ t) : u2Assign U X t p q p = U.a p q := by
  simp [u2Assign, h]

lemma Y_q (h1 : q ≠ t) (h2 : q ≠ p) : u2Assign U X t p q q = ∅ := by
  simp [u2Assign, h1, h2]

lemma Y_o {j : Fin n} (h1 : j ≠ t) (h2 : j ≠ p) (h3 : j ≠ q) :
    u2Assign U X t p q j = if X j ⊆ I.graph.Eij j t then U.a j t else X j := by
  simp [u2Assign, h1, h2, h3]

lemma Yt_sub : U.a t p ∪ (Bset U t \ I.graph.Eij t p) ⊆ I.graph.E t :=
  Finset.union_subset ((a_sub U t p).trans (Eij_subset_E _ _ _))
    (Finset.sdiff_subset.trans (Bset_sub U t))

lemma Yt_inter {k : Fin n} (hkt : k ≠ t) (hkp : k ≠ p) :
    (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) ∩ I.graph.Eij t k = U.b k t := by
  rw [Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left (a_sub U t p) (Eij_disj (Ne.symm hkp))),
    Finset.empty_union, ← Bset_inter U hkt]
  ext g; simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun h3 => Finset.disjoint_left.1 (Eij_disj (Ne.symm hkp)) h3 h2⟩, h2⟩

lemma Yt_inter_p : (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) ∩ I.graph.Eij t p = U.a t p := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 (a_sub U t p)]
  have : (Bset U t \ I.graph.Eij t p) ∩ I.graph.Eij t p = ∅ := by
    ext g; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]; tauto
  rw [this, Finset.union_empty]

/-- The bundle of an agent outside `{t, p, q}` in `u2Assign`. -/
lemma Y_other (hpre : U2Pre U X s t p q) {j : Fin n} (h1 : j ≠ t) (h2 : j ≠ p) (h3 : j ≠ q) :
    (u2Assign U X t p q j = U.a j t ∧ I.v j (X j) ≤ I.v j (U.a j t)) ∨
      (u2Assign U X t p q j = X j ∧ Disjoint (X j) (I.graph.E t)) := by
  obtain ⟨k, hk, hX⟩ := hpre.2.2.2.2.2.2.2.1 j h1
  rw [Y_o U h1 h2 h3]
  split_ifs with hs
  · left; refine ⟨rfl, ?_⟩
    by_cases hkt : k = t
    · subst hkt
      rcases hX with h | h
      · rw [h]
      · rw [h]; exact le_trans (le_max_right _ _) (U.balanced j _).1
    · have : X j = ∅ := Finset.subset_empty.1 (fun g hg =>
        absurd (hs hg) (Finset.disjoint_left.1 (Eij_disj hkt) (single_sub U hX hg)))
      rw [this]; exact v_empty_le _ _
  · right; refine ⟨rfl, ?_⟩
    have hkt : k ≠ t := by rintro rfl; exact hs (single_sub U hX)
    exact Finset.disjoint_of_subset_left (single_sub U hX) (Eij_E_disj (Ne.symm h1) (Ne.symm hkt))

lemma Y_orient (hpre : U2Pre U X s t p q) : IsOrientation I.graph (u2Assign U X t p q) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  have hO := hpre.1.1.1
  have hYp := Y_p U (X := X) (q := q) hpt
  have hYq := Y_q U (X := X) (p := p) hqt (Ne.symm hpq)
  have hYt := Y_t U (X := X) (t := t) (p := p) (q := q)
  set Y := u2Assign U X t p q
  -- classification
  have cls : ∀ x, x = t ∨ x = p ∨ x = q ∨ (x ≠ t ∧ x ≠ p ∧ x ≠ q ∧ Y x = U.a x t) ∨
      (x ≠ t ∧ x ≠ p ∧ x ≠ q ∧ Y x = X x ∧ Disjoint (X x) (I.graph.E t)) := by
    intro x
    by_cases h1 : x = t; · exact Or.inl h1
    by_cases h2 : x = p; · exact Or.inr (Or.inl h2)
    by_cases h3 : x = q; · exact Or.inr (Or.inr (Or.inl h3))
    rcases Y_other U hpre h1 h2 h3 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h.1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h⟩)))
  have hsub : ∀ x, Y x ⊆ I.graph.E x := by
    intro x
    rcases cls x with rfl | rfl | rfl | ⟨-, -, -, h⟩ | ⟨-, -, -, h, -⟩
    · rw [hYt]; exact Yt_sub U
    · rw [hYp]; exact (a_sub U _ q).trans (Eij_subset_E _ _ _)
    · rw [hYq]; exact Finset.empty_subset _
    · rw [h]; exact (a_sub U x t).trans (Eij_subset_E _ _ _)
    · rw [h]; exact hO.2 x
  -- `t` against the others
  have Dt : ∀ y, y ≠ t → Disjoint (Y t) (Y y) := by
    intro y hy
    rcases cls y with h | rfl | rfl | ⟨-, hyp, -, h⟩ | ⟨-, -, -, h, hd⟩
    · exact absurd h hy
    · rw [hYp]; exact (disj_of_E (a_sub U y q) (hsub t) (Ne.symm hpt) (Ne.symm hqt)).symm
    · rw [hYq]; exact Finset.disjoint_empty_right _
    · rw [hYt, h, Finset.disjoint_left]; intro g hg hga
      have hgE : g ∈ I.graph.Eij t y := by rw [Eij_comm]; exact a_sub U y t hga
      have : g ∈ U.b y t := by
        rw [← Yt_inter U hy hyp]; exact Finset.mem_inter.2 ⟨hg, hgE⟩
      exact Finset.disjoint_left.1 (U.disjoint y t) hga this
    · rw [h]; exact (Finset.disjoint_of_subset_left (hsub t) hd.symm)
  have Dn : ∀ x y, x ≠ t → y ≠ t → x ≠ y → Disjoint (Y x) (Y y) := by
    intro x y hx hy hxy
    rcases cls x with h | rfl | rfl | ⟨-, hxp, hxq, hx'⟩ | ⟨-, hxp, hxq, hx', hxd⟩
    · exact absurd h hx
    · rw [hYp]
      rcases cls y with h | rfl | rfl | ⟨-, hyp, hyq, h⟩ | ⟨-, hyp, hyq, h, -⟩
      · exact absurd h hy
      · exact absurd rfl hxy
      · rw [hYq]; exact Finset.disjoint_empty_right _
      · rw [h]; exact disj_of_E (a_sub U _ q) ((a_sub U y t).trans (Eij_subset_E _ _ _))
          hyp hyq
      · rw [h]; exact disj_of_E (a_sub U x q) (hO.2 y) (Ne.symm hxy) hyq
    · rw [hYq]; exact Finset.disjoint_empty_left _
    · rw [hx']
      rcases cls y with h | rfl | rfl | ⟨-, -, -, h⟩ | ⟨-, -, -, h, hd⟩
      · exact absurd h hy
      · rw [hYp]; exact (disj_of_E (a_sub U y q) ((a_sub U x t).trans (Eij_subset_E _ _ _))
          hxp hxq).symm
      · rw [hYq]; exact Finset.disjoint_empty_right _
      · rw [h]; exact disj_of_E (a_sub U x t) ((a_sub U y t).trans (Eij_subset_E _ _ _))
          (Ne.symm hxy) hy
      · rw [h]; refine Finset.disjoint_of_subset_left ?_ hd.symm
        rw [Eij_comm] at *; intro g hg
        have : g ∈ I.graph.Eij t x := by rw [Eij_comm]; exact a_sub U x t hg
        exact Eij_subset_E _ _ _ this
    · rw [hx']
      rcases cls y with h | rfl | rfl | ⟨-, -, -, h⟩ | ⟨-, -, -, h, -⟩
      · exact absurd h hy
      · rw [hYp]; exact (disj_of_E (a_sub U y q) (hO.2 x) hxp hxq).symm
      · rw [hYq]; exact Finset.disjoint_empty_right _
      · rw [h]; refine Finset.disjoint_of_subset_right ?_ hxd
        intro g hg
        have : g ∈ I.graph.Eij t y := by rw [Eij_comm]; exact a_sub U y t hg
        exact Eij_subset_E _ _ _ this
      · rw [h]; exact hO.1 hxy
  refine ⟨fun x y hxy => ?_, hsub⟩
  show Disjoint (Y x) (Y y)
  by_cases hx : x = t
  · subst hx; exact Dt y (Ne.symm hxy)
  by_cases hy : y = t
  · subst hy; exact (Dt x hxy).symm
  exact Dn x y hx hy hxy

end U2

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section U2b

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t p q : Fin n}

lemma Y_s (hpre : U2Pre U X s t p q) : u2Assign U X t p q s = U.a s t := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  rw [Y_o U hst (Ne.symm hps) (Ne.symm hqs), if_pos]
  rcases hpre.2.1.2.2.2 with h | h <;> rw [h]
  · exact a_sub U s t
  · rw [Eij_comm]; exact b_sub U t s

lemma cand_bpq (hpre : U2Pre U X s t p q) :
    FreeCandidate U (u2Assign U X t p q) q (U.b p q) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  refine ⟨⟨p, hpq, Or.inr rfl⟩, ?_⟩
  rw [Finset.disjoint_left]; intro g hg hA
  rw [mem_allocated] at hA; obtain ⟨z, hz⟩ := hA
  rcases holder (Y_orient U hpre) (b_sub U p q hg) hz with rfl | rfl
  · rw [Y_p U hpt] at hz; exact Finset.disjoint_left.1 (U.disjoint z q) hz hg
  · rw [Y_q U hqt (Ne.symm hpq)] at hz; simp at hz

/-- The choice of `q` in U2: a genuine free candidate, maximal among free candidates. -/
lemma choose_facts (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    (∃ k, k ≠ q ∧ (B = U.a q k ∨ B = U.b k q)) ∧ Disjoint B (allocated (u2Assign U X t p q)) ∧
      ∀ D, FreeCandidate U (u2Assign U X t p q) q D → I.v q D ≤ I.v q B := by
  obtain ⟨⟨⟨k, hk, h⟩, hd⟩, hmax⟩ := hB.1 ⟨_, cand_bpq U hpre⟩
  exact ⟨⟨k, hk, h⟩, hd, hmax⟩

lemma Xq_orient (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    IsOrientation I.graph (Function.update (u2Assign U X t p q) q B) := by
  obtain ⟨⟨k, hk, hBk⟩, hd, -⟩ := choose_facts U hpre hB
  have hO := Y_orient U hpre
  set Y := u2Assign U X t p q
  have hBsub : B ⊆ I.graph.E q := (single_sub U (Y := fun _ => B) (x := q) hBk).trans
    (Eij_subset_E _ _ _)
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · show Disjoint (Function.update Y q B x) (Function.update Y q B y)
    have key : ∀ y, y ≠ q → Disjoint B (Y y) := fun y _ =>
      Finset.disjoint_of_subset_right (fun g hg => mem_allocated.2 ⟨y, hg⟩) hd
    by_cases hx : x = q
    · subst hx; rw [Function.update_self, Function.update_of_ne (Ne.symm hxy)]
      exact key y (Ne.symm hxy)
    by_cases hy : y = q
    · subst hy; rw [Function.update_self, Function.update_of_ne hxy]; exact (key x hxy).symm
    rw [Function.update_of_ne hx, Function.update_of_ne hy]; exact hO.1 hxy
  · by_cases hx : x = q
    · subst hx; rw [Function.update_self]; exact hBsub
    · rw [Function.update_of_ne hx]; exact hO.2 x

lemma Xq_holds (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) (x : Fin n) :
    ∀ k, k ≠ x → Holds I.graph (Function.update (u2Assign U X t p q) q B) x k (U.a x k) ∨
      Holds I.graph (Function.update (u2Assign U X t p q) q B) x k (U.b k x) ∨
      Holds I.graph (Function.update (u2Assign U X t p q) q B) x k ∅ := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨⟨k0, hk0, hBk⟩, -, -⟩ := choose_facts U hpre hB
  by_cases hxq : x = q
  · subst hxq
    exact holds_single U hk0 (by rw [Function.update_self]; exact hBk)
  have hX : ∀ y, y ≠ q → Function.update (u2Assign U X t p q) q B y = u2Assign U X t p q y :=
    fun y hy => Function.update_of_ne hy _ _
  by_cases hxp : x = p
  · subst hxp
    exact holds_single U hpq.symm (by rw [hX _ hxq, Y_p U hpt]; exact Or.inl rfl)
  by_cases hxt : x = t
  · subst hxt
    intro k hk; unfold Holds; rw [hX _ hxq, Y_t]
    by_cases hkp : k = p
    · subst hkp; left; exact Yt_inter_p U
    · right; left; exact Yt_inter U hk hkp
  rcases Y_other U hpre hxt hxp hxq with h | h
  · exact holds_single U (Ne.symm hxt) (by rw [hX _ hxq, h.1]; exact Or.inl rfl)
  · intro k hk; unfold Holds; rw [hX _ hxq, h.1]
    exact (hpre.1.1.2.1 x).1 k hk

lemma Xq_val (hpre : U2Pre U X s t p q) {x : Fin n} (hxq : x ≠ q) (hxp : x ≠ p) :
    I.v x (X x) ≤ I.v x (u2Assign U X t p q x) := by
  by_cases hxt : x = t
  · subst hxt; rw [Y_t]; exact le_of_lt hpre.2.2.2.2.2.2.2.2.2
  rcases Y_other U hpre hxt hxp hxq with h | h
  · rw [h.1]; exact h.2
  · rw [h.1]

/-- Resentment in `X'` from an agent other than `q`. -/
lemma Xq_res (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    {x y : Fin n} (hxq : x ≠ q)
    (h : Resents U (Function.update (u2Assign U X t p q) q B) x y) :
    x ≠ p ∧ Resents U X x y ∧ y ≠ t ∧ y ≠ p ∧ y ≠ q ∧ y ≠ s ∧ X y = U.a y x ∧
      Function.update (u2Assign U X t p q) q B y = U.a y x := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨⟨hO, hUn, hF, h4⟩, hh⟩ := hpre.1
  obtain ⟨-, hsnr, htnr, -⟩ := hpre.2.1
  obtain ⟨hpnr, hqnone, hXq, hpbest⟩ := hpre.2.2.2.2.2.2.2.2.1
  rw [Resents, Function.update_of_ne hxq] at h
  have hxp : x ≠ p := by
    rintro rfl; rw [Y_p U hpt] at h; exact absurd (hpbest y) (not_le.2 h.2)
  have hXres : Resents U X x y := ⟨h.1, lt_of_le_of_lt (Xq_val U hpre hxq hxp) h.2⟩
  have hXy := h4 x y hXres
  have hyt : y ≠ t := by rintro rfl; exact htnr ⟨x, hXres⟩
  have hys : y ≠ s := by rintro rfl; exact hsnr ⟨x, hXres⟩
  have hyp : y ≠ p := by rintro rfl; exact hpnr ⟨x, hXres⟩
  have hyq : y ≠ q := by
    rintro rfl
    have he := a_eq_empty U hxp (hXy.symm.trans hXq)
    exact no_resent_empty U hO hUn hXy he hXres
  refine ⟨hxp, hXres, hyt, hyp, hyq, hys, hXy, ?_⟩
  rw [Function.update_of_ne hyq, Y_o U hyt hyp hyq]
  split_ifs with hs
  · by_cases hxt : x = t
    · subst hxt; rfl
    · exfalso
      have he : U.a y x = ∅ := Finset.subset_empty.1 (fun g hg =>
        absurd (hs (hXy ▸ hg)) (Finset.disjoint_left.1 (Eij_disj hxt) (a_sub U y x hg)))
      exact no_resent_empty U hO hUn hXy he hXres
  · exact hXy

/-- Resentment in `X'` from `q`. -/
lemma Xq_res_q (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) {y : Fin n}
    (h : Resents U (Function.update (u2Assign U X t p q) q B) q y) :
    y ≠ t ∧ y ≠ s ∧ y ≠ q ∧ Function.update (u2Assign U X t p q) q B y = U.a y q := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨-, -, hmax⟩ := choose_facts U hpre hB
  have hO := Y_orient U hpre
  set Y := u2Assign U X t p q with hYdef
  rw [Resents, Function.update_self] at h
  have hyq : y ≠ q := fun e => h.1 e.symm
  have hnd : ¬ Disjoint (Y y) (U.a q y) := by
    intro hd
    refine absurd (hmax _ ⟨⟨y, hyq, Or.inl rfl⟩, ?_⟩) (not_le.2 h.2)
    rw [Finset.disjoint_left]; intro g hg hA
    rw [mem_allocated] at hA; obtain ⟨z, hz⟩ := hA
    rcases holder hO (a_sub U q y hg) hz with rfl | rfl
    · rw [hYdef, Y_q U hqt (Ne.symm hpq)] at hz; simp at hz
    · exact Finset.disjoint_left.1 hd hz hg
  have hyt : y ≠ t := by
    rintro rfl
    apply hnd; rw [Finset.disjoint_left]; intro g hg hga
    have hgE : g ∈ I.graph.Eij y q := by rw [Eij_comm]; exact a_sub U q y hga
    have : g ∈ U.b q y := by
      rw [← Yt_inter U hqt (Ne.symm hpq)]
      exact Finset.mem_inter.2 ⟨by rw [hYdef, Y_t] at hg; exact hg, hgE⟩
    exact Finset.disjoint_left.1 (U.disjoint q _) hga this
  have hys : y ≠ s := by
    rintro rfl
    apply hnd; rw [hYdef, Y_s U hpre]
    exact Finset.disjoint_of_subset_left (a_sub U _ t)
      (Finset.disjoint_of_subset_right (by rw [Eij_comm]; exact a_sub U q _)
        (Eij_disj (Ne.symm hqt)))
  refine ⟨hyt, hys, hyq, ?_⟩
  rw [Function.update_of_ne hyq]
  -- `Y y` is a single unit bundle meeting `E_{y,q}`
  have hsingle : ∃ k, k ≠ y ∧ (Y y = U.a y k ∨ Y y = U.b k y) := by
    by_cases hyp : y = p
    · subst hyp; exact ⟨q, hpq.symm, Or.inl (Y_p U hpt)⟩
    rcases Y_other U hpre hyt hyp hyq with h' | h'
    · exact ⟨t, Ne.symm hyt, Or.inl h'.1⟩
    · rw [hYdef, h'.1]; exact hpre.2.2.2.2.2.2.2.1 y hyt
  obtain ⟨k, hk, hYk⟩ := hsingle
  have hkq : k = q := by
    by_contra hkq
    apply hnd
    exact Finset.disjoint_of_subset_left (single_sub U hYk)
      (Finset.disjoint_of_subset_right (by rw [Eij_comm]; exact a_sub U q y) (Eij_disj hkq))
  subst hkq
  rcases hYk with h' | h'
  · exact h'
  · exfalso; apply hnd; rw [h']; exact (U.disjoint k y).symm

end U2b

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section U2c

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t p q : Fin n}

lemma alloc_Y_sub (hpre : U2Pre U X s t p q) (B : Finset (Fin m)) :
    allocated (u2Assign U X t p q) ⊆ allocated (Function.update (u2Assign U X t p q) q B) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  intro g hg; rw [mem_allocated] at hg ⊢; obtain ⟨z, hz⟩ := hg
  by_cases hzq : z = q
  · subst hzq; rw [Y_q U hqt (Ne.symm hpq)] at hz; simp at hz
  · exact ⟨z, by rw [Function.update_of_ne hzq]; exact hz⟩

lemma Xq_unit2 (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) (x : Fin n) :
    ∀ C, U.IsUnit C → Disjoint C (allocated (Function.update (u2Assign U X t p q) q B)) →
      I.v x C ≤ I.v x (Function.update (u2Assign U X t p q) q B x) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨⟨hO, hUn, hF, h4⟩, hh⟩ := hpre.1
  obtain ⟨hpnr, hqnone, hXq, hpbest⟩ := hpre.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hmax⟩ := choose_facts U hpre hB
  have hOY := Y_orient U hpre
  have hall := alloc_Y_sub U hpre B
  by_cases hxq : x = q
  · subst hxq
    apply unitary2_of U; intro k hk; right; intro C hCsub hfree hshape
    rw [Function.update_self]
    have hfreeY := Finset.disjoint_of_subset_right hall hfree
    have hkh := Xq_holds U hpre hB k x (Ne.symm hk)
    unfold Holds at hkh
    rw [Function.update_of_ne hk] at hkh
    have hYq : u2Assign U X t p x x = ∅ := Y_q U hqt (Ne.symm hpq)
    -- a unit bundle of `E_{x,k}` avoiding `Y_k` is free in `Y`
    have freeY : ∀ D, D ⊆ I.graph.Eij k x → Disjoint D (u2Assign U X t p x k ∩ I.graph.Eij k x) →
        Disjoint D (allocated (u2Assign U X t p x)) := by
      intro D hD hd
      rw [Finset.disjoint_left]; intro g hg hA
      rw [mem_allocated] at hA; obtain ⟨z, hz⟩ := hA
      rcases holder hOY (hD hg) hz with rfl | rfl
      · exact Finset.disjoint_left.1 hd hg (Finset.mem_inter.2 ⟨hz, hD hg⟩)
      · rw [hYq] at hz; simp at hz
    rcases hkh with h | h | h
    · -- `k` holds `a_{k,x}`: `b_{k,x}` is free
      have hbfree : Disjoint (U.b k x) (allocated (u2Assign U X t p x)) :=
        freeY _ (b_sub U k x) (by rw [h]; exact (U.disjoint k x).symm)
      have hbv := hmax _ ⟨⟨k, hk, Or.inr rfl⟩, hbfree⟩
      rcases hshape with e | e | e | e
      · exact hmax C ⟨⟨k, hk, Or.inl e⟩, hfreeY⟩
      · rw [e]; exact ((U.balanced x k).2.trans (min_le_right _ _)).trans hbv
      · have : C = ∅ := Finset.subset_empty.1 (fun g hg => absurd
          (mem_allocated.2 ⟨k, (Finset.mem_inter.1 (h ▸ e ▸ hg :
            g ∈ u2Assign U X t p x k ∩ I.graph.Eij k x)).1⟩)
          (Finset.disjoint_left.1 hfreeY hg))
        rw [this]; exact v_empty_le _ _
      · exact hmax C ⟨⟨k, hk, Or.inr e⟩, hfreeY⟩
    · have hafree : Disjoint (U.a x k) (allocated (u2Assign U X t p x)) :=
        freeY _ (by rw [Eij_comm]; exact a_sub U x k) (by rw [h]; exact U.disjoint x k)
      exact (unit_le_a U hshape).trans (hmax _ ⟨⟨k, hk, Or.inl rfl⟩, hafree⟩)
    · have hafree : Disjoint (U.a x k) (allocated (u2Assign U X t p x)) :=
        freeY _ (by rw [Eij_comm]; exact a_sub U x k) (by rw [h]; exact Finset.disjoint_empty_right _)
      exact (unit_le_a U hshape).trans (hmax _ ⟨⟨k, hk, Or.inl rfl⟩, hafree⟩)
  by_cases hxp : x = p
  · subst hxp
    apply unitary2_of U; intro k hk; left
    rw [Function.update_of_ne hxq, Y_p U hpt]; exact hpbest k
  apply unitary2_of U; intro k hk
  by_cases hr : Resents U (Function.update (u2Assign U X t p q) q B) x k
  · right
    obtain ⟨-, hXres, hkt, hkp, hkq, hks, hXk, hX'k⟩ := Xq_res U hpre hxq hr
    intro C hCsub hfree hshape
    by_cases hxt : x = t
    · subst hxt
      have : C = ∅ := by
        refine Finset.subset_empty.1 (fun g hg => absurd ?_ (Finset.disjoint_left.1 hfree hg))
        rw [mem_allocated]
        have hgE := hCsub hg
        have hgE' : g ∈ I.graph.Eij k x := by rw [Eij_comm]; exact hgE
        rw [← U.cover k x, Finset.mem_union] at hgE'
        rcases hgE' with h1 | h1
        · exact ⟨k, by rw [hX'k]; exact h1⟩
        · refine ⟨x, ?_⟩
          rw [Function.update_of_ne hxq, Y_t]
          have : g ∈ U.b k x := h1
          rw [← Yt_inter U hkt hkp] at this
          exact (Finset.mem_inter.1 this).1
      rw [this]; exact v_empty_le _ _
    · have h1 : X x ∩ I.graph.Eij x k ⊆ Function.update (u2Assign U X t p q) q B x := by
        rw [Function.update_of_ne hxq, Y_o U hxt hxp hxq]
        split_ifs with hs
        · intro g hg
          exact absurd (hs (Finset.mem_inter.1 hg).1)
            (Finset.disjoint_left.1 (Eij_disj hkt) (Finset.mem_inter.1 hg).2)
        · exact Finset.inter_subset_left
      have h2 : X k ∩ I.graph.Eij x k ⊆ Function.update (u2Assign U X t p q) q B k := by
        rw [hX'k, ← hXk]; exact Finset.inter_subset_left
      have hfX := free_transfer hO hCsub h1 h2 hfree
      have hunit : U.IsUnit C := by
        rcases hshape with e | e | e | e
        · exact ⟨x, k, Ne.symm hk, Or.inl e⟩
        · exact ⟨x, k, Ne.symm hk, Or.inr e⟩
        · exact ⟨k, x, hk, Or.inl e⟩
        · exact ⟨k, x, hk, Or.inr e⟩
      rw [Function.update_of_ne hxq]
      exact ((hUn x).2 C hunit hfX).trans (Xq_val U hpre hxq hxp)
  · left; exact not_lt.1 (fun hlt => hr ⟨Ne.symm hk, hlt⟩)

lemma Xq_basic (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    IsBasic U (Function.update (u2Assign U X t p q) q B) ∧
      ¬ IsResented U (Function.update (u2Assign U X t p q) q B) q ∧
      (∀ x y z, Resents U (Function.update (u2Assign U X t p q) q B) x y →
        Resents U (Function.update (u2Assign U X t p q) q B) y z → x = q ∨ y = q ∨ z = q) := by
  have hh := hpre.1.2
  set X' := Function.update (u2Assign U X t p q) q B with hX'
  have hO' : IsOrientation I.graph X' := Xq_orient U hpre hB
  have hU' : IsUnitary U X' := fun x => ⟨Xq_holds U hpre hB x, Xq_unit2 U hpre hB x⟩
  have res4 : ∀ x y, Resents U X' x y → X' y = U.a y x := by
    intro x y h
    by_cases hxq : x = q
    · subst hxq; exact (Xq_res_q U hpre hB h).2.2.2
    · exact (Xq_res U hpre hxq h).2.2.2.2.2.2.2
  have qnr : ¬ IsResented U X' q := by
    rintro ⟨x, h⟩
    exact (Xq_res U hpre (fun e => h.1 e) h).2.2.2.2.1 rfl
  have nopath : ∀ x y z, x ≠ q → Resents U X' x y → ¬ Resents U X' y z := by
    intro x y z hxq h1 h2
    obtain ⟨-, hX1, -, -, hyq, -⟩ := Xq_res U hpre hxq h1
    obtain ⟨-, hX2, -⟩ := Xq_res U hpre hyq h2
    exact hh x y z hX1 hX2
  let f : Fin n → ℕ := fun x => if x = q then 2 else if ∃ y, Resents U X' x y then 1 else 0
  have hf : ∀ u w, Resents U X' u w → f w < f u := by
    intro u w h
    have hwq : w ≠ q := fun e => qnr ⟨u, e ▸ h⟩
    by_cases huq : u = q
    · simp only [f, if_pos huq, if_neg hwq]; split_ifs <;> omega
    · have hnw : ¬ ∃ z, Resents U X' w z := fun ⟨z, hz⟩ => nopath u w z huq h hz
      simp only [f, if_neg huq, if_neg hwq, if_neg hnw, if_pos (⟨w, h⟩ : ∃ y, Resents U X' u y)]
      omega
  refine ⟨⟨hO', hU', ⟨acyc_of_rank f hf ?_, fun u w h1 h2 => ?_⟩, res4⟩, qnr, ?_⟩
  · intro w u u' hu hu'
    by_contra hne
    have e : U.a w u = U.a w u' := (res4 u w hu).symm.trans (res4 u' w hu')
    exact no_resent_empty U hO' hU' (res4 u w hu) (a_eq_empty U hne e) hu
  · have := hf u w h1; have := hf w u h2; omega
  · intro x y z h1 h2
    by_cases hxq : x = q
    · exact Or.inl hxq
    · exact absurd h2 (nopath x y z hxq h1)

lemma Xq_not_res (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) {y : Fin n} (hy : y = s ∨ y = t) :
    ¬ IsResented U (Function.update (u2Assign U X t p q) q B) y := by
  rintro ⟨x, h⟩
  by_cases hxq : x = q
  · subst hxq
    obtain ⟨hyt, hys, -⟩ := Xq_res_q U hpre hB h
    rcases hy with rfl | rfl
    · exact hys rfl
    · exact hyt rfl
  · obtain ⟨-, -, hyt, -, -, hys, -⟩ := Xq_res U hpre hxq h
    rcases hy with rfl | rfl
    · exact hys rfl
    · exact hyt rfl

/-- The hypotheses of Lemmas 4.3g / 4.6g for `X'`, `H = {s, t, p}`, `h₀ = q`. -/
lemma Xq_h1 (hpre : U2Pre U X s t p q) (B : Finset (Fin m)) :
    ∀ r, r ∉ ({s, t, p} : Finset (Fin n)) → (({s, t, p} : Finset (Fin n)).erase p).Nonempty →
      ∃ i ∈ ({s, t, p} : Finset (Fin n)).erase p,
        (∀ l ∈ ({s, t, p} : Finset (Fin n)).erase p, I.v r (U.a r l) ≤ I.v r (U.a r i)) ∧
        (Disjoint (Function.update (u2Assign U X t p q) q B i) (U.a i r) ∨
          Disjoint (Function.update (u2Assign U X t p q) q B i) (U.a r i)) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  intro r hr _
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨hrs, hrt, hrp⟩ := hr
  have hmem : ∀ l, l ∈ ({s, t, p} : Finset (Fin n)).erase p ↔ l = s ∨ l = t := by
    intro l
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hl
    · rintro (h | h)
      · exact ⟨by rw [h]; exact Ne.symm hps, Or.inl h⟩
      · exact ⟨by rw [h]; exact Ne.symm hpt, Or.inr (Or.inl h)⟩
  by_cases hv : I.v r (U.a r t) ≤ I.v r (U.a r s)
  · refine ⟨s, (hmem s).2 (Or.inl rfl), fun l hl => ?_, Or.inl ?_⟩
    · rcases (hmem l).1 hl with rfl | rfl
      · exact le_refl _
      · exact hv
    · rw [Function.update_of_ne (Ne.symm hqs), Y_s U hpre]
      exact Finset.disjoint_of_subset_left (a_sub U s t)
        (Finset.disjoint_of_subset_right (a_sub U s r) (Eij_disj (Ne.symm hrt)))
  · refine ⟨t, (hmem t).2 (Or.inr rfl), fun l hl => ?_, Or.inr ?_⟩
    · rcases (hmem l).1 hl with rfl | rfl
      · exact le_of_lt (not_le.1 hv)
      · exact le_refl _
    · rw [Function.update_of_ne (Ne.symm hqt), Y_t, Finset.disjoint_left]
      intro g hg hga
      have hgE : g ∈ I.graph.Eij t r := by rw [Eij_comm]; exact a_sub U r t hga
      have : g ∈ U.b r t := by
        rw [← Yt_inter U hrt hrp]; exact Finset.mem_inter.2 ⟨hg, hgE⟩
      exact Finset.disjoint_left.1 (U.disjoint r t) hga this

lemma Xq_h4 (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    ∀ x, x ∉ ({s, t, p} : Finset (Fin n)) →
      HoldsExactlyOneUnit U (Function.update (u2Assign U X t p q) q B) x := by
  obtain ⟨⟨k, hk, hBk⟩, -, -⟩ := choose_facts U hpre hB
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨-, hxt, hxp⟩ := hx
  by_cases hxq : x = q
  · subst hxq; exact ⟨k, hk, by rw [Function.update_self]; exact hBk⟩
  unfold HoldsExactlyOneUnit
  rw [Function.update_of_ne hxq]
  rcases Y_other U hpre hxt hxp hxq with h | h
  · exact ⟨t, Ne.symm hxt, Or.inl h.1⟩
  · rw [h.1]; exact hpre.2.2.2.2.2.2.2.1 x hxt

lemma Xq_p (hpre : U2Pre U X s t p q) (B : Finset (Fin m)) :
    Function.update (u2Assign U X t p q) q B p = U.a p q ∧
      ∀ y, ¬ Resents U (Function.update (u2Assign U X t p q) q B) p y := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  have hXp : Function.update (u2Assign U X t p q) q B p = U.a p q := by
    rw [Function.update_of_ne hpq, Y_p U hpt]
  refine ⟨hXp, fun y h => ?_⟩
  rw [Resents, hXp] at h
  exact absurd (hpre.2.2.2.2.2.2.2.2.1.2.2.2 y) (not_le.2 h.2)

end U2c

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section U2d

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t p q : Fin n}

/-- Everything about one execution of U2 (Lemma 7.3 plus the facts needed to run it). -/
lemma u2_full (hI : I.Cancelable) (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (u2Assign U X t p q) q B) q len Xs roots →
      len ≤ n) ∧
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (u2Assign U X t p q) q B) q len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) →
        ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) ∧
    ∀ X'' len, ReduceTreesRun U (Function.update (u2Assign U X t p q) q B) q X'' len →
      IsHeightOne U X'' ∧ IsSupportPair U X'' s t ∧ (∀ x, x ≠ t → HoldsExactlyOneUnit U X'' x) ∧
      (∀ x y, (x = t ∨ x = s) → Resents U X'' x y → Resents U X x y) ∧
      X'' t = U.a t p ∪ (Bset U t \ I.graph.Eij t p) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨hbasic, hqnr, hpath⟩ := Xq_basic U hpre hB
  set X' := Function.update (u2Assign U X t p q) q B with hX'
  have hh0 : q ∉ ({s, t, p} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hqs, hqt, Ne.symm hpq⟩
  have hpH : p ∈ ({s, t, p} : Finset (Fin n)) := by simp
  have hsH : s ∈ ({s, t, p} : Finset (Fin n)) := by simp
  have htH : t ∈ ({s, t, p} : Finset (Fin n)) := by simp
  have hXp := Xq_p U hpre B
  have h43 := lemma_4_3g I hI U X' hbasic {s, t, p} q hh0 p hpH (Xq_h1 U hpre B)
    ⟨Or.inl hXp.1, hXp.2⟩ hqnr (Xq_h4 U hpre hB)
  refine ⟨h43.2.1, fun len Xs roots hp hH => reduceTrees_progress_43g I hI U X' hbasic {s, t, p}
    q hh0 p hpH (Xq_h1 U hpre B) ⟨Or.inl hXp.1, hXp.2⟩ hqnr (Xq_h4 U hpre hB) len Xs roots hp hH,
    fun X'' len hrun => ?_⟩
  have h43' := h43.2.2 X'' len hrun
  obtain ⟨hH1, hfix, hnr, -, -⟩ := lemma_4_6g I hI U X' hbasic {s, t, p} q hh0 p hpH
    (Xq_h1 U hpre B) hXp ⟨hqnr, hpath⟩ (Xq_h4 U hpre hB) X'' len hrun
  have hXs : X' s = U.a s t := by rw [hX', Function.update_of_ne (Ne.symm hqs), Y_s U hpre]
  have hXs'' : X'' s = U.a s t := (hfix s hsH).trans hXs
  have hXp'' : X'' p = U.a p q := (hfix p hpH).trans hXp.1
  refine ⟨hH1, ⟨hst, hnr s hsH (Ne.symm hps) (Xq_not_res U hpre hB (Or.inl rfl)),
    hnr t htH (Ne.symm hpt) (Xq_not_res U hpre hB (Or.inr rfl)), Or.inl hXs''⟩,
    fun x hxt => ?_, fun x y hx h => ?_, ?_⟩
  · by_cases hxs : x = s
    · subst hxs; exact ⟨t, hst.symm, Or.inl hXs''⟩
    by_cases hxp : x = p
    · subst hxp; exact ⟨q, hpq.symm, Or.inl hXp''⟩
    refine h43'.2.1 x ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxs, hxt, hxp⟩
  · have hxH : x ∈ ({s, t, p} : Finset (Fin n)) := by
      rcases hx with rfl | rfl <;> simp
    have hxq : x ≠ q := fun e => hh0 (e ▸ hxH)
    have h' : Resents U X' x y := by
      unfold Resents at h ⊢; rw [hfix x hxH] at h; exact h
    exact (Xq_res U hpre hxq h').2.1
  · rw [hfix t htH, hX', Function.update_of_ne (Ne.symm hqt), Y_t]

end U2d

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section L75

variable {n m : ℕ}

noncomputable def BsetG (b : Fin n → Fin n → Finset (Fin m)) (t : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ t).biUnion fun j => b j t

noncomputable def WG (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (t p : Fin n) :
    Finset (Fin m) :=
  a t p ∪ (BsetG b t \ Γ.Eij t p)

noncomputable def u2AssignG (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (t p q : Fin n) : Alloc n m :=
  fun j =>
    if j = t then a t p ∪ (BsetG b t \ Γ.Eij t p)
    else if j = p then a p q
    else if j = q then ∅
    else if X j ⊆ Γ.Eij j t then a j t
    else X j

noncomputable def L75 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (t : Fin n)
    (Z : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun x => (x, Z x)) ++
    (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x, a x y))) ++
    (List.finRange n).map (fun p => (t, WG Γ a b t p))

lemma L75_length (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (t : Fin n)
    (Z : Alloc n m) : (L75 Γ a b t Z).length = n + n * n + n := by
  simp [L75, List.length_flatMap, List.sum_replicate]; ring

def Good75 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (w : Fin n → Finset (Fin m) → ℝ) (Z : Alloc n m) (t p : Fin n) : Prop :=
  p ≠ t ∧ (∃ q, p ≠ q ∧ w p (Z p) < w p (a p q)) ∧ w t (Z t) < w t (WG Γ a b t p)

noncomputable def argmaxA (w : Fin n → Finset (Fin m) → ℝ) (a : Fin n → Fin n → Finset (Fin m))
    (p : Fin n) : Fin n :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun j => w p (a p j)) ⟨p, Finset.mem_univ p⟩)

lemma argmaxA_spec (w : Fin n → Finset (Fin m) → ℝ) (a : Fin n → Fin n → Finset (Fin m))
    (p j : Fin n) : w p (a p j) ≤ w p (a p (argmaxA w a p)) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun j => w p (a p j))
    ⟨p, Finset.mem_univ p⟩)).2 j (Finset.mem_univ j)

noncomputable def step75
    (C : Multigraph n m → (Fin n → Fin n → Finset (Fin m)) → (Fin n → Fin n → Finset (Fin m)) →
      Alloc n m → Fin n → OracleProg n m (Finset (Fin m)))
    (RT : Multigraph n m → (Fin n → Fin n → Finset (Fin m)) → (Fin n → Fin n → Finset (Fin m)) →
      Alloc n m → Fin n → OracleProg n m (Alloc n m))
    (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (t : Fin n) (Z : Alloc n m) :
    OracleProg n m (Option (Alloc n m)) :=
  OracleProg.bind (OracleProg.ask (L75 Γ a b t Z)) fun w =>
    if h : ∃ p, Good75 Γ a b w Z t p then
      OracleProg.bind (C Γ a b (u2AssignG Γ a b Z t (Classical.choose h)
          (argmaxA w a (Classical.choose h))) (argmaxA w a (Classical.choose h))) fun B =>
        OracleProg.bind (RT Γ a b (Function.update (u2AssignG Γ a b Z t (Classical.choose h)
            (argmaxA w a (Classical.choose h))) (argmaxA w a (Classical.choose h)) B)
            (argmaxA w a (Classical.choose h))) fun Z'' => OracleProg.ret (some Z'')
    else OracleProg.ret none

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma u2AssignG_eq (X : Alloc n m) (t p q : Fin n) :
    u2AssignG I.graph U.a U.b X t p q = u2Assign U X t p q := rfl

lemma WG_eq (t p : Fin n) : WG I.graph U.a U.b t p = U.a t p ∪ (Bset U t \ I.graph.Eij t p) := rfl

/-- The invariant of the U2 loop (the hypotheses of Lemma 7.5 for the fixed pair `(s, t)`). -/
def Inv75 (X : Alloc n m) (s t : Fin n) : Prop :=
  IsHeightOne U X ∧ IsSupportPair U X s t ∧ (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧
    ∀ y, ¬ Resents U X s y

noncomputable def phi75 (X : Alloc n m) (t : Fin n) : ℕ :=
  (Finset.univ.filter fun p => I.v t (X t) < I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p))).card

lemma restrict75 (t : Fin n) (Z : Alloc n m) :
    (∀ x, OracleProg.restrictTo (L75 I.graph U.a U.b t Z) I.v x (Z x) = I.v x (Z x)) ∧
    (∀ x y, OracleProg.restrictTo (L75 I.graph U.a U.b t Z) I.v x (U.a x y) = I.v x (U.a x y)) ∧
    (∀ p, OracleProg.restrictTo (L75 I.graph U.a U.b t Z) I.v t (WG I.graph U.a U.b t p) =
      I.v t (WG I.graph U.a U.b t p)) := by
  refine ⟨fun x => OracleProg.restrictTo_of_mem ?_, fun x y => OracleProg.restrictTo_of_mem ?_,
    fun p => OracleProg.restrictTo_of_mem ?_⟩ <;> simp [L75]

lemma good75_iff (t : Fin n) (Z : Alloc n m) (p : Fin n) :
    Good75 I.graph U.a U.b (OracleProg.restrictTo (L75 I.graph U.a U.b t Z) I.v) Z t p ↔
      p ≠ t ∧ (∃ q, Resents U Z p q) ∧
        I.v t (Z t) < I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) := by
  obtain ⟨h1, h2, h3⟩ := restrict75 U t Z
  unfold Good75 Resents; rw [h1, h1, h3, WG_eq]
  simp only [h2]

/-- From the loop invariant and a good `p`, the preconditions of U2 with `q` = the agent `p`
resents most. -/
lemma pre_of_good (hI : I.Cancelable) {Z : Alloc n m} {s t p : Fin n} (hZ : Inv75 U Z s t)
    (hpt : p ≠ t) (hres : ∃ q, Resents U Z p q)
    (hval : I.v t (Z t) < I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p))) {q : Fin n}
    (hq : ∀ j, I.v p (U.a p j) ≤ I.v p (U.a p q)) : U2Pre U Z s t p q := by
  obtain ⟨hH, ⟨hst, hsnr, htnr, hsX⟩, hone, hsnone⟩ := hZ
  obtain ⟨q0, hq0⟩ := hres
  have hpq : p ≠ q := by
    rintro rfl
    have he : U.a p p = ∅ := Finset.subset_empty.1 ((a_sub U p p).trans (by rw [Eij_self]))
    have := (hq q0).trans (by rw [he]; exact v_empty_le _ _ : I.v p (U.a p p) ≤ I.v p (Z p))
    exact absurd hq0.2 (not_lt.2 this)
  have hrq : Resents U Z p q := ⟨hpq, lt_of_lt_of_le hq0.2 (hq q0)⟩
  have hpnr : ¬ IsResented U Z p := fun ⟨x, hx⟩ => hH.2 x p q hx hrq
  have hqs : q ≠ s := fun e => hsnr ⟨p, e ▸ hrq⟩
  have hqt : q ≠ t := fun e => htnr ⟨p, e ▸ hrq⟩
  have hps : p ≠ s := fun e => hsnone q (e ▸ hrq)
  exact ⟨hH, ⟨hst, hsnr, htnr, hsX⟩, hpq, hps, hpt, hqs, hqt, hone,
    ⟨hpnr, fun w hw => hH.2 p q w hrq hw, hH.1.2.2.2 p q hrq, hq⟩, hval⟩

lemma Dset_sub (Z : Alloc n m) {t p : Fin n} (hpnr : ¬ IsResented U Z p) :
    Dset U Z t ∪ U.a t p ⊆ U.a t p ∪ (Bset U t \ I.graph.Eij t p) := by
  intro g hg
  rcases Finset.mem_union.1 hg with hg | hg
  · apply Finset.mem_union_right
    simp only [Dset, resentedSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hg
    obtain ⟨j, hj, hgj⟩ := hg
    have hjp : j ≠ p := fun e => hpnr (e ▸ hj)
    have hjt : j ≠ t := by
      rintro rfl
      have := b_sub U j j hgj; rw [Eij_self] at this; simp at this
    have hgE : g ∈ I.graph.Eij t j := by rw [Eij_comm]; exact b_sub U j t hgj
    refine Finset.mem_sdiff.2 ⟨?_, fun h => Finset.disjoint_left.1 (Eij_disj hjp) hgE h⟩
    simp only [Bset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, hjt, hgj⟩
  · exact Finset.mem_union_left _ hg

end L75

end EFXMultigraph.S7

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ ∀ y, ¬ Resents U X s y := by
  obtain ⟨C, pC, hC⟩ := choose_poly
  obtain ⟨RT, pR, hR⟩ := reduceTrees_poly
  obtain ⟨A4, p4, hA4⟩ := lemma_7_4
  have h4 : PolyTimeEFXFrom4 (fun n m I U X s t _ _ => S7.Inv75 U X s t) := by
    refine ⟨fun n m Γ a b X s t _ _ => OracleProg.bind
      (OracleProg.loop (S7.step75 (C n m) (RT n m) Γ a b t) (n + 1) X) (fun Z => A4 n m Γ a b Z),
      (Polynomial.X + 1) * (Polynomial.X + Polynomial.X + Polynomial.X * Polynomial.X + pC + pR) + p4, ?_⟩
    intro n m I U X s t _ _ hI hX
    set c := n + n * n + n + pC.eval (n + m) + pR.eval (n + m) with hc
    -- the step, in the good case
    have hgood : ∀ Z, S7.Inv75 U Z s t →
        ∀ h : ∃ p, S7.Good75 I.graph U.a U.b
          (OracleProg.restrictTo (S7.L75 I.graph U.a U.b t Z) I.v) Z t p,
        let w := OracleProg.restrictTo (S7.L75 I.graph U.a U.b t Z) I.v
        let p := Classical.choose h
        let q := S7.argmaxA w U.a p
        let B := (C n m I.graph U.a U.b (u2Assign U Z t p q) q).eval I.v
        let Z'' := (RT n m I.graph U.a U.b (Function.update (u2Assign U Z t p q) q B) q).eval I.v
        S7.Inv75 U Z'' s t ∧ S7.phi75 U Z'' t < S7.phi75 U Z t ∧
          (C n m I.graph U.a U.b (u2Assign U Z t p q) q).queries I.v ≤ pC.eval (n + m) ∧
          (RT n m I.graph U.a U.b (Function.update (u2Assign U Z t p q) q B) q).queries I.v ≤
            pR.eval (n + m) := by
      intro Z hZ h w p q B Z''
      have hp := Classical.choose_spec h
      rw [S7.good75_iff] at hp
      obtain ⟨hpt, hres, hval⟩ := hp
      have hq : ∀ j, I.v p (U.a p j) ≤ I.v p (U.a p q) := by
        intro j
        have := S7.argmaxA_spec (OracleProg.restrictTo (S7.L75 I.graph U.a U.b t Z) I.v) U.a p j
        rw [(S7.restrict75 U t Z).2.1, (S7.restrict75 U t Z).2.1] at this
        exact this
      have hpre := S7.pre_of_good U hI hZ hpt hres hval hq
      have hB := (hC n m I U (u2Assign U Z t p q) q).1
      obtain ⟨hlen, hprog, hafter⟩ := S7.u2_full U hI hpre hB
      obtain ⟨⟨len, hrun⟩, hcR⟩ := hR n m I U (Function.update (u2Assign U Z t p q) q B) q hlen hprog
      obtain ⟨hH, hsupp, hone, hrs, hXt⟩ := hafter Z'' len hrun
      refine ⟨⟨hH, hsupp, hone, fun y hy => hZ.2.2.2 y (hrs s y (Or.inr rfl) hy)⟩, ?_,
        (hC n m I U (u2Assign U Z t p q) q).2, hcR⟩
      unfold S7.phi75
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨p, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hval
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hXt]; exact lt_irrefl _
      · intro p' hp'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hXt] at hp' ⊢
        exact lt_trans hval hp'
    have hL := S7.L75_length I.graph U.a U.b t
    obtain ⟨hInv, hDone, -, hq⟩ := OracleProg.loop_spec I.v (S7.step75 (C n m) (RT n m) I.graph U.a U.b t)
      (fun Z => S7.Inv75 U Z s t)
      (fun Z => ∀ p q, Resents U Z p q → p ≠ t → I.v t (Dset U Z t ∪ U.a t p) ≤ I.v t (Z t))
      (fun Z Z' => S7.phi75 U Z' t < S7.phi75 U Z t) c
      (by
        intro Z hZ Z' hs
        simp only [S7.step75, OracleProg.eval_bind, OracleProg.eval_ask] at hs
        split_ifs at hs with h
        · simp only [OracleProg.eval_bind, OracleProg.eval_ret, Option.some.injEq] at hs
          obtain ⟨h1, h2, -⟩ := hgood Z hZ h
          rw [← hs]; exact ⟨h2, h1⟩
        · simp at hs)
      (by
        intro Z hZ hs
        simp only [S7.step75, OracleProg.eval_bind, OracleProg.eval_ask] at hs
        split_ifs at hs with h
        · simp at hs
        · intro p q hpq hpt
          have hpnr : ¬ IsResented U Z p := fun ⟨x, hx⟩ => hZ.1.2 x p q hx hpq
          refine (S7.mono (S7.Dset_sub U Z hpnr)).trans ?_
          by_contra hlt
          exact h ⟨p, (S7.good75_iff U t Z p).2 ⟨hpt, ⟨q, hpq⟩, not_le.1 hlt⟩⟩)
      (by
        intro Z hZ
        simp only [S7.step75, OracleProg.queries_bind, OracleProg.eval_ask, OracleProg.queries_ask,
          hL]
        split_ifs with h
        · simp only [OracleProg.queries_bind, OracleProg.queries_ret]
          obtain ⟨-, -, h3, h4⟩ := hgood Z hZ h
          simp only [S7.u2AssignG_eq]
          omega
        · simp only [OracleProg.queries_ret]; omega)
      (n + 1) X hX
      (by
        intro f len hf0 hchain
        have key : ∀ i, i ≤ len → S7.phi75 U (f i) t + i ≤ S7.phi75 U (f 0) t := by
          intro i
          induction i with
          | zero => intro _; simp
          | succ i ih =>
            intro hi
            have := hchain i (by omega)
            have := ih (by omega)
            omega
        have hb : S7.phi75 U (f 0) t ≤ n := by
          unfold S7.phi75
          exact (Finset.card_le_univ _).trans (by simp)
        have := key len le_rfl
        omega)
    obtain ⟨hE, hc4⟩ := hA4 n m I U
      ((OracleProg.loop (S7.step75 (C n m) (RT n m) I.graph U.a U.b t) (n + 1) X).eval I.v) hI
      ⟨hInv.1, s, t, hInv.2.1, hInv.2.2.2, hDone⟩
    refine ⟨by simpa using hE, ?_⟩
    have hcle : c ≤ (n + m) + (n + m) + (n + m) * (n + m) + pC.eval (n + m) + pR.eval (n + m) := by
      rw [hc]; nlinarith
    have hfinal : (n + 1) * c + p4.eval (n + m) ≤
        ((Polynomial.X + 1) * (Polynomial.X + Polynomial.X + Polynomial.X * Polynomial.X + pC + pR)
          + p4).eval (n + m) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
      have := Nat.mul_le_mul (show n + 1 ≤ n + m + 1 by omega) hcle
      omega
    rw [OracleProg.queries_bind]
    exact le_trans (add_le_add hq hc4) hfinal
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4) ?_
  intro n m I U X _ ⟨hH, s, t, hsupp, hone, hs⟩
  exact ⟨s, t, s, s, hH, hsupp, hone, hs⟩
