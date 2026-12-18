-- Prove2me | solution 1 for EFXMultigraph.observation_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:47:31.922421+00:00
-- url     : https://prove2.me/submissions/ab7ba9e6-efdd-4420-a611-cebc3929f92d

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S2

variable {n m : ℕ}

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp [Multigraph.Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro h
  exact Γ.loopless g (h ▸ Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_sub_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [hg]; exact Sym2.mem_mk_left i j

lemma mem_Eij_of_mem_E (Γ : Multigraph n m) {i j : Fin n} {g : Fin m} (hij : i ≠ j)
    (hi : g ∈ Γ.E i) (hj : g ∈ Γ.E j) : g ∈ Γ.Eij i j := by
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
  exact (Sym2.mem_and_mem_iff hij).1 ⟨hi, hj⟩

lemma Eij_disj (Γ : Multigraph n m) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hjk (Sym2.congr_right.1 (h1.symm.trans h2))

lemma Eij_inter_E_of_ne (Γ : Multigraph n m) {i j k : Fin n} (hk : k ≠ i) (hk' : k ≠ j) :
    Disjoint (Γ.Eij i j) (Γ.E k) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rw [h1] at h2
  rcases Sym2.mem_iff.1 h2 with h | h
  · exact hk h
  · exact hk' h

variable {I : MultigraphInstance n m}

lemma a_sub (U : UnitBundles I) (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left

lemma b_sub (U : UnitBundles I) (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right

lemma a_sub' (U : UnitBundles I) (i j : Fin n) : U.a i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact a_sub U i j

lemma b_sub' (U : UnitBundles I) (i j : Fin n) : U.b i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact b_sub U i j

lemma mono (I : MultigraphInstance n m) (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) :
    I.v i S ≤ I.v i T := I.mono i S T h

lemma v_of_disj (I : MultigraphInstance n m) (i : Fin n) {S : Finset (Fin m)} (T : Finset (Fin m))
    (h : Disjoint S (I.graph.E i)) : I.v i S ≤ I.v i T := by
  rw [I.supported i S, Finset.disjoint_iff_inter_eq_empty.1 h]
  exact mono I i (Finset.empty_subset _)

/-- For agent `i`, `a_{i,j}` is the most valuable of the four unit bundles of `E_{i,j}`. -/
lemma le_aij (U : UnitBundles I) (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
    I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  have h2 := U.a_ge_b i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, h2⟩

lemma bij_le (U : UnitBundles I) (i j : Fin n) :
    I.v i (U.b i j) ≤ I.v i (U.a j i) ∧ I.v i (U.b i j) ≤ I.v i (U.b j i) := by
  have h := (U.balanced i j).2
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

lemma a_self (U : UnitBundles I) (i : Fin n) : U.a i i = ∅ :=
  Finset.subset_empty.1 (Eij_self I.graph i ▸ a_sub U i i)

lemma b_self (U : UnitBundles I) (i : Fin n) : U.b i i = ∅ :=
  Finset.subset_empty.1 (Eij_self I.graph i ▸ b_sub U i i)

/-- In an orientation, the allocated goods of `E_{i,j}` are those held by `i` or `j`. -/
lemma alloc_Eij {X : Alloc n m} (hO : ∀ k, X k ⊆ I.graph.E k) {i j : Fin n} {g : Fin m}
    (hg : g ∈ I.graph.Eij i j) (ha : g ∈ allocated X) : g ∈ X i ∨ g ∈ X j := by
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
  obtain ⟨k, hk⟩ := ha
  by_cases hki : k = i
  · subst hki; exact Or.inl hk
  by_cases hkj : k = j
  · subst hkj; exact Or.inr hk
  exact absurd (hO k hk) (Finset.disjoint_left.1 (Eij_inter_E_of_ne I.graph hki hkj) hg)

lemma mem_allocated {X : Alloc n m} {i : Fin n} {g : Fin m} (h : g ∈ X i) : g ∈ allocated X := by
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, h⟩

lemma holds_cases {U : UnitBundles I} {X : Alloc n m} (hU : IsUnitary U X) (i j : Fin n)
    (hij : j ≠ i) :
    X i ∩ I.graph.Eij i j = U.a i j ∨ X i ∩ I.graph.Eij i j = U.b j i ∨
      X i ∩ I.graph.Eij i j = ∅ := (hU i).1 j hij

/-- Lemma 2.5. -/
lemma lemma25 (U : UnitBundles I) (X : Alloc n m) (hX : IsOrientation I.graph X ∧ IsUnitary U X)
    (i j : Fin n) : I.v j (U.b i j) ≤ I.v j (X j) ∧ I.v j (U.b j i) ≤ I.v j (X j) := by
  obtain ⟨⟨_, hO⟩, hU⟩ := hX
  have h2 : I.v j (U.b j i) ≤ I.v j (U.b i j) := (bij_le U j i).2
  suffices h1 : I.v j (U.b i j) ≤ I.v j (X j) from ⟨h1, le_trans h2 h1⟩
  by_cases hij : i = j
  · subst hij; rw [b_self]; exact mono I _ (Finset.empty_subset _)
  have hbal : I.v j (U.b i j) ≤ I.v j (U.a j i) := (le_aij U j i).2.1
  rcases holds_cases hU j i hij with h | h | h
  · -- X_j ∩ E_{j,i} = a_{j,i}
    calc I.v j (U.b i j) ≤ I.v j (U.a j i) := hbal
      _ ≤ I.v j (X j) := mono I j (h ▸ Finset.inter_subset_left)
  · exact mono I j (h ▸ Finset.inter_subset_left)
  · -- j holds nothing of E_{i,j}
    have hXjE : ∀ g ∈ I.graph.Eij i j, g ∈ allocated X → g ∈ X i := by
      intro g hg ha
      rcases alloc_Eij hO hg ha with h' | h'
      · exact h'
      · have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨h', (Eij_comm _ _ _) ▸ hg⟩
        rw [h] at this; simp at this
    have hunit : ∀ B, U.IsUnit B → Disjoint B (allocated X) → I.v j B ≤ I.v j (X j) := (hU j).2
    rcases holds_cases hU i j (Ne.symm hij) with h' | h' | h'
    · -- i holds a_{i,j}: b_{i,j} is unallocated
      apply hunit _ ⟨i, j, hij, Or.inr rfl⟩
      rw [Finset.disjoint_left]
      intro g hgb ha
      have hgi := hXjE g (b_sub U i j hgb) ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, b_sub U i j hgb⟩
      rw [h'] at this
      exact Finset.disjoint_left.1 (U.disjoint i j) this hgb
    · -- i holds b_{j,i}: a_{j,i} is unallocated
      refine le_trans hbal (hunit _ ⟨j, i, Ne.symm hij, Or.inl rfl⟩ ?_)
      rw [Finset.disjoint_left]
      intro g hga ha
      have hgE : g ∈ I.graph.Eij i j := Eij_comm I.graph j i ▸ a_sub U j i hga
      have hgi := hXjE g hgE ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, hgE⟩
      rw [h'] at this
      exact Finset.disjoint_left.1 (U.disjoint j i) hga this
    · -- E_{i,j} completely unallocated
      apply hunit _ ⟨i, j, hij, Or.inr rfl⟩
      rw [Finset.disjoint_left]
      intro g hgb ha
      have hgi := hXjE g (b_sub U i j hgb) ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, b_sub U i j hgb⟩
      rw [h'] at this; simp at this


lemma inter_E_eq (U : UnitBundles I) {X : Alloc n m} (hO : ∀ k, X k ⊆ I.graph.E k) {i j : Fin n}
    (hij : i ≠ j) : X i ∩ I.graph.E j = X i ∩ I.graph.Eij i j := by
  ext g
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, mem_Eij_of_mem_E I.graph hij (hO i h1) h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (Eij_sub_E I.graph j i) (by rw [Eij_comm]; exact h2)⟩

/-- Lemma 2.8. -/
lemma lemma28 (U : UnitBundles I) (X : Alloc n m) (hX : IsOrientation I.graph X ∧ IsUnitary U X)
    (i j : Fin n) (hji : j ≠ i) (henvy : Envies I.v X j i) : Resents U X j i := by
  refine ⟨hji, ?_⟩
  have hO := hX.1.2
  have h25 := lemma25 U X hX i j
  unfold Envies at henvy
  rw [I.supported j (X i), inter_E_eq U hO (Ne.symm hji)] at henvy
  rcases holds_cases hX.2 i j hji with h | h
  · rw [h] at henvy; exact lt_of_lt_of_le henvy (le_aij U j i).1
  · rcases h with h | h
    · rw [h] at henvy; exact absurd henvy (not_lt.2 h25.2)
    · rw [h] at henvy
      exact absurd henvy (not_lt.2 (mono I j (Finset.empty_subset _)))

/-- Observation 2.12. -/
lemma obs212 (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) (w u u' : Fin n)
    (hu : Resents U X u w) (hu' : Resents U X u' w) : u = u' := by
  by_contra hne
  obtain ⟨⟨hA, hO⟩, hU, _, hres⟩ := hX
  have h1 := hres u w hu
  have h2 := hres u' w hu'
  have hwu : w ≠ u := Ne.symm hu.1
  have hwu' : w ≠ u' := Ne.symm hu'.1
  -- a_{w,u} = a_{w,u'} lies in E_{w,u} ∩ E_{w,u'} = ∅
  have hae : U.a w u = ∅ := by
    have hs : U.a w u ⊆ I.graph.Eij w u ∩ I.graph.Eij w u' := by
      intro g hg
      exact Finset.mem_inter.2 ⟨a_sub U w u hg, a_sub U w u' ((h1.symm.trans h2) ▸ hg)⟩
    rw [Finset.disjoint_iff_inter_eq_empty.1 (Eij_disj I.graph w hne)] at hs
    exact Finset.subset_empty.1 hs
  -- then b_{w,u} = E_{w,u}
  have hbe : U.b w u = I.graph.Eij w u := by rw [← U.cover w u, hae, Finset.empty_union]
  have hres' := hu.2
  have hXw : X w = ∅ := h1.trans hae
  rcases holds_cases hU u w (Ne.symm hu.1) with h | h
  · exact absurd hres' (not_lt.2 (mono I u (h ▸ Finset.inter_subset_left)))
  · rcases h with h | h
    · -- u holds b_{w,u} = E_{w,u} ⊇ a_{u,w}
      have : U.a u w ⊆ X u := by
        intro g hg
        have hgE : g ∈ I.graph.Eij u w := a_sub U u w hg
        have : g ∈ X u ∩ I.graph.Eij u w := by
          rw [h, hbe, Eij_comm]; exact hgE
        exact (Finset.mem_inter.1 this).1
      exact absurd hres' (not_lt.2 (mono I u this))
    · -- E_{u,w} unallocated
      refine absurd hres' (not_lt.2 ((hU u).2 _ ⟨u, w, hu.1, Or.inl rfl⟩ ?_))
      rw [Finset.disjoint_left]
      intro g hg ha
      rcases alloc_Eij hO (a_sub U u w hg) ha with h' | h'
      · have : g ∈ X u ∩ I.graph.Eij u w := Finset.mem_inter.2 ⟨h', a_sub U u w hg⟩
        rw [h] at this; simp at this
      · rw [hXw] at h'; simp at h'

/-- Observation 2.11. -/
lemma obs211 (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) : IsEFX I.v X := by
  intro i j hij hse
  obtain ⟨g, hg, hlt⟩ := hse
  have hOU : IsOrientation I.graph X ∧ IsUnitary U X := ⟨hX.1, hX.2.1⟩
  have henv : Envies I.v X i j :=
    lt_of_lt_of_le hlt (mono I i (Finset.erase_subset _ _))
  have hr := lemma28 U X hOU j i hij henv
  have hXj := hX.2.2.2 i j hr
  rw [hXj] at hg hlt
  have hf := (U.feasible j i).2
  apply hf
  exact ⟨g, hg, lt_of_le_of_lt (lemma25 U X hOU j i).1 hlt⟩

/-- Observation 3.2. -/
lemma obs32 (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) :
    (∀ i, Disjoint (Aset U X i) (allocated X)) ∧
    (∀ i, IsResented U X i → (∀ k, Resents U X k i → ¬ IsResented U X k) →
      (∀ y, ¬ Resents U X i y) →
      Disjoint (Cset U X i) (allocated X) ∧ Disjoint (Dset U X i) (allocated X)) := by
  obtain ⟨⟨hA, hO⟩, hU, _, hres⟩ := hX
  constructor
  · intro i
    rw [Finset.disjoint_left]
    intro g hg ha
    simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff] at hg
    rcases hg with ⟨j, ⟨hji, hi, hj⟩, hgj⟩ | ⟨j, ⟨hji, hi, _⟩, hgE, hgnot⟩
    · have hgE := a_sub U i j hgj
      rcases alloc_Eij hO hgE ha with h | h
      · have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨h, hgE⟩
        rw [hi] at this; simp at this
      · have : g ∈ X j ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨h, hgE⟩
        rw [hj] at this; simp at this
    · rcases alloc_Eij hO hgE ha with h | h
      · have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨h, hgE⟩
        rw [hi] at this; simp at this
      · exact hgnot h
  · intro i hi hpar hleaf
    obtain ⟨k, hk⟩ := hi
    have hXi := hres k i hk
    -- every resented j ≠ i: E_{i,j} is unallocated
    have key : ∀ j, IsResented U X j → ∀ g ∈ I.graph.Eij i j, g ∉ allocated X := by
      intro j hj g hgE ha
      have hij : i ≠ j := by
        rintro rfl; simp [Eij_self] at hgE
      obtain ⟨k', hk'⟩ := hj
      rcases alloc_Eij hO hgE ha with h | h
      · rw [hXi] at h
        -- g ∈ a_{i,k} ∩ E_{i,j} forces k = j, but j is resented and k is not
        have hkj : k = j := by
          by_contra hkj
          exact Finset.disjoint_left.1 (Eij_disj I.graph i hkj) (a_sub U i k h) hgE
        exact hpar k hk (hkj ▸ ⟨k', hk'⟩)
      · rw [hres k' j hk'] at h
        have hk'i : k' = i := by
          by_contra hne
          exact Finset.disjoint_left.1 (Eij_disj I.graph j hne) (a_sub U j k' h)
            (Eij_comm I.graph i j ▸ hgE)
        exact hleaf j (hk'i ▸ hk')
    constructor
    · rw [Finset.disjoint_left]
      intro g hg ha
      simp only [Cset, Finset.mem_biUnion, resentedSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hg
      obtain ⟨j, hj, hgj⟩ := hg
      exact key j hj g (a_sub U i j hgj) ha
    · rw [Finset.disjoint_left]
      intro g hg ha
      simp only [Dset, Finset.mem_biUnion, resentedSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hg
      obtain ⟨j, hj, hgj⟩ := hg
      exact key j hj g (b_sub' U j i hgj) ha

end EFXMultigraph.S2

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable)
    (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) :
    (∀ i, Disjoint (Aset U X i) (allocated X)) ∧
    (∀ i, IsResented U X i → (∀ k, Resents U X k i → ¬ IsResented U X k) →
      (∀ y, ¬ Resents U X i y) →
      Disjoint (Cset U X i) (allocated X) ∧ Disjoint (Dset U X i) (allocated X)) :=
  EFXMultigraph.S2.obs32 U X hX
