-- Prove2me | solution 1 for EFXMultigraph.lemma_F_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:01:42.303028+00:00
-- url     : https://prove2.me/submissions/91f9c28a-05b9-4b4c-9255-1726c7932297

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_ed.hex_18.Thm_EFXMultigraph_lemma_D_1

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ}

/-! ## Multigraph facts -/

lemma mem_Eij (Γ : Multigraph n m) (i j : Fin n) (g : Fin m) :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma mem_E (Γ : Multigraph n m) (i : Fin n) (g : Fin m) : g ∈ Γ.E i ↔ i ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp only [mem_Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g; simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_subset_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left _ _

lemma Eij_subset_E' (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E j := by
  rw [Eij_comm]; exact Eij_subset_E Γ j i

lemma Eij_disj (Γ : Multigraph n m) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_Eij] at h1 h2; rw [h1] at h2
  rcases Sym2.eq_iff.1 h2 with ⟨_, h⟩ | ⟨h, h'⟩
  · exact hjk h
  · exact hjk (h'.trans h)

lemma E_disj_Eij (Γ : Multigraph n m) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    Disjoint (Γ.E i) (Γ.Eij j k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_E] at h1; rw [mem_Eij] at h2; rw [h2] at h1
  rcases Sym2.mem_iff.1 h1 with h | h
  · exact hij h
  · exact hik h

/-- Two "edge classes" `E_{a,b}` and `E_{c,d}` sharing a good have the same endpoints. -/
lemma Eij_inter_eq (Γ : Multigraph n m) {i j k l : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij k l) : s(i, j) = s(k, l) := by
  rw [mem_Eij] at h1 h2; rw [← h1, ← h2]

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = Finset.univ.biUnion (Γ.Eij i) := by
  ext g; simp only [mem_E, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_Eij]
  constructor
  · intro h; exact ⟨Sym2.Mem.other h, (Sym2.other_spec h).symm⟩
  · rintro ⟨j, hj⟩; rw [hj]; exact Sym2.mem_mk_left _ _

/-! ## Cancelable valuations -/

section Val

variable {α : Type*} [DecidableEq α]

lemma cancel_union {v : Finset α → ℝ} (hc : IsCancelable v) {S T : Finset α} :
    ∀ (R : Finset α), Disjoint R (S ∪ T) → v S ≤ v T → v (S ∪ R) ≤ v (T ∪ R) := by
  intro R
  induction R using Finset.induction_on with
  | empty => intro _ h; simpa using h
  | insert g R hg ih =>
    intro hd h
    have hd' : Disjoint R (S ∪ T) := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hd
    have h1 := ih hd' h
    have hgS : g ∉ S ∪ T := Finset.disjoint_left.1 hd (Finset.mem_insert_self _ _)
    by_contra hlt
    push Not at hlt
    have e1 : S ∪ insert g R = insert g (S ∪ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have e2 : T ∪ insert g R = insert g (T ∪ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [e1, e2] at hlt
    have hg' : g ∉ (S ∪ R) ∪ (T ∪ R) := by
      simp only [Finset.mem_union, not_or] at hgS ⊢; exact ⟨⟨hgS.1, hg⟩, hgS.2, hg⟩
    have := hc (S ∪ R) (T ∪ R) g hg' hlt
    linarith

lemma obs21 {v : Finset α → ℝ} (hc : IsCancelable v) {S T Q R : Finset α}
    (hST : v S ≤ v T) (hQR : v Q ≤ v R) (hd : Disjoint (S ∪ T) (Q ∪ R)) :
    v (S ∪ Q) ≤ v (T ∪ R) := by
  have h1 : v (S ∪ Q) ≤ v (T ∪ Q) :=
    cancel_union hc Q (Finset.disjoint_of_subset_left Finset.subset_union_left hd.symm) hST
  have h2 : v (Q ∪ T) ≤ v (R ∪ T) :=
    cancel_union hc T (Finset.disjoint_of_subset_left Finset.subset_union_right hd) hQR
  rw [Finset.union_comm Q T, Finset.union_comm R T] at h2
  linarith

lemma sum_le {ι : Type*} [DecidableEq ι] {v : Finset α → ℝ} (hc : IsCancelable v)
    (f g : ι → Finset α) :
    ∀ (s : Finset ι), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i ∪ g i) (f j ∪ g j)) →
      (∀ i ∈ s, v (f i) ≤ v (g i)) → v (s.biUnion f) ≤ v (s.biUnion g) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro hd h
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    apply obs21 hc (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_biUnion] at hx'
    rcases hx' with ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩ <;>
    · have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact Finset.disjoint_left.1 (hd a (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) hne) hx (by simp [hxj])

end Val

/-! ## Instances -/

variable (I : MultigraphInstance n m)

lemma v_inter_E (i : Fin n) (S : Finset (Fin m)) : I.v i S = I.v i (S ∩ I.graph.E i) :=
  I.supported i S

lemma v_mono (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T :=
  I.mono i S T h

/-- Componentwise comparison over the edge classes at agent `p`. -/
lemma comp_le (hI : I.Cancelable) (p : Fin n) (S T : Finset (Fin m))
    (h : ∀ q, I.v p (S ∩ I.graph.Eij p q) ≤ I.v p (T ∩ I.graph.Eij p q)) :
    I.v p S ≤ I.v p T := by
  have hS : S ∩ I.graph.E p = Finset.univ.biUnion (fun q => S ∩ I.graph.Eij p q) := by
    rw [E_eq_biUnion, Finset.inter_biUnion]
  have hT : T ∩ I.graph.E p = Finset.univ.biUnion (fun q => T ∩ I.graph.Eij p q) := by
    rw [E_eq_biUnion, Finset.inter_biUnion]
  rw [v_inter_E I p S, v_inter_E I p T, hS, hT]
  apply sum_le (hI p) _ _ _ _ (fun q _ => h q)
  intro i _ j _ hij
  exact Finset.disjoint_of_subset_left (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)
    (Finset.disjoint_of_subset_right (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right) (Eij_disj I.graph p hij))

/-! ## Unit bundle facts -/

variable {I} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left
lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right
lemma E_sdiff_a (i j : Fin n) : I.graph.Eij i j \ U.a i j = U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_left]; exact (U.disjoint i j).symm.sdiff_eq_left
lemma E_sdiff_b (i j : Fin n) : I.graph.Eij i j \ U.b i j = U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_right]; exact (U.disjoint i j).sdiff_eq_left

/-- Every unit bundle of `E_{i,j}` is worth at most `a_{i,j}` to agent `i`. -/
lemma le_a_ij (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
      I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, U.a_ge_b i j⟩

lemma b_le_ji (i j : Fin n) :
    I.v i (U.b i j) ≤ I.v i (U.a j i) ∧ I.v i (U.b i j) ≤ I.v i (U.b j i) := by
  have h := (U.balanced i j).2
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩


/-! ## Allocation facts -/

variable {U}

lemma orient_mem {X : Alloc n m} (hO : IsOrientation I.graph X) {i j l : Fin n} {g : Fin m}
    (hg : g ∈ I.graph.Eij i j) (hl : g ∈ X l) : l = i ∨ l = j := by
  by_contra h
  push Not at h
  exact Finset.disjoint_left.1 (E_disj_Eij I.graph h.1 h.2) (hO.2 l hl) hg

lemma inter_empty_of_ne {X : Alloc n m} (hO : IsOrientation I.graph X) {i j l : Fin n}
    (hi : l ≠ i) (hj : l ≠ j) : X l ∩ I.graph.Eij i j = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hl hg; rcases orient_mem hO hg hl with h | h <;> contradiction

lemma disj_alloc_iff {X : Alloc n m} {B : Finset (Fin m)} :
    Disjoint B (allocated X) ↔ ∀ l, Disjoint B (X l) := by
  simp [allocated, Finset.disjoint_biUnion_right]

lemma unalloc_of {X : Alloc n m} (hO : IsOrientation I.graph X) {i j : Fin n}
    {B : Finset (Fin m)} (hB : B ⊆ I.graph.Eij i j) (hi : Disjoint B (X i))
    (hj : Disjoint B (X j)) : Disjoint B (allocated X) := by
  rw [disj_alloc_iff]; intro l
  by_cases hli : l = i
  · subst hli; exact hi
  by_cases hlj : l = j
  · subst hlj; exact hj
  rw [Finset.disjoint_left]; intro g hgB hgl
  rcases orient_mem hO (hB hgB) hgl with h | h <;> contradiction

lemma isUnit_a {i j : Fin n} (h : i ≠ j) : U.IsUnit (U.a i j) := ⟨i, j, h, Or.inl rfl⟩
lemma isUnit_b {i j : Fin n} (h : i ≠ j) : U.IsUnit (U.b i j) := ⟨i, j, h, Or.inr rfl⟩

/-- Lemma 2.5, first part: in a unitary orientation `X_j ⪰_j b_{i,j}`. -/
lemma b_le_X {X : Alloc n m} (hO : IsOrientation I.graph X) (hU : IsUnitary U X) (i j : Fin n) :
    I.v j (U.b i j) ≤ I.v j (X j) := by
  by_cases hij : i = j
  · subst hij
    have : U.b i i = ∅ := by
      have := b_sub U i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this
    rw [this]; exact I.mono _ _ _ (Finset.empty_subset _)
  rcases (hU j).1 i hij with h | h | h
  · -- X_j ∩ E_{j,i} = a_{j,i}
    have h1 : U.a j i ⊆ X j := by rw [← h]; exact Finset.inter_subset_left
    exact le_trans (le_a_ij U j i).2.1 (I.mono _ _ _ h1)
  · have h1 : U.b i j ⊆ X j := by
      have : X j ∩ I.graph.Eij j i = U.b i j := h
      rw [← this]; exact Finset.inter_subset_left
    exact I.mono _ _ _ h1
  · -- X_j ∩ E_{j,i} = ∅
    rcases (hU i).1 j (Ne.symm hij) with h' | h' | h'
    · -- X_i holds a_{i,j}: b_{i,j} unallocated
      apply (hU j).2 _ (isUnit_b hij)
      apply unalloc_of hO (b_sub U i j)
      · have : X i ∩ I.graph.Eij i j = U.a i j := h'
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ U.a i j := by rw [← this]; exact Finset.mem_inter.2 ⟨hgX, b_sub U i j hgb⟩
        exact Finset.disjoint_left.1 (U.disjoint i j) this hgb
      · have : X j ∩ I.graph.Eij j i = ∅ := h
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, by
          rw [Eij_comm]; exact b_sub U i j hgb⟩
        rw [h] at this; simp at this
    · -- X_i holds b_{j,i}: a_{j,i} unallocated
      have hu : I.v j (U.a j i) ≤ I.v j (X j) := by
        apply (hU j).2 _ (isUnit_a (Ne.symm hij))
        apply unalloc_of hO (a_sub U j i)
        · have : X j ∩ I.graph.Eij j i = ∅ := h
          rw [Finset.disjoint_left]; intro g hga hgX
          have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, a_sub U j i hga⟩
          rw [h] at this; simp at this
        · have : X i ∩ I.graph.Eij i j = U.b j i := h'
          rw [Finset.disjoint_left]; intro g hga hgX
          have : g ∈ U.b j i := by
            rw [← this]; exact Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact a_sub U j i hga⟩
          exact Finset.disjoint_left.1 (U.disjoint j i) hga this
      exact le_trans (le_a_ij U j i).2.1 hu
    · -- nothing allocated: b_{i,j} unallocated
      apply (hU j).2 _ (isUnit_b hij)
      apply unalloc_of hO (b_sub U i j)
      · have : X i ∩ I.graph.Eij i j = ∅ := h'
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgX, b_sub U i j hgb⟩
        rw [h'] at this; simp at this
      · have : X j ∩ I.graph.Eij j i = ∅ := h
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, by
          rw [Eij_comm]; exact b_sub U i j hgb⟩
        rw [h] at this; simp at this


lemma sub_of_holds {X : Alloc n m} {i j : Fin n} {B : Finset (Fin m)}
    (h : Holds I.graph X i j B) : B ⊆ X i := by
  rw [← h]; exact Finset.inter_subset_left

lemma resent_nonempty {X : Alloc n m} (hB : IsBasic U X) {x j : Fin n} (h : Resents U X x j) :
    (U.a j x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hXj : X j = ∅ := by rw [hB.2.2.2 x j h, hne]
  obtain ⟨hxj, hlt⟩ := h
  rcases (hB.2.1 x).1 j (Ne.symm hxj) with h1 | h1 | h1
  · linarith [I.mono x _ _ (sub_of_holds h1)]
  · have hb : U.b j x = I.graph.Eij j x := by rw [← E_sdiff_a U j x, hne, Finset.sdiff_empty]
    have : U.a x j ⊆ X x := by
      intro g hg
      have : g ∈ U.b j x := by rw [hb, Eij_comm]; exact a_sub U x j hg
      exact sub_of_holds h1 this
    linarith [I.mono x _ _ this]
  · have hun : Disjoint (U.a x j) (allocated X) := by
      apply unalloc_of hB.1 (a_sub U x j)
      · rw [Finset.disjoint_left]; intro g hga hgX
        have : g ∈ X x ∩ I.graph.Eij x j := Finset.mem_inter.2 ⟨hgX, a_sub U x j hga⟩
        rw [show X x ∩ I.graph.Eij x j = ∅ from h1] at this; simp at this
      · rw [hXj]; exact Finset.disjoint_empty_right _
    linarith [(hB.2.1 x).2 _ (isUnit_a hxj) hun]

lemma resent_unique {X : Alloc n m} (hB : IsBasic U X) {x y j : Fin n} (hx : Resents U X x j)
    (hy : Resents U X y j) : x = y := by
  by_contra hxy
  have e : U.a j x = U.a j y := by rw [← hB.2.2.2 x j hx, ← hB.2.2.2 y j hy]
  obtain ⟨g, hg⟩ := resent_nonempty hB hx
  have h1 := a_sub U j x hg
  have h2 := a_sub U j y (e ▸ hg)
  exact Finset.disjoint_left.1 (Eij_disj I.graph j hxy) h1 h2

lemma resenter_not_resented {X : Alloc n m} (hH : IsHeightOne U X) {x j : Fin n}
    (h : Resents U X x j) : ¬ IsResented U X x := by
  rintro ⟨w, hw⟩; exact hH.2 w x j hw h

lemma resented_not_resenter {X : Alloc n m} (hH : IsHeightOne U X) {x j : Fin n}
    (h : Resents U X x j) (y : Fin n) : ¬ Resents U X j y := hH.2 x j y h

/-! ## The set `A_q(X)` restricted to `E_{q,j}` -/

variable (U)

lemma mem_Aset_of_mem {X : Alloc n m} {q j : Fin n} {g : Fin m} (hg : g ∈ I.graph.Eij q j) :
    g ∈ Aset U X q ↔
      (j ≠ q ∧ X q ∩ I.graph.Eij q j = ∅ ∧ X j ∩ I.graph.Eij q j = ∅ ∧ g ∈ U.a q j) ∨
      (j ≠ q ∧ X q ∩ I.graph.Eij q j = ∅ ∧ (X j ∩ I.graph.Eij q j).Nonempty ∧ g ∉ X j) := by
  unfold Aset
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro (⟨j', ⟨h1, h2, h3⟩, hga⟩ | ⟨j', ⟨h1, h2, h3⟩, hgE, hgX⟩)
    · have : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (Eij_disj I.graph q hne) (a_sub U q j' hga) hg
      subst this; exact Or.inl ⟨h1, h2, h3, hga⟩
    · have : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (Eij_disj I.graph q hne) hgE hg
      subst this; exact Or.inr ⟨h1, h2, h3, hgX⟩
  · rintro (⟨h1, h2, h3, hga⟩ | ⟨h1, h2, h3, hgX⟩)
    · exact Or.inl ⟨j, ⟨h1, h2, h3⟩, hga⟩
    · exact Or.inr ⟨j, ⟨h1, h2, h3⟩, hg, hgX⟩

lemma Aset_inter_empty {X : Alloc n m} {q j : Fin n} (hjq : j ≠ q)
    (hq : X q ∩ I.graph.Eij q j = ∅) (hj : X j ∩ I.graph.Eij q j = ∅) :
    Aset U X q ∩ I.graph.Eij q j = U.a q j := by
  ext g; simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hA, hg⟩
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩
    · exact h
    · rw [hj] at h; simp at h
  · intro ha
    have hg := a_sub U q j ha
    exact ⟨(mem_Aset_of_mem U hg).2 (Or.inl ⟨hjq, hq, hj, ha⟩), hg⟩

lemma Aset_inter_nonempty {X : Alloc n m} {q j : Fin n} (hjq : j ≠ q)
    (hq : X q ∩ I.graph.Eij q j = ∅) (hj : (X j ∩ I.graph.Eij q j).Nonempty) :
    Aset U X q ∩ I.graph.Eij q j = I.graph.Eij q j \ X j := by
  ext g; simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hA, hg⟩
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩
    · rw [h] at hj; simp at hj
    · exact ⟨hg, h⟩
  · rintro ⟨hg, hgX⟩
    exact ⟨(mem_Aset_of_mem U hg).2 (Or.inr ⟨hjq, hq, hj, hgX⟩), hg⟩

lemma Aset_inter_of_q {X : Alloc n m} {q j : Fin n} (hq : (X q ∩ I.graph.Eij q j).Nonempty) :
    Aset U X q ∩ I.graph.Eij q j = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hA hg
  rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩ <;>
  · rw [h] at hq; simp at hq

lemma Aset_subset_E (X : Alloc n m) (q : Fin n) : Aset U X q ⊆ I.graph.E q := by
  intro g hg
  unfold Aset at hg
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff] at hg
  rcases hg with ⟨j, -, h⟩ | ⟨j, -, h, -⟩
  · exact Eij_subset_E I.graph q j (a_sub U q j h)
  · exact Eij_subset_E I.graph q j h

/-- Observation 3.2, first part: `A_q(X)` is unallocated in an orientation. -/
lemma Aset_unalloc {X : Alloc n m} (hO : IsOrientation I.graph X) (q : Fin n) :
    Disjoint (Aset U X q) (allocated X) := by
  rw [disj_alloc_iff]; intro l
  rw [Finset.disjoint_left]; intro g hA hgl
  have hgE := Aset_subset_E U X q hA
  rw [E_eq_biUnion, Finset.mem_biUnion] at hgE
  obtain ⟨j, -, hg⟩ := hgE
  rcases orient_mem hO hg hgl with h | h
  · subst h
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩ <;>
    · have : g ∈ X l ∩ I.graph.Eij l j := Finset.mem_inter.2 ⟨hgl, hg⟩
      rw [h] at this; simp at this
  · subst h
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩
    · have : g ∈ X l ∩ I.graph.Eij q l := Finset.mem_inter.2 ⟨hgl, hg⟩
      rw [h] at this; simp at this
    · exact h hgl

/-! ## Rule 4 bound -/

lemma rule4_le {X' : Alloc n m}
    (hR4 : ∀ i j, i ≠ j →
      ∃ A B : Finset (Fin m), ((A = U.a i j ∧ B = U.b i j) ∨ (A = U.a j i ∧ B = U.b j i)) ∧
        ∀ l, X' l ∩ I.graph.Eij i j = ∅ ∨ X' l ∩ I.graph.Eij i j = A ∨
          X' l ∩ I.graph.Eij i j = B)
    (q j l : Fin n) : I.v q (X' l ∩ I.graph.Eij q j) ≤ I.v q (U.a q j) := by
  by_cases hqj : q = j
  · subst hqj; rw [Eij_self, Finset.inter_empty]; exact I.mono _ _ _ (Finset.empty_subset _)
  obtain ⟨A, B, hAB, hl⟩ := hR4 q j hqj
  have h := le_a_ij U q j
  rcases hl l with e | e | e <;> rw [e]
  · exact I.mono _ _ _ (Finset.empty_subset _)
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_refl _
    · exact h.1
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.2.2
    · exact h.2.1

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ}

/-! ## Raw (table-based) versions of discrete operations -/

/-- `A_i(X)` computed from the raw multigraph and table `a`. -/
noncomputable def AsetR (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

lemma AsetR_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i : Fin n) :
    AsetR I.graph U.a X i = Aset U X i := rfl

noncomputable def updateU1R (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (i j : Fin n) : Alloc n m :=
  Function.update (Function.update X j (b i j ∪ AsetR Γ a X j)) i (a i j)

lemma updateU1R_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i j : Fin n) :
    updateU1R I.graph U.a U.b X i j = updateU1 U X i j := rfl

/-- Padding: every agent holding nothing, not (formally) holding a unit bundle, and having a
partner `j` that holds a nonempty bundle avoiding `E_{y,j}`, receives the free bundle `a_{y,j}`. -/
noncomputable def padR (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) : Alloc n m :=
  fun y => if h : X y = ∅ ∧ ¬ (∃ j, j ≠ y ∧ (X y = a y j ∨ X y = b j y)) ∧
      ∃ j, j ≠ y ∧ X j ≠ ∅ ∧ X j ∩ Γ.Eij y j = ∅ then a y (Classical.choose h.2.2) else X y

section Pad

variable {I : MultigraphInstance n m} {U : UnitBundles I}

lemma padR_cases (X : Alloc n m) (y : Fin n) :
    padR I.graph U.a U.b X y = X y ∨
      (X y = ∅ ∧ ¬ HoldsExactlyOneUnit U X y ∧ ∃ j, j ≠ y ∧ X j ≠ ∅ ∧
        X j ∩ I.graph.Eij y j = ∅ ∧ padR I.graph U.a U.b X y = U.a y j) := by
  unfold padR
  split_ifs with h
  · right
    obtain ⟨hj1, hj2, hj3⟩ := Classical.choose_spec h.2.2
    exact ⟨h.1, h.2.1, _, hj1, hj2, hj3, rfl⟩
  · left; rfl

lemma padR_of_heo (X : Alloc n m) (y : Fin n) (h : HoldsExactlyOneUnit U X y) :
    padR I.graph U.a U.b X y = X y := by
  rcases padR_cases (U := U) X y with e | ⟨-, hn, -⟩
  · exact e
  · exact absurd h hn

lemma padR_of_ne (X : Alloc n m) (y : Fin n) (h : X y ≠ ∅) :
    padR I.graph U.a U.b X y = X y := by
  rcases padR_cases (U := U) X y with e | ⟨he, -⟩
  · exact e
  · exact absurd he h

lemma padR_heo (X : Alloc n m) (y : Fin n) (hy : X y = ∅)
    (hj : ∃ j, j ≠ y ∧ X j ≠ ∅ ∧ X j ∩ I.graph.Eij y j = ∅) :
    HoldsExactlyOneUnit U (padR I.graph U.a U.b X) y := by
  by_cases hh : HoldsExactlyOneUnit U X y
  · rw [HoldsExactlyOneUnit, padR_of_heo X y hh]; exact hh
  · have h : X y = ∅ ∧ ¬ (∃ j, j ≠ y ∧ (X y = U.a y j ∨ X y = U.b j y)) ∧
        ∃ j, j ≠ y ∧ X j ≠ ∅ ∧ X j ∩ I.graph.Eij y j = ∅ := ⟨hy, hh, hj⟩
    refine ⟨Classical.choose h.2.2, (Classical.choose_spec h.2.2).1, Or.inl ?_⟩
    unfold padR; rw [dif_pos h]

lemma padR_sub (X : Alloc n m) (y : Fin n) : X y ⊆ padR I.graph U.a U.b X y := by
  rcases padR_cases (U := U) X y with e | ⟨he, -⟩
  · rw [e]
  · rw [he]; exact Finset.empty_subset _

lemma padR_free {X : Alloc n m} (hO : IsOrientation I.graph X) {y j : Fin n} (hjy : j ≠ y)
    (hy : X y = ∅) (hXj : X j ∩ I.graph.Eij y j = ∅) : Disjoint (U.a y j) (allocated X) := by
  apply unalloc_of hO (a_sub U y j)
  · rw [hy]; exact Finset.disjoint_empty_right _
  · rw [Finset.disjoint_left]; intro g hg hgX
    have : g ∈ X j ∩ I.graph.Eij y j := Finset.mem_inter.2 ⟨hgX, a_sub U y j hg⟩
    rw [hXj] at this; simp at this

lemma padR_val (X : Alloc n m) (hB : IsBasic U X) (y : Fin n) :
    I.v y (padR I.graph U.a U.b X y) = I.v y (X y) := by
  rcases padR_cases (U := U) X y with e | ⟨he, -, j, hjy, -, hXj, e⟩
  · rw [e]
  · rw [e]
    apply le_antisymm
    · exact (hB.2.1 y).2 _ (isUnit_a (Ne.symm hjy)) (padR_free hB.1 hjy he hXj)
    · rw [he]; exact I.mono _ _ _ (Finset.empty_subset _)

lemma padR_resents (X : Alloc n m) (hB : IsBasic U X) :
    Resents U (padR I.graph U.a U.b X) = Resents U X := by
  funext y z
  simp only [Resents, padR_val X hB y]

lemma padR_alloc_sub (X : Alloc n m) : allocated X ⊆ allocated (padR I.graph U.a U.b X) := by
  intro g hg
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg ⊢
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, padR_sub (U := U) X y hy⟩

lemma padR_heightOne (X : Alloc n m) (hH : IsHeightOne U X) :
    IsHeightOne U (padR I.graph U.a U.b X) := by
  have hB := hH.1
  have hO := hB.1
  set Y := padR I.graph U.a U.b X with hY
  have hR : Resents U Y = Resents U X := padR_resents X hB
  -- disjointness
  have hdisj : IsAllocation Y := by
    intro y z hyz
    rcases padR_cases (U := U) X y with ey | ⟨hey, -, j, hjy, hj0, hXj, ey⟩ <;>
    rcases padR_cases (U := U) X z with ez | ⟨hez, -, k, hkz, hk0, hXk, ez⟩
    · show Disjoint (Y y) (Y z); rw [hY, ey, ez]; exact hO.1 hyz
    · show Disjoint (Y y) (Y z); rw [hY, ey, ez]
      exact (disj_alloc_iff.1 (padR_free hO hkz hez hXk) y).symm
    · show Disjoint (Y y) (Y z); rw [hY, ey, ez]
      exact disj_alloc_iff.1 (padR_free hO hjy hey hXj) z
    · show Disjoint (Y y) (Y z); rw [hY, ey, ez]
      rw [Finset.disjoint_left]; intro g h1 h2
      have e := Eij_inter_eq I.graph (a_sub U y j h1) (a_sub U z k h2)
      rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, h'⟩
      · exact hyz h
      · exact hk0 (by rw [← h]; exact hey)
  have hsubE : ∀ y, Y y ⊆ I.graph.E y := by
    intro y
    rcases padR_cases (U := U) X y with ey | ⟨-, -, j, -, -, -, ey⟩
    · rw [hY, ey]; exact hO.2 y
    · rw [hY, ey]; exact (a_sub U y j).trans (Eij_subset_E I.graph y j)
  have hun : ∀ y, UnitaryFor U Y y := by
    intro y
    refine ⟨?_, ?_⟩
    · intro j hjy
      rcases padR_cases (U := U) X y with ey | ⟨-, -, k, hky, -, -, ey⟩
      · show Holds I.graph Y y j (U.a y j) ∨ Holds I.graph Y y j (U.b j y) ∨ Holds I.graph Y y j ∅
        unfold Holds; rw [hY, ey]; exact (hB.2.1 y).1 j hjy
      · show Holds I.graph Y y j (U.a y j) ∨ Holds I.graph Y y j (U.b j y) ∨ Holds I.graph Y y j ∅
        unfold Holds; rw [hY, ey]
        by_cases hjk : j = k
        · subst hjk; left; exact Finset.inter_eq_left.2 (a_sub U y j)
        · right; right
          exact Finset.disjoint_iff_inter_eq_empty.1
            (Finset.disjoint_of_subset_left (a_sub U y k) (Eij_disj I.graph y (Ne.symm hjk)))
    · intro B hBu hBd
      have hBd' : Disjoint B (allocated X) :=
        Finset.disjoint_of_subset_right (padR_alloc_sub (U := U) X) hBd
      rw [padR_val X hB y]
      exact (hB.2.1 y).2 B hBu hBd'
  refine ⟨⟨⟨hdisj, hsubE⟩, hun, ?_, ?_⟩, ?_⟩
  · unfold ResentForest; rw [hR]; exact hB.2.2.1
  · intro i j hij
    rw [hR] at hij
    have e := hB.2.2.2 i j hij
    have hheo : HoldsExactlyOneUnit U X j := ⟨i, hij.1, Or.inl e⟩
    show Y j = U.a j i
    rw [hY, padR_of_heo X j hheo, e]
  · intro u w z h1 h2
    rw [hR] at h1 h2
    exact hH.2 u w z h1 h2

end Pad

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD.U1W

open EFXMultigraph EFXMultigraph.PKGD

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

lemma upd_i (X : Alloc n m) (i j : Fin n) : updateU1 U X i j i = U.a i j := by
  unfold updateU1; rw [Function.update_self]

lemma upd_j (X : Alloc n m) {i j : Fin n} (h : i ≠ j) :
    updateU1 U X i j j = U.b i j ∪ Aset U X j := by
  unfold updateU1; rw [Function.update_of_ne (Ne.symm h), Function.update_self]

lemma upd_o (X : Alloc n m) {i j x : Fin n} (hi : x ≠ i) (hj : x ≠ j) :
    updateU1 U X i j x = X x := by
  unfold updateU1; rw [Function.update_of_ne hi, Function.update_of_ne hj]

lemma unit_le_a {B : Finset (Fin m)} (hB : U.IsUnit B) {i l : Fin n}
    (hsub : B ⊆ I.graph.Eij i l) : I.v i B ≤ I.v i (U.a i l) := by
  rcases B.eq_empty_or_nonempty with he | ⟨g, hg⟩
  · rw [he]; exact v_mono I i (Finset.empty_subset _)
  obtain ⟨p, q, hpq, hBf⟩ := hB
  have hg1 : g ∈ I.graph.Eij p q := by
    rcases hBf with rfl | rfl
    · exact a_sub U p q hg
    · exact b_sub U p q hg
  have e := Eij_inter_eq I.graph hg1 (hsub hg)
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hBf with rfl | rfl
    · exact le_refl _
    · exact U.a_ge_b p q
  · rcases hBf with rfl | rfl
    · exact (le_a_ij U q p).1
    · exact (le_a_ij U q p).2.1

/-- Update rule U1 under the (weaker) precondition `b_{i,j} ∪ A_j(X) ≻_j X_j = a_{j,i}`. -/
def U1App (U : UnitBundles I) (X : Alloc n m) (i j : Fin n) : Prop :=
  IsHeightOne U X ∧ Resents U X i j ∧ X j = U.a j i ∧ I.v j (X j) < I.v j (U.b i j ∪ Aset U X j)

section

variable {X : Alloc n m} {i j : Fin n} (hA : U1App U X i j)
include hA

lemma hij : i ≠ j := hA.2.1.1

lemma Xj_inter : X j ∩ I.graph.Eij j i = U.a j i := by
  rw [hA.2.2.1]; exact Finset.inter_eq_left.2 (a_sub U j i)

lemma aset_disj : Disjoint (Aset U X j) (I.graph.Eij j i) := by
  have hne : (X j ∩ I.graph.Eij j i).Nonempty := by
    rw [Xj_inter hA]; exact resent_nonempty hA.1.1 hA.2.1
  exact Finset.disjoint_iff_inter_eq_empty.2 (Aset_inter_of_q U hne)

lemma improve_i : I.v i (X i) < I.v i (updateU1 U X i j i) := by
  rw [upd_i]; exact hA.2.1.2

lemma improve_j (hI : I.Cancelable) : I.v j (X j) < I.v j (updateU1 U X i j j) := by
  rw [upd_j X (hij hA)]; exact hA.2.2.2

lemma improve_all (hI : I.Cancelable) (x : Fin n) :
    I.v x (X x) ≤ I.v x (updateU1 U X i j x) := by
  by_cases hxi : x = i
  · rw [hxi]; exact (improve_i hA).le
  by_cases hxj : x = j
  · rw [hxj]; exact (improve_j hA hI).le
  rw [upd_o X hxi hxj]

lemma resents_sub (hI : I.Cancelable) {x y : Fin n} (h : Resents U (updateU1 U X i j) x y) :
    Resents U X x y :=
  ⟨h.1, lt_of_le_of_lt (improve_all hA hI x) h.2⟩

lemma not_res_ij : ¬ Resents U (updateU1 U X i j) i j := by
  rintro ⟨-, hlt⟩; rw [upd_i] at hlt; exact lt_irrefl _ hlt

lemma i_not_res_X : ¬ IsResented U X i := by
  rintro ⟨x, hx⟩; exact hA.1.2 x i j hx hA.2.1

lemma not_res_i (hI : I.Cancelable) : ¬ IsResented U (updateU1 U X i j) i := by
  rintro ⟨x, hx⟩; exact i_not_res_X hA ⟨x, resents_sub hA hI hx⟩

lemma not_res_j (hI : I.Cancelable) : ¬ IsResented U (updateU1 U X i j) j := by
  rintro ⟨x, hx⟩
  have hxi := resent_unique hA.1.1 (resents_sub hA hI hx) hA.2.1
  rw [hxi] at hx; exact not_res_ij hA hx

lemma Eij_cov : I.graph.Eij i j ⊆ updateU1 U X i j i ∪ updateU1 U X i j j := by
  rw [upd_i, upd_j X (hij hA), ← U.cover i j]
  exact Finset.union_subset_union (subset_refl _) Finset.subset_union_left

lemma orient : IsOrientation I.graph (updateU1 U X i j) := by
  have hO := hA.1.1.1
  have hij' := hij hA
  have D1 : ∀ y, y ≠ i → Disjoint (updateU1 U X i j i) (updateU1 U X i j y) := by
    intro y hyi
    rw [upd_i]
    by_cases hyj : y = j
    · rw [hyj, upd_j X hij', Finset.disjoint_union_right]
      refine ⟨U.disjoint i j, ?_⟩
      exact ((aset_disj hA).mono_right (by rw [Eij_comm]; exact a_sub U i j)).symm
    · rw [upd_o X hyi hyj]
      exact Finset.disjoint_iff_inter_eq_empty.2 (by
        rw [Finset.inter_comm]
        exact Finset.subset_empty.1 ((Finset.inter_subset_inter_left (a_sub U i j)).trans
          (by rw [inter_empty_of_ne hO hyi hyj])))
  have D2 : ∀ y, y ≠ i → y ≠ j → Disjoint (updateU1 U X i j j) (updateU1 U X i j y) := by
    intro y hyi hyj
    rw [upd_j X hij', upd_o X hyi hyj, Finset.disjoint_union_left]
    refine ⟨?_, (disj_alloc_iff.1 (Aset_unalloc U hO j)) y⟩
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
    exact Finset.subset_empty.1 ((Finset.inter_subset_inter_left (b_sub U i j)).trans
      (by rw [inter_empty_of_ne hO hyi hyj]))
  refine ⟨?_, ?_⟩
  · intro x y hxy
    by_cases hxi : x = i
    · rw [hxi]; exact D1 y (fun h => hxy (hxi.trans h.symm))
    by_cases hyi : y = i
    · rw [hyi]; exact (D1 x hxi).symm
    by_cases hxj : x = j
    · rw [hxj]; exact D2 y hyi (fun h => hxy (hxj.trans h.symm))
    by_cases hyj : y = j
    · rw [hyj]; exact (D2 x hxi hxj).symm
    rw [upd_o X hxi hxj, upd_o X hyi hyj]; exact hO.1 hxy
  · intro x
    by_cases hxi : x = i
    · rw [hxi, upd_i]; exact (a_sub U i j).trans (Eij_subset_E I.graph i j)
    by_cases hxj : x = j
    · rw [hxj, upd_j X hij']
      exact Finset.union_subset ((b_sub U i j).trans (Eij_subset_E' I.graph i j))
        (Aset_subset_E U X j)
    rw [upd_o X hxi hxj]; exact hO.2 x

lemma unitary1 (x : Fin n) : ∀ y, y ≠ x →
    Holds I.graph (updateU1 U X i j) x y (U.a x y) ∨
      Holds I.graph (updateU1 U X i j) x y (U.b y x) ∨
      Holds I.graph (updateU1 U X i j) x y ∅ := by
  have hO := hA.1.1.1
  have hU := hA.1.1.2.1
  have hij' := hij hA
  intro y hyx
  unfold Holds
  by_cases hxi : x = i
  · subst hxi
    rw [upd_i]
    by_cases hyj : y = j
    · subst hyj; exact Or.inl (Finset.inter_eq_left.2 (a_sub U x y))
    · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.1
        ((Eij_disj I.graph x (Ne.symm hyj)).mono_left (a_sub U x j))))
  by_cases hxj : x = j
  · subst hxj
    rw [upd_j X hij', Finset.union_inter_distrib_right]
    by_cases hyi : y = i
    · subst hyi
      refine Or.inr (Or.inl ?_)
      rw [Finset.disjoint_iff_inter_eq_empty.1 (aset_disj hA), Finset.union_empty]
      exact Finset.inter_eq_left.2 (by rw [Eij_comm]; exact b_sub U y x)
    have hb : U.b i x ∩ I.graph.Eij x y = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1
        ((Eij_disj I.graph x (Ne.symm hyi)).mono_left (by rw [Eij_comm]; exact b_sub U i x))
    rw [hb, Finset.empty_union]
    have hq : X x ∩ I.graph.Eij x y = ∅ := by
      rw [hA.2.2.1]
      exact Finset.disjoint_iff_inter_eq_empty.1
        ((Eij_disj I.graph x (Ne.symm hyi)).mono_left (a_sub U x i))
    by_cases hne : (X y ∩ I.graph.Eij x y).Nonempty
    · rw [Aset_inter_nonempty U hyx hq hne]
      rcases (hU y).1 x (Ne.symm hyx) with h | h | h <;> dsimp only [Holds] at h
      · refine Or.inr (Or.inl ?_)
        rw [Eij_comm I.graph x y]
        rw [← Finset.sdiff_inter_self_right, h, E_sdiff_a]
      · refine Or.inl ?_
        rw [Eij_comm I.graph x y, ← Finset.sdiff_inter_self_right, h, ← Eij_comm I.graph x y,
          E_sdiff_b]
      · exfalso; rw [Eij_comm I.graph x y, h] at hne; simp at hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact Or.inl (Aset_inter_empty U hyx hq hne)
  · rw [upd_o X hxi hxj]; exact (hU x).1 y hyx

lemma unitary2 (hI : I.Cancelable) (x : Fin n) (B : Finset (Fin m)) (hBu : U.IsUnit B)
    (hBd : Disjoint B (allocated (updateU1 U X i j))) : I.v x B ≤ I.v x (updateU1 U X i j x) := by
  have hO := hA.1.1.1
  have hU := hA.1.1.2.1
  have hres := hA.1.1.2.2.2
  have hij' := hij hA
  by_cases hBX : Disjoint B (allocated X)
  · exact le_trans ((hU x).2 B hBu hBX) (improve_all hA hI x)
  rw [Finset.not_disjoint_iff] at hBX
  obtain ⟨g, hgB, hgX⟩ := hBX
  have hgX' : ∀ y, g ∉ updateU1 U X i j y := fun y hy =>
    Finset.disjoint_left.1 (disj_alloc_iff.1 hBd y) hgB hy
  have hgE : g ∉ I.graph.Eij i j := by
    intro h
    rcases Finset.mem_union.1 (Eij_cov hA h) with h' | h'
    · exact hgX' i h'
    · exact hgX' j h'
  obtain ⟨y, -, hgy⟩ := Finset.mem_biUnion.1 hgX
  have hyi : y = i := by
    by_contra hyi
    by_cases hyj : y = j
    · rw [hyj, hA.2.2.1] at hgy
      exact hgE (by rw [Eij_comm]; exact a_sub U j i hgy)
    · exact hgX' y (by rw [upd_o X hyi hyj]; exact hgy)
  rw [hyi] at hgy
  -- the other endpoint `l`
  obtain ⟨p, q, hpq, hBf⟩ := hBu
  have hgpq : g ∈ I.graph.Eij p q := by
    rcases hBf with rfl | rfl
    · exact a_sub U p q hgB
    · exact b_sub U p q hgB
  have hiE : i ∈ I.graph.ends g := (mem_E I.graph i g).1 (hO.2 i hgy)
  obtain ⟨l, hl⟩ := Sym2.mem_iff_exists.1 hiE
  have hgil : g ∈ I.graph.Eij i l := (mem_Eij I.graph i l g).2 hl
  have hEe : I.graph.Eij p q = I.graph.Eij i l := by
    ext g'; rw [mem_Eij, mem_Eij, Eij_inter_eq I.graph hgpq hgil]
  have hBsub : B ⊆ I.graph.Eij i l := by
    rw [← hEe]; rcases hBf with rfl | rfl
    · exact a_sub U p q
    · exact b_sub U p q
  have hBu : U.IsUnit B := ⟨p, q, hpq, hBf⟩
  have hli : l ≠ i := by
    intro h; rw [h, Eij_self] at hgil; simp at hgil
  have hlj : l ≠ j := by
    intro h; rw [h] at hgil; exact hgE hgil
  by_cases hxi : x = i
  · rw [hxi]
    refine le_trans ?_ (improve_i hA).le
    by_cases hil : Resents U X i l
    · have hXl := hres i l hil
      have hBb : B ⊆ U.b l i := by
        intro g' hg'
        have h1 : g' ∈ I.graph.Eij l i := by rw [Eij_comm]; exact hBsub hg'
        have h2 : g' ∉ U.a l i := by
          intro h
          have : g' ∈ updateU1 U X i j l := by rw [upd_o X hli hlj, hXl]; exact h
          exact Finset.disjoint_left.1 (disj_alloc_iff.1 hBd l) hg' this
        rw [← E_sdiff_a]; exact Finset.mem_sdiff.2 ⟨h1, h2⟩
      rcases (hU i).1 l hli with h | h | h <;> dsimp only [Holds] at h
      · exfalso
        have : I.v i (U.a i l) ≤ I.v i (X i) := by
          rw [← h]; exact v_mono I i Finset.inter_subset_left
        linarith [hil.2]
      · exact v_mono I i (hBb.trans (by rw [← h]; exact Finset.inter_subset_left))
      · exfalso
        have : g ∈ X i ∩ I.graph.Eij i l := Finset.mem_inter.2 ⟨hgy, hgil⟩
        rw [h] at this; simp at this
    · have : I.v i (U.a i l) ≤ I.v i (X i) := by
        by_contra hc; exact hil ⟨Ne.symm hli, lt_of_not_ge hc⟩
      exact le_trans (unit_le_a hBu hBsub) this
  by_cases hxl : x = l
  · rw [hxl]
    refine le_trans ?_ (improve_all hA hI l)
    have h1 : I.v l B ≤ I.v l (U.a l i) :=
      unit_le_a hBu (by rw [Eij_comm]; exact hBsub)
    have h2 : I.v l (U.a l i) ≤ I.v l (X l) := by
      by_contra hc; exact i_not_res_X hA ⟨l, hli, lt_of_not_ge hc⟩
    exact le_trans h1 h2
  · have : I.v x B = I.v x ∅ := by
      rw [I.supported, Finset.disjoint_iff_inter_eq_empty.1
        ((E_disj_Eij I.graph hxi hxl).mono_right hBsub).symm]
    rw [this]; exact v_mono I x (Finset.empty_subset _)

lemma heightOne (hI : I.Cancelable) : IsHeightOne U (updateU1 U X i j) := by
  have hF := hA.1.1.2.2.1
  have hres := hA.1.1.2.2.2
  have hh := hA.1.2
  refine ⟨⟨orient hA, fun x => ⟨unitary1 hA x, unitary2 hA hI x⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine hF.1.anti ?_
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab ⊢
    exact ⟨hab.1, hab.2.imp (resents_sub hA hI) (resents_sub hA hI)⟩
  · intro u w h1 h2; exact hF.2 u w (resents_sub hA hI h1) (resents_sub hA hI h2)
  · intro x y h
    have h0 := resents_sub hA hI h
    have hyi : y ≠ i := by
      intro e; rw [e] at h0; exact hh x i j h0 hA.2.1
    have hyj : y ≠ j := by
      intro e; rw [e] at h0 h
      have := resent_unique hA.1.1 h0 hA.2.1
      rw [this] at h; exact not_res_ij hA h
    rw [upd_o X hyi hyj]; exact hres x y h0
  · intro u w z h1 h2; exact hh u w z (resents_sub hA hI h1) (resents_sub hA hI h2)

end
end EFXMultigraph.PKGD.U1W

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ}

lemma a_self {I : MultigraphInstance n m} (U : UnitBundles I) (i : Fin n) : U.a i i = ∅ := by
  have := a_sub U i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

/-- If `a_{t,y} ⪯_t c` for all `y ≠ t` and `v_t(∅) ≤ c`, every unit bundle is worth at most `c`
to `t`. -/
lemma unit_le {I : MultigraphInstance n m} (U : UnitBundles I) (t : Fin n) (c : ℝ)
    (hfav : ∀ y, y ≠ t → I.v t (U.a t y) ≤ c) (h0 : I.v t ∅ ≤ c) (B : Finset (Fin m))
    (hB : U.IsUnit B) : I.v t B ≤ c := by
  obtain ⟨i, j, hij, hB⟩ := hB
  by_cases hi : i = t
  · subst hi
    rcases hB with rfl | rfl
    · exact hfav j (Ne.symm hij)
    · exact le_trans (U.a_ge_b i j) (hfav j (Ne.symm hij))
  by_cases hj : j = t
  · subst hj
    have h := le_a_ij U j i
    rcases hB with rfl | rfl
    · exact le_trans h.1 (hfav i hi)
    · exact le_trans h.2.1 (hfav i hi)
  · have hsub : B ⊆ I.graph.Eij i j := by
      rcases hB with rfl | rfl
      · exact a_sub U i j
      · exact b_sub U i j
    have he : B ∩ I.graph.E t = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hsub (E_disj_Eij I.graph (Ne.symm hi) (Ne.symm hj)).symm)
    rw [I.supported t B, he]; exact h0

lemma isResented_congr {I : MultigraphInstance n m} {U : UnitBundles I} {X Y : Alloc n m}
    (h : Resents U Y = Resents U X) (w : Fin n) : IsResented U Y w ↔ IsResented U X w := by
  unfold IsResented; rw [h]

lemma heo_congr {I : MultigraphInstance n m} {U : UnitBundles I} {X Y : Alloc n m} {x : Fin n}
    (h : Y x = X x) : HoldsExactlyOneUnit U Y x ↔ HoldsExactlyOneUnit U X x := by
  unfold HoldsExactlyOneUnit; rw [h]

lemma resents_of_eq {I : MultigraphInstance n m} {U : UnitBundles I} {X Y : Alloc n m} {x z : Fin n}
    (h : Y x = X x) : Resents U Y x z ↔ Resents U X x z := by
  unfold Resents; rw [h]

/-- The preconditions of Lemma D.1 after (U1) on the case-E pair and padding. -/
theorem F1_pre {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hE : InMainCaseE U X) (s t : Fin n) (hst : Resents U X s t)
    (hlt : I.v t (X t) < I.v t (Aset U X t ∪ U.b s t)) :
    let Y := padR I.graph U.a U.b (updateU1 U X s t)
    IsHeightOne U Y ∧ ∃ s t : Fin n, IsSupportPair U Y s t ∧
      (∀ x, x ≠ t → HoldsExactlyOneUnit U Y x) ∧ (∀ y, ¬ Resents U Y t y) ∧
      (∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)) ∧
      ∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ WeakMostResents U Y p' q' := by
  intro Y
  have hH : IsHeightOne U X := hE.1.2
  have hS := hE.1.1.2
  have hXt : X t = U.a t s := hH.1.2.2.2 s t hst
  have hAppl : U1W.U1App U X s t :=
    ⟨hH, hst, hXt, by rw [Finset.union_comm]; exact hlt⟩
  have hsp : IsSupportPair U (updateU1 U X s t) s t :=
    ⟨U1W.hij hAppl, U1W.not_res_i hAppl hI, U1W.not_res_j hAppl hI, Or.inl (U1W.upd_i X s t)⟩
  have htno : ∀ y, ¬ Resents U (updateU1 U X s t) t y :=
    fun y h => hH.2 s t y hst (U1W.resents_sub hAppl hI h)
  have hnew : ∀ x y, Resents U (updateU1 U X s t) x y → Resents U X x y :=
    fun x y h => U1W.resents_sub hAppl hI h
  have hH1 : IsHeightOne U (updateU1 U X s t) := U1W.heightOne hAppl hI
  set X1 := updateU1 U X s t with hX1
  have hts : t ≠ s := Ne.symm hst.1
  have hX1s : X1 s = U.a s t := by simp [hX1, updateU1]
  have hX1o : ∀ x, x ≠ s → x ≠ t → X1 x = X x := by
    intro x hxs hxt; simp [hX1, updateU1, Function.update_of_ne hxs, Function.update_of_ne hxt]
  have has : (U.a s t).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := hst.2; rw [hne] at this
    linarith [I.mono s _ _ (Finset.empty_subset (X s))]
  have hX1s0 : X1 s ≠ ∅ := by rw [hX1s]; exact has.ne_empty
  have hYH : IsHeightOne U Y := padR_heightOne X1 hH1
  have hRY : Resents U Y = Resents U X1 := padR_resents X1 hH1.1
  have hYs : Y s = X1 s := padR_of_ne X1 s hX1s0
  refine ⟨hYH, s, t, ⟨hsp.1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [isResented_congr hRY]; exact hsp.2.1
  · rw [isResented_congr hRY]; exact hsp.2.2.1
  · left; rw [hYs, hX1s]
  · intro x hxt
    by_cases hxs : x = s
    · subst hxs; exact ⟨t, hts, Or.inl (by rw [hYs, hX1s])⟩
    have e := hX1o x hxs hxt
    rcases hS x with h0 | hh
    · apply padR_heo X1 x (by rw [e, h0])
      refine ⟨s, Ne.symm hxs, hX1s0, ?_⟩
      rw [hX1s, Eij_comm]
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (a_sub U s t) (Eij_disj I.graph s (Ne.symm hxt)))
    · have h1 : HoldsExactlyOneUnit U X1 x := (heo_congr e).2 hh
      exact (heo_congr (padR_of_heo X1 x h1)).2 h1
  · intro y; rw [hRY]; exact htno y
  · apply unit_le U t _ _ (I.mono _ _ _ (Finset.empty_subset _))
    intro y hyt
    have hn : ¬ Resents U X t y := hH.2 s t y hst
    unfold Resents at hn; push Not at hn
    rw [← hXt]; exact hn (Ne.symm hyt)
  · -- another resenting agent
    have hD : ¬ CondD U X := hE.2.2.2.2.1
    unfold CondD at hD; push Not at hD
    obtain ⟨p1, p2, ⟨x1, hx1⟩, ⟨x2, hx2⟩, hp12⟩ := hD
    obtain ⟨p', hp's, x, hx⟩ : ∃ p', p' ≠ s ∧ ∃ x, Resents U X p' x := by
      by_cases h1 : p1 = s
      · exact ⟨p2, fun h => hp12 (h1.trans h.symm), x2, hx2⟩
      · exact ⟨p1, h1, x1, hx1⟩
    obtain ⟨q', -, hq'⟩ := Finset.exists_max_image Finset.univ (fun j => I.v p' (U.a p' j))
      ⟨p', Finset.mem_univ _⟩
    have hq'max : ∀ j, I.v p' (U.a p' j) ≤ I.v p' (U.a p' q') := fun j => hq' j (Finset.mem_univ _)
    have hpq : Resents U X p' q' := by
      refine ⟨?_, lt_of_lt_of_le hx.2 (hq'max x)⟩
      intro h; subst h
      have := lt_of_lt_of_le hx.2 (hq'max x)
      rw [a_self] at this
      linarith [I.mono p' _ _ (Finset.empty_subset (X p'))]
    have hp't : p' ≠ t := by
      intro h; subst h; exact hH.2 s p' q' hst hpq
    have hq's : q' ≠ s := by
      intro h; subst h; exact hH.2 p' q' t hpq hst
    have hq't : q' ≠ t := by
      intro h; subst h; exact hp's (resent_unique hH.1 hpq hst)
    have hpq1 : Resents U X1 p' q' := (resents_of_eq (hX1o p' hp's hp't)).2 hpq
    have hpqY : Resents U Y p' q' := by rw [hRY]; exact hpq1
    refine ⟨p', q', hp's, hp't, hq's, hq't, ?_, ?_, hYH.1.2.2.2 p' q' hpqY, hq'max⟩
    · rw [isResented_congr hRY]
      rintro ⟨z, hz⟩
      exact hH.2 z p' q' (hnew z p' hz) hpq
    · intro w hw; rw [hRY] at hw
      exact hH.2 p' q' w hpq (hnew q' w hw)

end EFXMultigraph.PKGD

open EFXMultigraph EFXMultigraph.PKGD in
theorem solution : PolyTimeEFXFrom fun n m I U X => InMainCaseE U X := by
  obtain ⟨A, p, hA⟩ := lemma_D_1
  have h4 : PolyTimeEFXFrom4 (fun n m I U X i j _ _ => InMainCaseE U X ∧ Resents U X j i ∧
      I.v i (X i) < I.v i (Aset U X i ∪ U.b j i)) :=
    ⟨fun n m Γ a b X i j _ _ => A n m Γ a b (padR Γ a b (updateU1R Γ a b X j i)), p,
      fun n m I U X i j _ _ hI hP => hA n m I U _ hI (F1_pre I hI U X hP.1 j i hP.2.1 hP.2.2)⟩
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4) ?_
  intro n m I U X _ hE
  obtain ⟨i, j, hji, hlt⟩ := hE.2.2.2.2.2
  exact ⟨i, j, i, i, hE, hji, hlt⟩

