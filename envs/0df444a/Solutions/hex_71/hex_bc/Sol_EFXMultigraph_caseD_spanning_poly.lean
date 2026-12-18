-- Prove2me | solution 1 for EFXMultigraph.caseD_spanning_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:36:35.964746+00:00
-- url     : https://prove2.me/submissions/b67449a0-907c-4e01-a479-ad43ca8594f6

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_89.hex_fa.Thm_EFXMultigraph_lemma_7_6
import Theorems.hex_f9.hex_25.Thm_EFXMultigraph_lemma_E_1
import Theorems.hex_cd.hex_e4.Thm_EFXMultigraph_caseD_noResent_poly
import Theorems.hex_8f.hex_30.Thm_EFXMultigraph_caseD_setup_exists

set_option autoImplicit false

open Classical

namespace EFXMultigraph.EAH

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

end EFXMultigraph.EAH

namespace EFXMultigraph.EASP

open EFXMultigraph EFXMultigraph.EAH

variable {n m : ℕ}

/-- The canonical orientation of the pairs used by the dumping allocations of Lemma E.4:
`(p,t)`, `(x,p)`, `(t,x)`, and `(y,x)` with `x < y`, for `x, y ∉ {p, t}`. -/
def canon (p t u w : Fin n) : Prop :=
  (u = p ∧ w = t) ∨ (u ≠ p ∧ u ≠ t ∧ w = p) ∨ (u = t ∧ w ≠ p ∧ w ≠ t) ∨
  (u ≠ p ∧ u ≠ t ∧ w ≠ p ∧ w ≠ t ∧ w < u)

lemma canon_ne {p t u w : Fin n} (hpt : p ≠ t) (h : canon p t u w) : u ≠ w := by
  simp only [canon, Fin.ext_iff, Fin.lt_def, ne_eq] at h hpt ⊢; omega

lemma canon_asymm {p t u w : Fin n} (hpt : p ≠ t) (h1 : canon p t u w) (h2 : canon p t w u) :
    False := by
  simp only [canon, Fin.ext_iff, Fin.lt_def, ne_eq] at h1 h2 hpt; omega

lemma canon_total {p t u w : Fin n} (hpt : p ≠ t) (huw : u ≠ w) :
    canon p t u w ∨ canon p t w u := by
  simp only [canon, Fin.ext_iff, Fin.lt_def, ne_eq] at huw hpt ⊢; omega

/-- The part of the partition `(a_{u,w}, b_{u,w})` given to agent `z`. -/
noncomputable def piece (a b : Fin n → Fin n → Finset (Fin m)) (oa ob : Fin n → Fin n → Fin n)
    (u w z : Fin n) : Finset (Fin m) :=
  (if oa u w = z then a u w else ∅) ∪ (if ob u w = z then b u w else ∅)

/-- The allocation giving, for every canonical pair `(u, w)`, `a_{u,w}` to `oa u w` and `b_{u,w}`
to `ob u w`. -/
noncomputable def oAlloc (a b : Fin n → Fin n → Finset (Fin m)) (p t : Fin n)
    (oa ob : Fin n → Fin n → Fin n) : Alloc n m := fun z =>
  (Finset.univ.filter (fun e : Fin n × Fin n => canon p t e.1 e.2)).biUnion
    (fun e => piece a b oa ob e.1 e.2 z)

lemma mem_ite_empty {c : Prop} [Decidable c] {A : Finset (Fin m)} {g : Fin m}
    (h : g ∈ (if c then A else ∅)) : c ∧ g ∈ A := by
  split_ifs at h with hc
  · exact ⟨hc, h⟩
  · simp at h

section
variable {I : MultigraphInstance n m} (U : UnitBundles I) {p t : Fin n}
  (oa ob : Fin n → Fin n → Fin n)

lemma piece_sub (u w z : Fin n) : piece U.a U.b oa ob u w z ⊆ I.graph.Eij u w := by
  unfold piece
  apply Finset.union_subset
  · split_ifs
    · exact a_sub U u w
    · exact Finset.empty_subset _
  · split_ifs
    · exact b_sub U u w
    · exact Finset.empty_subset _

lemma mem_oAlloc {z : Fin n} {g : Fin m} :
    g ∈ oAlloc U.a U.b p t oa ob z ↔ ∃ u w, canon p t u w ∧ g ∈ piece U.a U.b oa ob u w z := by
  simp [oAlloc]

lemma piece_sub_alloc {u w z : Fin n} (h : canon p t u w) :
    piece U.a U.b oa ob u w z ⊆ oAlloc U.a U.b p t oa ob z := by
  intro g hg; exact (mem_oAlloc U oa ob).2 ⟨u, w, h, hg⟩

lemma canon_unique (hpt : p ≠ t) {u w u' w' : Fin n} {g : Fin m} (h : canon p t u w)
    (h' : canon p t u' w') (hg : g ∈ I.graph.Eij u w) (hg' : g ∈ I.graph.Eij u' w') :
    u = u' ∧ w = w' := by
  rcases Sym2.eq_iff.1 (Eij_inter_eq I.graph hg hg') with e | ⟨e1, e2⟩
  · exact e
  · subst e1; subst e2; exact (canon_asymm hpt h h').elim

lemma inter_canon (hpt : p ≠ t) {u w z : Fin n} (h : canon p t u w) :
    oAlloc U.a U.b p t oa ob z ∩ I.graph.Eij u w = piece U.a U.b oa ob u w z := by
  ext g; simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hg, hgE⟩
    obtain ⟨u', w', h', hg'⟩ := (mem_oAlloc U oa ob).1 hg
    obtain ⟨rfl, rfl⟩ := canon_unique (I := I) hpt h' h (piece_sub U oa ob u' w' z hg') hgE
    exact hg'
  · intro hg
    exact ⟨piece_sub_alloc U oa ob h hg, piece_sub U oa ob u w z hg⟩

lemma inter_E (hpt : p ≠ t) (i q z : Fin n) :
    oAlloc U.a U.b p t oa ob z ∩ I.graph.Eij i q =
      if canon p t i q then piece U.a U.b oa ob i q z
      else if canon p t q i then piece U.a U.b oa ob q i z else ∅ := by
  split_ifs with h1 h2
  · exact inter_canon U oa ob hpt h1
  · rw [Eij_comm]; exact inter_canon U oa ob hpt h2
  · have : i = q := by
      by_contra hne; rcases canon_total hpt hne with h | h
      · exact h1 h
      · exact h2 h
    subst this; rw [Eij_self, Finset.inter_empty]

lemma isAlloc (hpt : p ≠ t) : IsAllocation (oAlloc U.a U.b p t oa ob) := by
  intro z z' hzz'
  rw [Finset.disjoint_left]
  intro g hg hg'
  obtain ⟨u, w, h, hgp⟩ := (mem_oAlloc U oa ob).1 hg
  obtain ⟨u', w', h', hgp'⟩ := (mem_oAlloc U oa ob).1 hg'
  obtain ⟨rfl, rfl⟩ := canon_unique (I := I) hpt h' h (piece_sub U oa ob u' w' z' hgp')
    (piece_sub U oa ob u w z hgp)
  unfold piece at hgp hgp'
  rw [Finset.mem_union] at hgp hgp'
  rcases hgp with h1 | h1 <;> rcases hgp' with h2 | h2 <;>
    obtain ⟨e1, h1⟩ := mem_ite_empty h1 <;> obtain ⟨e2, h2⟩ := mem_ite_empty h2
  · exact hzz' (e1.symm.trans e2)
  · exact Finset.disjoint_left.1 (U.disjoint _ _) h1 h2
  · exact Finset.disjoint_left.1 (U.disjoint _ _) h2 h1
  · exact hzz' (e1.symm.trans e2)

lemma isComplete (hpt : p ≠ t) : IsComplete (oAlloc U.a U.b p t oa ob) := by
  apply Finset.eq_univ_of_forall
  intro g
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and]
  induction h : I.graph.ends g using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := by
      intro e; subst e; exact I.graph.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have hgE : g ∈ I.graph.Eij u w := (mem_Eij I.graph u w g).2 h
    rcases canon_total hpt huw with hc | hc
    · rw [← U.cover u w] at hgE
      rcases Finset.mem_union.1 hgE with hga | hgb
      · exact ⟨oa u w, piece_sub_alloc U oa ob hc (by simp [piece, hga])⟩
      · exact ⟨ob u w, piece_sub_alloc U oa ob hc (by simp [piece, hgb])⟩
    · rw [Eij_comm, ← U.cover w u] at hgE
      rcases Finset.mem_union.1 hgE with hga | hgb
      · exact ⟨oa w u, piece_sub_alloc U oa ob hc (by simp [piece, hga])⟩
      · exact ⟨ob w u, piece_sub_alloc U oa ob hc (by simp [piece, hgb])⟩

end

end EFXMultigraph.EASP
namespace EFXMultigraph.EASP

open EFXMultigraph EFXMultigraph.EAH

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

section pieces
variable {p t : Fin n} (oa ob : Fin n → Fin n → Fin n) {u w z : Fin n}

lemma piece_a (h1 : oa u w = z) (h2 : ob u w ≠ z) : piece U.a U.b oa ob u w z = U.a u w := by
  simp [piece, h1, h2]

lemma piece_b (h1 : oa u w ≠ z) (h2 : ob u w = z) : piece U.a U.b oa ob u w z = U.b u w := by
  simp [piece, h1, h2]

lemma piece_0 (h1 : oa u w ≠ z) (h2 : ob u w ≠ z) : piece U.a U.b oa ob u w z = ∅ := by
  simp [piece, h1, h2]

/-- Every class of a two-owner orientation allocation is worth at most `a_{i,q}` to `i`. -/
lemma inter_le_a (hpt : p ≠ t) (hd : ∀ u w, canon p t u w → oa u w ≠ ob u w) (i q z : Fin n) :
    I.v i (oAlloc U.a U.b p t oa ob z ∩ I.graph.Eij i q) ≤ I.v i (U.a i q) := by
  have key : ∀ u w, canon p t u w →
      piece U.a U.b oa ob u w z = U.a u w ∨ piece U.a U.b oa ob u w z = U.b u w ∨
        piece U.a U.b oa ob u w z = ∅ := by
    intro u w hc
    by_cases h1 : oa u w = z
    · exact Or.inl (piece_a U oa ob h1 (fun h2 => hd u w hc (h1.trans h2.symm)))
    by_cases h2 : ob u w = z
    · exact Or.inr (Or.inl (piece_b U oa ob h1 h2))
    · exact Or.inr (Or.inr (piece_0 U oa ob h1 h2))
  rw [inter_E U oa ob hpt]
  split_ifs with h1 h2
  · rcases key i q h1 with e | e | e <;> rw [e]
    · exact U.a_ge_b i q
    · exact v_mono I i (Finset.empty_subset _)
  · rcases key q i h2 with e | e | e <;> rw [e]
    · exact (le_a_ij U i q).1
    · exact (le_a_ij U i q).2.1
    · exact v_mono I i (Finset.empty_subset _)
  · exact v_mono I i (Finset.empty_subset _)

end pieces

lemma noSE_of_le {Y : Alloc n m} {i j : Fin n} (h : I.v i (Y j) ≤ I.v i (Y i)) :
    ¬ StronglyEnvies I.v Y i j := by
  rintro ⟨g, -, hlt⟩
  exact absurd (lt_of_lt_of_le hlt (v_mono I i (Finset.erase_subset g _))) (not_lt.2 h)

lemma noSE_of_disj {Y : Alloc n m} {i j : Fin n} (hd : Disjoint (Y j) (I.graph.E i)) :
    ¬ StronglyEnvies I.v Y i j := by
  apply noSE_of_le
  rw [v_inter_E I i (Y j), Finset.disjoint_iff_inter_eq_empty.1 hd]
  exact v_mono I i (Finset.empty_subset _)

lemma disj_E_of_sub {S : Finset (Fin m)} {i u w : Fin n} (hS : S ⊆ I.graph.Eij u w) (hiu : i ≠ u)
    (hiw : i ≠ w) : Disjoint S (I.graph.E i) :=
  ((E_disj_Eij I.graph hiu hiw).mono_right hS).symm

/-- Value is determined by the classes at `i` that are allowed to be non-empty. -/
lemma v_le_classes {S : Finset (Fin m)} (i : Fin n) (Q : Finset (Fin n))
    (h : ∀ q, q ∉ Q → S ∩ I.graph.Eij i q = ∅) :
    I.v i S ≤ I.v i (Q.biUnion fun q => S ∩ I.graph.Eij i q) := by
  rw [v_inter_E I i S]
  apply v_mono I i
  intro g hg
  rw [Finset.mem_inter] at hg
  have hgE := hg.2
  rw [E_eq_biUnion, Finset.mem_biUnion] at hgE
  obtain ⟨q, -, hq⟩ := hgE
  rw [Finset.mem_biUnion]
  by_cases hqQ : q ∈ Q
  · exact ⟨q, hqQ, Finset.mem_inter.2 ⟨hg.1, hq⟩⟩
  · have := h q hqQ
    have : g ∈ S ∩ I.graph.Eij i q := Finset.mem_inter.2 ⟨hg.1, hq⟩
    rw [h q hqQ] at this; simp at this

section Xfacts
variable {X : Alloc n m} {p : Fin n} (hH : IsSimpleHeightOne U X)
  (hsp : ∀ x, x ≠ p → Resents U X p x)
include hH hsp

lemma Xq {x : Fin n} (hx : x ≠ p) : X x = U.a x p := hH.2.1.2.2.2 p x (hsp x hx)

lemma nores {x : Fin n} (hx : x ≠ p) (y : Fin n) : I.v x (U.a x y) ≤ I.v x (X x) := by
  by_cases hyx : y = x
  · subst hyx
    have : U.a y y = ∅ := Finset.subset_empty.1 (by rw [← Eij_self I.graph y]; exact a_sub U y y)
    rw [this]; exact v_mono I y (Finset.empty_subset _)
  · by_contra hc
    exact hH.2.2 p x y (hsp x hx) ⟨Ne.symm hyx, lt_of_not_ge hc⟩

lemma Aset_a {x y : Fin n} (hx : x ≠ p) (hy : y ≠ p) (hxy : y ≠ x) :
    Aset U X x ∩ I.graph.Eij x y = U.a x y := by
  apply Aset_inter_empty U hxy
  · rw [Xq U hH hsp hx]
    exact Finset.disjoint_iff_inter_eq_empty.1
      ((Eij_disj I.graph x (fun h => hy h.symm)).mono_left (a_sub U x p))
  · rw [Xq U hH hsp hy, Eij_comm]
    exact Finset.disjoint_iff_inter_eq_empty.1
      ((Eij_disj I.graph y (fun h => hx h.symm)).mono_left (a_sub U y p))

lemma a_sub_Aset {x y : Fin n} (hx : x ≠ p) (hy : y ≠ p) (hxy : y ≠ x) :
    U.a x y ⊆ Aset U X x := by
  rw [← Aset_a U hH hsp hx hy hxy]; exact Finset.inter_subset_left

lemma bAP {y : Fin n} (hy : y ≠ p) : U.b y p ⊆ Aset U X p ∪ X p := by
  have hne := resent_nonempty hH.2.1 (hsp y hy)
  have hXy := Xq U hH hsp hy
  by_cases hXp : X p ∩ I.graph.Eij p y = ∅
  · have hyE : (X y ∩ I.graph.Eij p y).Nonempty := by
      rw [hXy, Finset.inter_eq_left.2 (by rw [Eij_comm]; exact a_sub U y p)]; exact hne
    have := Aset_inter_nonempty U hy hXp hyE
    rw [hXy, Eij_comm, E_sdiff_a] at this
    rw [← this]; exact Finset.inter_subset_left.trans Finset.subset_union_left
  · rcases (hH.2.1.2.1 p).1 y hy with h | h | h <;> dsimp only [Holds] at h
    · exfalso
      have : I.v p (U.a p y) ≤ I.v p (X p) := by
        rw [← h]; exact v_mono I p Finset.inter_subset_left
      exact absurd (hsp y hy).2 (not_lt.2 this)
    · rw [← h]; exact Finset.inter_subset_left.trans Finset.subset_union_right
    · exact absurd h hXp

lemma notB (hB : ¬ CondB U X) {y : Fin n} (hy : y ≠ p) :
    I.v p (Aset U X p ∪ X p) < I.v p (U.a p y) := by
  by_contra h; exact hB ⟨y, p, hsp y hy, not_lt.1 h⟩

end Xfacts

end EFXMultigraph.EASP
namespace EFXMultigraph.EASP

open EFXMultigraph EFXMultigraph.EAH

variable {n m : ℕ}

/-- Owners in Case 1 of Lemma E.4: `a_{u,w}` goes to `u`. -/
def oa1 : Fin n → Fin n → Fin n := fun u _ => u
/-- Owners in Case 1 of Lemma E.4: `b_{u,w}` goes to `w`, except `b_{x,p}` which goes to `t`. -/
def ob1 (p t : Fin n) : Fin n → Fin n → Fin n := fun _ w => if w = p then t else w

/-- The Case 1 allocation of Lemma E.4 (`t = q_k`). -/
noncomputable def Y1 (a b : Fin n → Fin n → Finset (Fin m)) (p t : Fin n) : Alloc n m :=
  oAlloc a b p t oa1 (ob1 p t)

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma sub_of_inter {S T : Finset (Fin m)} {i q : Fin n} (h : S ∩ I.graph.Eij i q = T) : T ⊆ S := by
  rw [← h]; exact Finset.inter_subset_left

section case1
variable {p t : Fin n} (hpt : p ≠ t)
include hpt

lemma hd1 : ∀ u w, canon p t u w → oa1 u w ≠ ob1 p t u w := by
  intro u w hc
  simp only [oa1, ob1]
  split_ifs with h
  · rw [h] at hc
    rcases hc with ⟨_, h2⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h2, _⟩
    · exact absurd h2 hpt
    · exact h2
    · exact absurd rfl h2
    · exact absurd rfl h2
  · exact canon_ne hpt hc

lemma Y1_zero {i q z : Fin n} (h1 : z ≠ i) (h2 : z ≠ q) (h3 : z = t → i ≠ p ∧ q ≠ p) :
    Y1 U.a U.b p t z ∩ I.graph.Eij i q = ∅ := by
  unfold Y1
  rw [inter_E U _ _ hpt]
  split_ifs with c1 c2
  · apply piece_0 <;> simp only [oa1, ob1]
    · exact Ne.symm h1
    · split_ifs with e
      · intro e'; exact (h3 e'.symm).2 e
      · exact Ne.symm h2
  · apply piece_0 <;> simp only [oa1, ob1]
    · exact Ne.symm h2
    · split_ifs with e
      · intro e'; exact (h3 e'.symm).1 e
      · exact Ne.symm h1
  · rfl

lemma c_pt : canon p t p t := Or.inl ⟨rfl, rfl⟩
lemma c_xp {x : Fin n} (hxp : x ≠ p) (hxt : x ≠ t) : canon p t x p := Or.inr (Or.inl ⟨hxp, hxt, rfl⟩)
lemma c_tx {x : Fin n} (hxp : x ≠ p) (hxt : x ≠ t) : canon p t t x :=
  Or.inr (Or.inr (Or.inl ⟨rfl, hxp, hxt⟩))

lemma Y1_pt_p : Y1 U.a U.b p t p ∩ I.graph.Eij p t = U.a p t := by
  unfold Y1; rw [inter_canon U _ _ hpt (c_pt hpt)]
  apply piece_a <;> simp [oa1, ob1, Ne.symm hpt]
lemma Y1_pt_t : Y1 U.a U.b p t t ∩ I.graph.Eij p t = U.b p t := by
  unfold Y1; rw [inter_canon U _ _ hpt (c_pt hpt)]
  apply piece_b <;> simp [oa1, ob1, hpt, Ne.symm hpt]
lemma Y1_xp_x {x : Fin n} (hxp : x ≠ p) (hxt : x ≠ t) :
    Y1 U.a U.b p t x ∩ I.graph.Eij x p = U.a x p := by
  unfold Y1; rw [inter_canon U _ _ hpt (c_xp hpt hxp hxt)]
  apply piece_a <;> simp [oa1, ob1, Ne.symm hxt]
lemma Y1_xp_t {x : Fin n} (hxp : x ≠ p) (hxt : x ≠ t) :
    Y1 U.a U.b p t t ∩ I.graph.Eij x p = U.b x p := by
  unfold Y1; rw [inter_canon U _ _ hpt (c_xp hpt hxp hxt)]
  apply piece_b <;> simp [oa1, ob1, hxt]
lemma Y1_tx_t {x : Fin n} (hxp : x ≠ p) (hxt : x ≠ t) :
    Y1 U.a U.b p t t ∩ I.graph.Eij t x = U.a t x := by
  unfold Y1; rw [inter_canon U _ _ hpt (c_tx hpt hxp hxt)]
  apply piece_a <;> simp [oa1, ob1, hxp, hxt]
lemma Y1_tx_x {x : Fin n} (hxp : x ≠ p) (hxt : x ≠ t) :
    Y1 U.a U.b p t x ∩ I.graph.Eij t x = U.b t x := by
  unfold Y1; rw [inter_canon U _ _ hpt (c_tx hpt hxp hxt)]
  apply piece_b <;> simp [oa1, ob1, hxp, Ne.symm hxt]

lemma Y1_p_sub : Y1 U.a U.b p t p ⊆ U.a p t := by
  intro g hg
  unfold Y1 at hg
  obtain ⟨u, w, hc, hgp⟩ := (mem_oAlloc U _ _).1 hg
  have hw : u = p → w = t := by
    intro hu; rw [hu] at hc
    rcases hc with ⟨_, h2⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩
    · exact h2
    · exact absurd rfl h2
    · exact absurd h2 hpt
    · exact absurd rfl h2
  unfold piece at hgp
  rw [Finset.mem_union] at hgp
  rcases hgp with h | h
  · obtain ⟨e, h⟩ := mem_ite_empty h
    have e' : u = p := e
    rw [e', hw e'] at h; exact h
  · exfalso
    obtain ⟨e, -⟩ := mem_ite_empty h
    have e' : (if w = p then t else w) = p := e
    split_ifs at e' with e''
    · exact hpt e'.symm
    · exact e'' e'

end case1

section case1EFX
variable {X : Alloc n m} {p t s : Fin n} (hI : I.Cancelable) (hH : IsSimpleHeightOne U X)
  (hsp : ∀ x, x ≠ p → Resents U X p x) (hB : ¬ CondB U X) (hpt : p ≠ t)
  (htmax : ∀ x, I.v p (U.a p x) ≤ I.v p (U.a p t)) (hsp' : s ≠ p)
  (hE1 : ∀ x, x ≠ p → x ≠ s → I.v x (U.b p x ∪ Aset U X x) ≤ I.v x (U.a x p))
  (hC1 : I.v s (U.b s p ∪ U.a t s) ≤ I.v s (U.a s p ∪ U.b t s))
include hI hH hsp hB hpt htmax hsp' hE1 hC1

theorem case1_efx : IsEFX I.v (Y1 U.a U.b p t) := by
  have htp : t ≠ p := Ne.symm hpt
  intro i j hij
  by_cases hjp : j = p
  · subst hjp
    by_cases hit : i = t
    · -- t does not strongly envy p: feasibility of (a_{p,t}, b_{p,t}) for t
      subst hit
      rintro ⟨g, hg, hlt⟩
      have hga : g ∈ U.a j i := Y1_p_sub U hpt hg
      have h1 : I.v i ((Y1 U.a U.b j i j).erase g) ≤ I.v i ((U.a j i).erase g) :=
        v_mono I i (Finset.erase_subset_erase g (Y1_p_sub U hpt))
      have h2 : I.v i ((U.a j i).erase g) ≤ I.v i (U.b j i) := by
        by_contra hc; exact (U.feasible j i).2 ⟨g, hga, lt_of_not_ge hc⟩
      have h3 : I.v i (U.b j i) ≤ I.v i (Y1 U.a U.b j i i) :=
        v_mono I i (sub_of_inter (Y1_pt_t U hpt))
      linarith
    · exact noSE_of_disj ((disj_E_of_sub ((Y1_p_sub U hpt).trans (a_sub U j t)) hij hit))
  by_cases hjt : j = t
  · subst hjt
    by_cases hip : i = p
    · -- p does not envy t (not main case B)
      subst hip
      apply noSE_of_le
      have hc : I.v i (Y1 U.a U.b i j j) ≤ I.v i (Aset U X i ∪ X i) := by
        apply comp_le I hI i
        intro q
        by_cases hqi : q = i
        · rw [hqi, Eij_self, Finset.inter_empty]; exact v_mono I i (Finset.empty_subset _)
        by_cases hqj : q = j
        · rw [hqj, Y1_pt_t U hpt]
          refine le_trans (b_le_ji U i j).2 (v_mono I i (Finset.subset_inter (bAP U hH hsp hjp)
            (by rw [Eij_comm]; exact b_sub U j i)))
        · rw [Eij_comm, Y1_xp_t U hpt hqi hqj]
          exact v_mono I i (Finset.subset_inter (bAP U hH hsp hqi) (b_sub U q i))
      have := notB U hH hsp hB hjp
      have h3 : I.v i (U.a i j) ≤ I.v i (Y1 U.a U.b i j i) :=
        v_mono I i (sub_of_inter (Y1_pt_p U hpt))
      linarith
    · -- an agent x ∉ {p, t} does not envy t
      apply noSE_of_le
      have hcl := v_le_classes (I := I) (S := Y1 U.a U.b p j j) i {p, j} (fun q hq => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        exact Y1_zero U hpt (Ne.symm hij) (Ne.symm hq.2) (fun _ => ⟨hip, hq.1⟩))
      rw [Finset.biUnion_insert, Finset.singleton_biUnion, Y1_xp_t U hpt hip hij,
        Eij_comm, Y1_tx_t U hpt hip hij] at hcl
      refine le_trans hcl ?_
      by_cases his : i = s
      · subst his
        refine le_trans hC1 (v_mono I i (Finset.union_subset (sub_of_inter (Y1_xp_x U hpt hip hij))
          (sub_of_inter (Y1_tx_x U hpt hip hij))))
      · have h1 : I.v i (U.b i p ∪ U.a j i) ≤ I.v i (U.b p i ∪ U.a i j) := by
          apply obs21 (hI i) (b_le_ji U i p).2 (le_a_ij U i j).1
          apply Finset.disjoint_of_subset_left (Finset.union_subset (b_sub U i p)
            (by rw [Eij_comm]; exact b_sub U p i))
          apply Finset.disjoint_of_subset_right (Finset.union_subset
            (by rw [Eij_comm]; exact a_sub U j i) (a_sub U i j))
          exact Eij_disj I.graph i hpt
        have h2 : I.v i (U.b p i ∪ U.a i j) ≤ I.v i (U.b p i ∪ Aset U X i) :=
          v_mono I i (Finset.union_subset_union (subset_refl _)
            (a_sub_Aset U hH hsp hip hjp (Ne.symm hij)))
        have h3 := hE1 i hip his
        have h4 : I.v i (U.a i p) ≤ I.v i (Y1 U.a U.b p j i) :=
          v_mono I i (sub_of_inter (Y1_xp_x U hpt hip hij))
        linarith
  -- j is an agent x ∉ {p, t}
  apply noSE_of_le
  have hcl := v_le_classes (I := I) (S := Y1 U.a U.b p t j) i {j} (fun q hq => by
    simp only [Finset.mem_singleton] at hq
    exact Y1_zero U hpt (Ne.symm hij) (Ne.symm hq) (fun e => absurd e hjt))
  rw [Finset.singleton_biUnion] at hcl
  refine le_trans hcl ?_
  by_cases hip : i = p
  · subst hip
    rw [Eij_comm, Y1_xp_x U hpt hjp hjt]
    have h1 := (le_a_ij U i j).1
    have h2 := htmax j
    have h3 : I.v i (U.a i t) ≤ I.v i (Y1 U.a U.b i t i) := v_mono I i (sub_of_inter (Y1_pt_p U hpt))
    linarith
  by_cases hit : i = t
  · subst hit
    rw [Y1_tx_x U hpt hjp hjt]
    have h1 := U.a_ge_b i j
    have h3 : I.v i (U.a i j) ≤ I.v i (Y1 U.a U.b p i i) :=
      v_mono I i (sub_of_inter (Y1_tx_t U hpt hjp hjt))
    linarith
  · have h1 := inter_le_a U oa1 (ob1 p t) hpt (hd1 hpt) i j j
    have h2 := nores U hH hsp hip j
    rw [Xq U hH hsp hip] at h2
    have h3 : I.v i (U.a i p) ≤ I.v i (Y1 U.a U.b p t i) :=
      v_mono I i (sub_of_inter (Y1_xp_x U hpt hip hit))
    unfold Y1 at h3 ⊢
    linarith

end case1EFX

end EFXMultigraph.EASP
namespace EFXMultigraph.EASP

open EFXMultigraph EFXMultigraph.EAH

variable {n m : ℕ}

/-- Owners in Case 2 of Lemma E.4 (`s = q_1`): `a_{p,s} → p`, `a_{x,p} → x`, `a_{s,x} → s`, and
`a_{y,x} → p` for other pairs. -/
def oa2 (p s : Fin n) : Fin n → Fin n → Fin n := fun u w => if u = p ∨ u = s ∨ w = p then u else p
/-- Owners in Case 2 of Lemma E.4: `b_{p,s} → s`, `b_{x,p} → p`, `b_{s,x} → p`, and
`b_{y,x} → s` for other pairs. -/
def ob2 (p s : Fin n) : Fin n → Fin n → Fin n := fun u w =>
  if u = p then s else if w = p then p else if u = s then p else s

/-- The Case 2 allocation of Lemma E.4. -/
noncomputable def Y2 (a b : Fin n → Fin n → Finset (Fin m)) (p s : Fin n) : Alloc n m :=
  oAlloc a b p s (oa2 p s) (ob2 p s)

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma oAlloc_zero {p t : Fin n} (oa ob : Fin n → Fin n → Fin n) (hpt : p ≠ t) {i q z : Fin n}
    (h1 : canon p t i q → oa i q ≠ z ∧ ob i q ≠ z) (h2 : canon p t q i → oa q i ≠ z ∧ ob q i ≠ z) :
    oAlloc U.a U.b p t oa ob z ∩ I.graph.Eij i q = ∅ := by
  rw [inter_E U oa ob hpt]
  split_ifs with c1 c2
  · exact piece_0 U oa ob (h1 c1).1 (h1 c1).2
  · exact piece_0 U oa ob (h2 c2).1 (h2 c2).2
  · rfl

section case2
variable {p s : Fin n} (hps : p ≠ s)
include hps

lemma hd2 : ∀ u w, canon p s u w → oa2 p s u w ≠ ob2 p s u w := by
  intro u w hc
  rcases hc with ⟨rfl, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨h1, h2, h3, h4, -⟩
  · simp [oa2, ob2, hps]
  · simp [oa2, ob2, h1]
  · simp [oa2, ob2, h1, Ne.symm hps]
  · simp [oa2, ob2, h1, h2, h3, hps]

lemma Y2_ps_p : Y2 U.a U.b p s p ∩ I.graph.Eij p s = U.a p s := by
  unfold Y2; rw [inter_canon U _ _ hps (c_pt hps)]
  apply piece_a <;> simp [oa2, ob2, hps, Ne.symm hps]
lemma Y2_ps_s : Y2 U.a U.b p s s ∩ I.graph.Eij p s = U.b p s := by
  unfold Y2; rw [inter_canon U _ _ hps (c_pt hps)]
  apply piece_b <;> simp [oa2, ob2, hps, Ne.symm hps]
lemma Y2_xp_x {x : Fin n} (hxp : x ≠ p) (hxs : x ≠ s) :
    Y2 U.a U.b p s x ∩ I.graph.Eij x p = U.a x p := by
  unfold Y2; rw [inter_canon U _ _ hps (c_xp hps hxp hxs)]
  apply piece_a <;> simp [oa2, ob2, hps, Ne.symm hps, hxp, Ne.symm hxp, hxs, Ne.symm hxs]
lemma Y2_xp_p {x : Fin n} (hxp : x ≠ p) (hxs : x ≠ s) :
    Y2 U.a U.b p s p ∩ I.graph.Eij x p = U.b x p := by
  unfold Y2; rw [inter_canon U _ _ hps (c_xp hps hxp hxs)]
  apply piece_b <;> simp [oa2, ob2, hps, Ne.symm hps, hxp, Ne.symm hxp, hxs, Ne.symm hxs]
lemma Y2_sx_s {x : Fin n} (hxp : x ≠ p) (hxs : x ≠ s) :
    Y2 U.a U.b p s s ∩ I.graph.Eij s x = U.a s x := by
  unfold Y2; rw [inter_canon U _ _ hps (c_tx hps hxp hxs)]
  apply piece_a <;> simp [oa2, ob2, hps, Ne.symm hps, hxp, Ne.symm hxp, hxs, Ne.symm hxs]
lemma Y2_sx_p {x : Fin n} (hxp : x ≠ p) (hxs : x ≠ s) :
    Y2 U.a U.b p s p ∩ I.graph.Eij s x = U.b s x := by
  unfold Y2; rw [inter_canon U _ _ hps (c_tx hps hxp hxs)]
  apply piece_b <;> simp [oa2, ob2, hps, Ne.symm hps, hxp, Ne.symm hxp, hxs, Ne.symm hxs]

lemma Y2_x_sub {x : Fin n} (hxp : x ≠ p) (hxs : x ≠ s) : Y2 U.a U.b p s x ⊆ U.a x p := by
  intro g hg
  unfold Y2 at hg
  obtain ⟨u, w, hc, hgp⟩ := (mem_oAlloc U _ _).1 hg
  unfold piece at hgp
  rw [Finset.mem_union] at hgp
  rcases hgp with h | h
  · obtain ⟨e, hm⟩ := mem_ite_empty h
    have e' : (if u = p ∨ u = s ∨ w = p then u else p) = x := e
    split_ifs at e' with hc'
    · have hw : w = p := by
        rcases hc' with h1 | h1 | h1
        · exact absurd (e' ▸ h1) hxp
        · exact absurd (e' ▸ h1) hxs
        · exact h1
      rw [hw, e'] at hm; exact hm
    · exact absurd e'.symm hxp
  · exfalso
    obtain ⟨e, -⟩ := mem_ite_empty h
    have e' : (if u = p then s else if w = p then p else if u = s then p else s) = x := e
    split_ifs at e' <;> first | exact hxs e'.symm | exact hxp e'.symm

end case2

section case2EFX
variable {X : Alloc n m} {p s t : Fin n} (hI : I.Cancelable) (hH : IsSimpleHeightOne U X)
  (hsp : ∀ x, x ≠ p → Resents U X p x) (hps : p ≠ s) (hst : s ≠ t) (htp : t ≠ p)
  (hE1 : ∀ x, x ≠ p → x ≠ s → I.v x (U.b p x ∪ Aset U X x) ≤ I.v x (U.a x p))
  (hnC1 : I.v s (U.a s p ∪ U.b t s) < I.v s (U.b s p ∪ U.a t s))
include hI hH hsp hps hst htp hE1 hnC1

theorem case2_efx : IsEFX I.v (Y2 U.a U.b p s) := by
  have hsp' : s ≠ p := Ne.symm hps
  intro i j hij
  by_cases hjp : j = p
  · subst hjp
    by_cases his : i = s
    · -- s does not envy p
      subst his
      apply noSE_of_le
      set R := Y2 U.a U.b j i i \ (I.graph.Eij i j ∪ I.graph.Eij i t) with hR
      have h1 : I.v i (Y2 U.a U.b j i j) ≤ I.v i ((U.a i j ∪ U.b t i) ∪ R) := by
        apply comp_le I hI i
        intro q
        by_cases hqi : q = i
        · rw [hqi, Eij_self, Finset.inter_empty]; exact v_mono I i (Finset.empty_subset _)
        by_cases hqj : q = j
        · rw [hqj, Eij_comm, Y2_ps_p U hps]
          refine le_trans (le_a_ij U i j).1 (v_mono I i (Finset.subset_inter ?_
            (by rw [Eij_comm]; exact a_sub U i j)))
          intro g hg; simp [hg]
        by_cases hqt : q = t
        · rw [hqt, Y2_sx_p U hps htp (Ne.symm hst)]
          refine le_trans (b_le_ji U i t).2 (v_mono I i (Finset.subset_inter ?_ ?_))
          · intro g hg; simp [hg]
          · rw [Eij_comm]; exact b_sub U t i
        · rw [Y2_sx_p U hps hqj hqi]
          refine le_trans (U.a_ge_b i q) (v_mono I i (Finset.subset_inter ?_ (a_sub U i q)))
          intro g hg
          have hgY : g ∈ Y2 U.a U.b j i i := sub_of_inter (Y2_sx_s U hps hqj hqi) hg
          have hgE := a_sub U i q hg
          have hn : g ∉ I.graph.Eij i j ∪ I.graph.Eij i t := by
            rw [Finset.mem_union, not_or]
            exact ⟨fun h => Finset.disjoint_left.1 (Eij_disj I.graph i hqj) hgE h,
              fun h => Finset.disjoint_left.1 (Eij_disj I.graph i hqt) hgE h⟩
          simp [hR, hgY, hn]
      have hsub : (U.a i j ∪ U.b t i) ∪ (U.b j i ∪ U.a i t) ⊆
          I.graph.Eij i j ∪ I.graph.Eij i t := by
        apply Finset.union_subset <;> apply Finset.union_subset
        · exact (a_sub U i j).trans Finset.subset_union_left
        · exact (by rw [Eij_comm]; exact b_sub U t i : U.b t i ⊆ I.graph.Eij i t).trans
            Finset.subset_union_right
        · exact (by rw [Eij_comm]; exact b_sub U j i : U.b j i ⊆ I.graph.Eij i j).trans
            Finset.subset_union_left
        · exact (a_sub U i t).trans Finset.subset_union_right
      have hRd : Disjoint R ((U.a i j ∪ U.b t i) ∪ (U.b j i ∪ U.a i t)) := by
        apply Finset.disjoint_of_subset_right hsub
        rw [hR]; exact Finset.sdiff_disjoint
      have hle : I.v i (U.a i j ∪ U.b t i) ≤ I.v i (U.b j i ∪ U.a i t) := by
        have h2 : I.v i (U.b i j ∪ U.a t i) ≤ I.v i (U.b j i ∪ U.a i t) := by
          apply obs21 (hI i) (b_le_ji U i j).2 (le_a_ij U i t).1
          apply Finset.disjoint_of_subset_left (Finset.union_subset (b_sub U i j)
            (by rw [Eij_comm]; exact b_sub U j i))
          apply Finset.disjoint_of_subset_right (Finset.union_subset
            (by rw [Eij_comm]; exact a_sub U t i) (a_sub U i t))
          exact Eij_disj I.graph i (Ne.symm htp)
        linarith
      have h2 := cancel_union (hI i) R hRd hle
      have h3 : (U.b j i ∪ U.a i t) ∪ R ⊆ Y2 U.a U.b j i i := by
        apply Finset.union_subset (Finset.union_subset (sub_of_inter (Y2_ps_s U hps))
          (sub_of_inter (Y2_sx_s U hps htp (Ne.symm hst)))) Finset.sdiff_subset
      linarith [v_mono I i h3]
    · -- an agent x ∉ {p, s} does not envy p
      apply noSE_of_le
      have h1 : I.v i (Y2 U.a U.b j s j) ≤ I.v i (U.b j i ∪ Aset U X i) := by
        apply comp_le I hI i
        intro q
        by_cases hqi : q = i
        · rw [hqi, Eij_self, Finset.inter_empty]; exact v_mono I i (Finset.empty_subset _)
        by_cases hqj : q = j
        · rw [hqj, Y2_xp_p U hps hij his]
          refine le_trans (b_le_ji U i j).2 (v_mono I i (Finset.subset_inter ?_ ?_))
          · intro g hg; simp [hg]
          · rw [Eij_comm]; exact b_sub U j i
        · refine le_trans (inter_le_a U _ _ hps (hd2 hps) i q j) ?_
          rw [← Aset_a U hH hsp hij hqj hqi]
          exact v_mono I i (Finset.inter_subset_inter_right Finset.subset_union_right)
      have h2 := hE1 i hij his
      have h3 : I.v i (U.a i j) ≤ I.v i (Y2 U.a U.b j s i) :=
        v_mono I i (sub_of_inter (Y2_xp_x U hps hij his))
      linarith
  by_cases hjs : j = s
  · subst hjs
    by_cases hip : i = p
    · subst hip
      apply noSE_of_le
      have hcl := v_le_classes (I := I) (S := Y2 U.a U.b i j j) i {j} (fun q hq => by
        simp only [Finset.mem_singleton] at hq
        apply oAlloc_zero U _ _ hps
        · intro hc; exfalso
          rcases hc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hq h
          · exact h rfl
          · exact hps h
          · exact h rfl
        · intro hc
          have hqi : q ≠ i := by
            intro e; rw [e] at hc; exact canon_ne hps hc rfl
          simp [oa2, ob2, hqi, hq, hps, Ne.symm hps])
      rw [Finset.singleton_biUnion, Y2_ps_s U hps] at hcl
      have h3 : I.v i (U.a i j) ≤ I.v i (Y2 U.a U.b i j i) :=
        v_mono I i (sub_of_inter (Y2_ps_p U hps))
      linarith [U.a_ge_b i j]
    · -- x does not envy s
      apply noSE_of_le
      have h1 : I.v i (Y2 U.a U.b p j j) ≤ I.v i (Aset U X i) := by
        apply comp_le I hI i
        intro q
        by_cases hqi : q = i
        · rw [hqi, Eij_self, Finset.inter_empty]; exact v_mono I i (Finset.empty_subset _)
        by_cases hqp : q = p
        · rw [hqp]
          unfold Y2
          rw [inter_canon U _ _ hps (c_xp hps hip hij), piece_0]
          · exact v_mono I i (Finset.empty_subset _)
          · simp [oa2, hip, hij, Ne.symm hij]
          · simp [ob2, hip, hps]
        · refine le_trans (inter_le_a U _ _ hps (hd2 hps) i q j) ?_
          rw [← Aset_a U hH hsp hip hqp hqi]
      have h2 := hE1 i hip hij
      have h0 : I.v i (Aset U X i) ≤ I.v i (U.b p i ∪ Aset U X i) :=
        v_mono I i Finset.subset_union_right
      have h3 : I.v i (U.a i p) ≤ I.v i (Y2 U.a U.b p j i) :=
        v_mono I i (sub_of_inter (Y2_xp_x U hps hip hij))
      linarith
  -- j is an agent x ∉ {p, s}: only `a_{x,p}`
  have hjsub := (Y2_x_sub U hps hjp hjs).trans (a_sub U j p)
  by_cases hip : i = p
  · subst hip
    rintro ⟨g, hg, hlt⟩
    have hga : g ∈ U.a j i := Y2_x_sub U hps hjp hjs hg
    have h1 : I.v i ((Y2 U.a U.b i s j).erase g) ≤ I.v i ((U.a j i).erase g) :=
      v_mono I i (Finset.erase_subset_erase g (Y2_x_sub U hps hjp hjs))
    have h2 : I.v i ((U.a j i).erase g) ≤ I.v i (U.b j i) := by
      by_contra hc; exact (U.feasible j i).2 ⟨g, hga, lt_of_not_ge hc⟩
    have h3 : I.v i (U.b j i) ≤ I.v i (Y2 U.a U.b i s i) :=
      v_mono I i (sub_of_inter (Y2_xp_p U hps hjp hjs))
    linarith
  · exact noSE_of_disj (disj_E_of_sub hjsub hij hip)

end case2EFX

end EFXMultigraph.EASP
namespace EFXMultigraph.EASP

open EFXMultigraph EFXMultigraph.EAH

theorem poly_case1 :
    PolyTimeEFXFrom4 fun n m I U X p t _ _ =>
      IsSimpleHeightOne U X ∧ (∀ x, x ≠ p → Resents U X p x) ∧ ¬ CondB U X ∧ p ≠ t ∧
        (∀ x, I.v p (U.a p x) ≤ I.v p (U.a p t)) ∧ ∃ s, s ≠ p ∧
          (∀ x, x ≠ p → x ≠ s → I.v x (U.b p x ∪ Aset U X x) ≤ I.v x (U.a x p)) ∧
          I.v s (U.b s p ∪ U.a t s) ≤ I.v s (U.a s p ∪ U.b t s) := by
  refine ⟨fun n m Γ a b X p t _ _ => OracleProg.ret (Y1 a b p t), 0, ?_⟩
  rintro n m I U X p t - - hI ⟨hH, hsp, hB, hpt, htmax, s, hs, hE1, hC1⟩
  refine ⟨?_, by simp⟩
  simp only [OracleProg.eval_ret]
  exact ⟨isAlloc U _ _ hpt, isComplete U _ _ hpt,
    case1_efx U hI hH hsp hB hpt htmax hs hE1 hC1⟩

theorem poly_case2 :
    PolyTimeEFXFrom4 fun n m I U X p s _ _ =>
      IsSimpleHeightOne U X ∧ (∀ x, x ≠ p → Resents U X p x) ∧ p ≠ s ∧
        (∀ x, x ≠ p → x ≠ s → I.v x (U.b p x ∪ Aset U X x) ≤ I.v x (U.a x p)) ∧
        ∃ t, s ≠ t ∧ t ≠ p ∧ I.v s (U.a s p ∪ U.b t s) < I.v s (U.b s p ∪ U.a t s) := by
  refine ⟨fun n m Γ a b X p s _ _ => OracleProg.ret (Y2 a b p s), 0, ?_⟩
  rintro n m I U X p s - - hI ⟨hH, hsp, hps, hE1, t, hst, htp, hnC1⟩
  refine ⟨?_, by simp⟩
  simp only [OracleProg.eval_ret]
  exact ⟨isAlloc U _ _ hps, isComplete U _ _ hps,
    case2_efx U hI hH hsp hps hst htp hE1 hnC1⟩

end EFXMultigraph.EASP

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsSimpleHeightOne U X ∧ ∃ p : Fin n, ∀ x, x ≠ p → Resents U X p x := by
  refine PolyTimeEFXFrom.mono (caseD_noResent_poly.or (lemma_7_6.or (lemma_E_1.or
    ((PolyTimeEFXFrom4.exists EASP.poly_case1).or (PolyTimeEFXFrom4.exists EASP.poly_case2)))))
    ?_
  rintro n m I U X - ⟨hX, p, hsp⟩
  have honly : ∀ x y, Resents U X x y → x = p := by
    intro x y h
    by_contra hxp
    exact hX.2.2 p x y (hsp x hxp) h
  have hnA : ¬ CondA U X := by
    rintro ⟨i, j, k, l, hnd, hk, hl, -, -⟩
    have e1 := honly k i hk
    have e2 := honly l j hl
    have e := e1.trans e2.symm
    subst e
    simp at hnd
  have hnC : ¬ CondC U X := by
    rintro ⟨i, j, k, l, hnd, hk, hl, -⟩
    have e1 := honly k i hk
    have e2 := honly l j hl
    have e := e1.trans e2.symm
    subst e
    simp at hnd
  have hDc : CondD U X := by
    rintro p1 p2 ⟨y1, h1⟩ ⟨y2, h2⟩
    exact (honly _ _ h1).trans (honly _ _ h2).symm
  by_cases hres : ∃ x y : Fin n, Resents U X x y
  swap
  · left
    exact ⟨⟨hX, hnA, fun ⟨i, j, h, _⟩ => hres ⟨j, i, h⟩, hnC, hDc⟩, fun x y h => hres ⟨x, y, h⟩⟩
  right
  by_cases hBc : CondB U X
  · left; exact ⟨hX, hnA, hBc⟩
  right
  have hD : InMainCaseD U X := ⟨hX, hnA, hBc, hnC, hDc⟩
  obtain ⟨p', d, q, l, r, hs⟩ := caseD_setup_exists I U X hD hres
  have hs' := hs
  obtain ⟨hqi, -, hqp, hrp, hqr, -, hiff, hmono, -⟩ := hs'
  have hpp : p' = p := honly p' (q 0) ((hiff p' (q 0)).2 ⟨rfl, 0, rfl⟩)
  subst hpp
  have hl : l = 0 := by
    by_contra hl0
    obtain ⟨-, i, hi⟩ := (hiff p' (r ⟨0, by omega⟩)).1 (hsp _ (hrp _))
    exact hqr i _ hi.symm
  have hq_of : ∀ x, x ≠ p' → ∃ i, x = q i := fun x hx => ((hiff p' x).1 (hsp x hx)).2
  by_cases hE1 : ∀ i : Fin (d + 1), 1 ≤ i.val →
      I.v (q i) (U.b p' (q i) ∪ Aset U X (q i)) ≤ I.v (q i) (U.a (q i) p')
  swap
  · left; exact ⟨hD, p', d, q, l, r, hs, hE1⟩
  right
  set s := q 0 with hsdef
  set t := q (Fin.last d) with htdef
  have hE1' : ∀ x, x ≠ p' → x ≠ s → I.v x (U.b p' x ∪ Aset U X x) ≤ I.v x (U.a x p') := by
    intro x hx hxs
    obtain ⟨i, rfl⟩ := hq_of x hx
    apply hE1 i
    by_contra h
    have : i = 0 := Fin.ext (by rw [Fin.val_zero]; push_neg at h; omega)
    exact hxs (by rw [this])
  have htmax : ∀ x, I.v p' (U.a p' x) ≤ I.v p' (U.a p' t) := by
    intro x
    by_cases hx : x = p'
    · subst hx
      have : U.a x x = ∅ :=
        Finset.subset_empty.1 (by have hh := EAH.a_sub U x x; rwa [EAH.Eij_self] at hh)
      rw [this]; exact I.mono _ _ _ (Finset.empty_subset _)
    · obtain ⟨i, rfl⟩ := hq_of x hx
      exact hmono (Fin.le_last i)
  by_cases hC1 : I.v s (U.b s p' ∪ U.a t s) ≤ I.v s (U.a s p' ∪ U.b t s)
  · left
    exact ⟨p', t, p', p', hX, hsp, hBc, Ne.symm (hqp _), htmax, s, hqp 0, hE1', hC1⟩
  · right
    have hst : s ≠ t := by
      intro e
      apply hC1
      rw [← e]
      have e1 : U.a s s = ∅ :=
        Finset.subset_empty.1 (by have hh := EAH.a_sub U s s; rwa [EAH.Eij_self] at hh)
      have e2 : U.b s s = ∅ :=
        Finset.subset_empty.1 (by have hh := EAH.b_sub U s s; rwa [EAH.Eij_self] at hh)
      rw [e1, e2, Finset.union_empty, Finset.union_empty]
      exact U.a_ge_b s p'
    exact ⟨p', s, p', p', hX, hsp, Ne.symm (hqp 0), hE1', t, hst, hqp _, lt_of_not_ge hC1⟩
