-- Prove2me | solution 1 for EFXMultigraph.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:17:10.550516+00:00
-- url     : https://prove2.me/submissions/301c3b0a-7354-4c5e-b84e-315b6e76f4fa

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5H

open EFXMultigraph

variable {n m : ℕ}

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

lemma Eij_inter_eq (Γ : Multigraph n m) {i j k l : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij k l) : s(i, j) = s(k, l) := by
  rw [mem_Eij] at h1 h2; rw [← h1, ← h2]

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = Finset.univ.biUnion (Γ.Eij i) := by
  ext g; simp only [mem_E, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_Eij]
  constructor
  · intro h; exact ⟨Sym2.Mem.other h, (Sym2.other_spec h).symm⟩
  · rintro ⟨j, hj⟩; rw [hj]; exact Sym2.mem_mk_left _ _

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

variable (I : MultigraphInstance n m)

lemma v_inter_E (i : Fin n) (S : Finset (Fin m)) : I.v i S = I.v i (S ∩ I.graph.E i) :=
  I.supported i S

lemma v_mono (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T :=
  I.mono i S T h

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

variable {I} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left
lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right
lemma E_sdiff_a (i j : Fin n) : I.graph.Eij i j \ U.a i j = U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_left]; exact (U.disjoint i j).symm.sdiff_eq_left
lemma E_sdiff_b (i j : Fin n) : I.graph.Eij i j \ U.b i j = U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_right]; exact (U.disjoint i j).sdiff_eq_left

lemma le_a_ij (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
      I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, U.a_ge_b i j⟩

lemma b_le_ji (i j : Fin n) :
    I.v i (U.b i j) ≤ I.v i (U.a j i) ∧ I.v i (U.b i j) ≤ I.v i (U.b j i) := by
  have h := (U.balanced i j).2
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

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

end EFXMultigraph.S5H

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L56

open EFXMultigraph EFXMultigraph.S5H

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

section

variable {X : Alloc n m} {i j : Fin n} (hA : U1Applicable U X i j)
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
  rw [upd_j X (hij hA)]
  refine lt_of_lt_of_le hA.2.2.2 ?_
  apply cancel_union (hI j) (Aset U X j)
  · exact (aset_disj hA).mono_right
      (Finset.union_subset (b_sub U j i) (by rw [Eij_comm]; exact b_sub U i j))
  · exact (b_le_ji U j i).2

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

noncomputable def mu (U : UnitBundles I) (X : Alloc n m) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => Resents U X p.1 p.2)).card

lemma mu_lt (hI : I.Cancelable) {X X' : Alloc n m} (h : U1Step U X X') : mu U X' < mu U X := by
  obtain ⟨i, j, hA, rfl⟩ := h
  unfold mu
  apply Finset.card_lt_card
  have hsub : (Finset.univ.filter (fun p : Fin n × Fin n => Resents U (updateU1 U X i j) p.1 p.2))
      ⊆ Finset.univ.filter (fun p : Fin n × Fin n => Resents U X p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact resents_sub hA hI hp
  rw [Finset.ssubset_iff_of_subset hsub]
  refine ⟨(i, j), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hA.2.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact not_res_ij hA

lemma terminates (hI : I.Cancelable) (X : Alloc n m) :
    ∀ f : ℕ → Alloc n m, f 0 = X → ¬ ∀ s, U1Step U (f s) (f (s + 1)) := by
  intro f _ hs
  have key : ∀ s, mu U (f s) + s ≤ mu U (f 0) := by
    intro s
    induction s with
    | zero => simp
    | succ k ih => have := mu_lt hI (hs k); omega
  have := key (mu U (f 0) + 1)
  omega

end EFXMultigraph.S5L56

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L57

open EFXMultigraph EFXMultigraph.S5H

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

def DS2 (U : UnitBundles I) (X X' : Alloc n m) (used : Finset (Fin n × Fin n)) : Prop :=
  IsAllocation X' ∧ IsComplete X' ∧
  (∀ st ∈ used, IsSupportPair U X st.1 st.2) ∧
  (∀ p r, p ≠ r → ¬ IsResented U X p → ¬ IsResented U X r →
    ∃ A B : Finset (Fin m), ((A = U.a p r ∧ B = U.b p r) ∨ (A = U.a r p ∧ B = U.b r p)) ∧
      ((Holds I.graph X' p r A ∧ Holds I.graph X' r p B) ∨
        (Holds I.graph X' p r B ∧ Holds I.graph X' r p A))) ∧
  (∀ st ∈ used,
    Holds I.graph X' st.2 st.1 (I.graph.Eij st.1 st.2 \ X st.1) ∧
    X' st.1 ∩ I.graph.E st.2 = X st.1 ∩ I.graph.E st.2 ∧
    ∀ p, ¬ IsResented U X p → p ≠ st.1 → p ≠ st.2 → (∀ st' ∈ used, p ≠ st'.1) →
      Holds I.graph X' p st.1 (U.a p st.1) ∧ Holds I.graph X' st.1 p (U.b p st.1)) ∧
  (∀ p, ¬ IsResented U X p →
    (∀ q, U.a p q ⊆ X p → U.a p q ⊆ X' p) ∧
    (∀ q, U.b q p ⊆ X p → U.a p q ⊆ X' p ∨ U.b q p ⊆ X' p) ∧
    (∀ q, IsResented U X q →
      (Resents U X p q → Holds I.graph X' p q (U.b q p)) ∧
      (∀ r, Resents U X r q → r ≠ p → Holds I.graph X' p q (U.a p q)))) ∧
  (∀ i j, i ≠ j →
    ∃ A B : Finset (Fin m), ((A = U.a i j ∧ B = U.b i j) ∨ (A = U.a j i ∧ B = U.b j i)) ∧
      ∀ l, X' l ∩ I.graph.Eij i j = ∅ ∨ X' l ∩ I.graph.Eij i j = A ∨
        X' l ∩ I.graph.Eij i j = B) ∧
  (∀ g, g ∉ allocated X → ∀ l, g ∈ X' l → ¬ IsResented U X l) ∧
  (∀ q, IsResented U X q → X' q = X q)

lemma covered {X' : Alloc n m} (hA : IsAllocation X') {i q l : Fin n} (hli : l ≠ i) (hlq : l ≠ q)
    (h : I.graph.Eij i q ⊆ X' i ∪ X' q) : X' l ∩ I.graph.Eij i q = ∅ := by
  ext g
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hgl hgE
  rcases Finset.mem_union.1 (h hgE) with h1 | h1
  · exact Finset.disjoint_left.1 (hA hli) hgl h1
  · exact Finset.disjoint_left.1 (hA hlq) hgl h1

lemma cover_of_holds {X' : Alloc n m} {i q : Fin n} {A B : Finset (Fin m)}
    (hA : Holds I.graph X' i q A) (hB : Holds I.graph X' q i B) (hc : I.graph.Eij i q ⊆ A ∪ B) :
    I.graph.Eij i q ⊆ X' i ∪ X' q := by
  intro g hg
  rcases Finset.mem_union.1 (hc hg) with h | h
  · exact Finset.mem_union_left _ (sub_of_holds hA h)
  · exact Finset.mem_union_right _ (sub_of_holds hB h)

lemma rule1_cover {X' : Alloc n m} {p r : Fin n}
    (h : ∃ A B : Finset (Fin m), ((A = U.a p r ∧ B = U.b p r) ∨ (A = U.a r p ∧ B = U.b r p)) ∧
      ((Holds I.graph X' p r A ∧ Holds I.graph X' r p B) ∨
        (Holds I.graph X' p r B ∧ Holds I.graph X' r p A))) :
    I.graph.Eij p r ⊆ X' p ∪ X' r := by
  obtain ⟨A, B, hAB, hH⟩ := h
  have hc : I.graph.Eij p r ⊆ A ∪ B := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (U.cover p r).ge
    · rw [Eij_comm]; exact (U.cover r p).ge
  rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cover_of_holds h1 h2 hc
  · exact cover_of_holds h1 h2 (by rw [Finset.union_comm]; exact hc)

lemma support_sub {X : Alloc n m} {s t : Fin n} (h : IsSupportPair U X s t) :
    X s ⊆ I.graph.Eij s t := by
  rcases h.2.2.2 with h | h <;> rw [h]
  · exact a_sub U s t
  · rw [Eij_comm]; exact b_sub U t s

lemma part1 (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DS2 U X X' used) (p : Fin n) :
    I.v p (X p) ≤ I.v p (X' p) := by
  obtain ⟨⟨⟨hO, hU, -, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  by_cases hp : IsResented U X p
  · rw [hR5 p hp]
  apply comp_le I hI p
  intro q
  by_cases hqp : q = p
  · rw [hqp, Eij_self]; simp
  rcases (hU p).1 q hqp with h | h | h <;> dsimp only [Holds] at h <;> rw [h]
  · exact v_mono I p (Finset.subset_inter ((hR3 p hp).1 q (by rw [← h]; exact Finset.inter_subset_left)) (a_sub U p q))
  · rcases (hR3 p hp).2.1 q (by rw [← h]; exact Finset.inter_subset_left) with h2 | h2
    · exact le_trans (le_a_ij U p q).2.1 (v_mono I p (Finset.subset_inter h2 (a_sub U p q)))
    · exact v_mono I p (Finset.subset_inter h2 (by rw [Eij_comm]; exact b_sub U q p))
  · exact v_mono I p (Finset.empty_subset _)

lemma part2 (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DS2 U X X' used) (q : Fin n)
    (hq : IsResented U X q) (i : Fin n) (hiq : i ≠ q) : ¬ StronglyEnvies I.v X' i q := by
  have h1 := part1 hI hX hd
  obtain ⟨⟨⟨hO, hU, -, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  obtain ⟨r, hr⟩ := hq
  rintro ⟨g, hg, hlt⟩
  rw [hR5 q ⟨r, hr⟩, hres r q hr] at hg hlt
  by_cases hir : i = r
  · rw [hir] at hlt
    have hf := (U.feasible q r).2
    have : I.v r ((U.a q r).erase g) ≤ I.v r (U.b q r) := by
      by_contra hc; exact hf ⟨g, hg, lt_of_not_ge hc⟩
    linarith [b_le_X hO hU q r, h1 r]
  · have hd0 : Disjoint ((U.a q r).erase g) (I.graph.E i) :=
      (E_disj_Eij I.graph hiq hir).symm.mono_left
        ((Finset.erase_subset g _).trans (a_sub U q r))
    have : I.v i ((U.a q r).erase g) = I.v i ∅ := by
      rw [I.supported, Finset.disjoint_iff_inter_eq_empty.1 hd0]
    have h2 := v_mono I i (Finset.empty_subset (X' i))
    linarith

lemma aset_bound {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DS2 U X X' used) {q j l : Fin n}
    (hjq : j ≠ q) (hq : X q ∩ I.graph.Eij q j = ∅) (hlj : l ≠ j)
    (hqr : ∀ w, ¬ Resents U X q w) :
    I.v q (X' l ∩ I.graph.Eij q j) ≤ I.v q (Aset U X q ∩ I.graph.Eij q j) := by
  obtain ⟨⟨⟨hO, hU, -, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  by_cases hne : (X j ∩ I.graph.Eij q j).Nonempty
  · rw [Aset_inter_nonempty U hjq hq hne]
    rcases (hU j).1 q hjq.symm with h | h | h <;> dsimp only [Holds] at h
    · have hjnr : ¬ IsResented U X j := by
        rintro ⟨w, hw⟩
        obtain ⟨g, hg⟩ := hne
        rw [Finset.mem_inter] at hg
        have hga : g ∈ U.a j w := hres w j hw ▸ hg.1
        by_cases hwq : w = q
        · rw [hwq] at hw; exact hqr j hw
        · exact Finset.disjoint_left.1 (Eij_disj I.graph j hwq) (a_sub U j w hga)
            (by rw [Eij_comm]; exact hg.2)
      have hsub : U.a j q ⊆ X' j :=
        (hR3 j hjnr).1 q (by rw [← h]; exact Finset.inter_subset_left)
      apply v_mono I q
      intro g hg
      rw [Finset.mem_inter] at hg
      rw [Finset.mem_sdiff]
      refine ⟨hg.2, fun hgX => ?_⟩
      have hga : g ∈ U.a j q := by
        rw [← h]; exact Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact hg.2⟩
      exact Finset.disjoint_left.1 (hA' hlj) hg.1 (hsub hga)
    · have e : I.graph.Eij q j \ X j = U.a q j := by
        ext g
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hgE, hgX⟩
          rw [← U.cover q j] at hgE
          rcases Finset.mem_union.1 hgE with hg | hg
          · exact hg
          · exfalso; apply hgX
            have : g ∈ X j ∩ I.graph.Eij j q := by rw [h]; exact hg
            exact (Finset.mem_inter.1 this).1
        · intro ha
          refine ⟨a_sub U q j ha, fun hgX => ?_⟩
          have : g ∈ U.b q j := by
            rw [← h]; exact Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact a_sub U q j ha⟩
          exact Finset.disjoint_left.1 (U.disjoint q j) ha this
      rw [e]; exact rule4_le U hR4 q j l
    · exfalso
      rw [Eij_comm I.graph q j, h] at hne
      simp at hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [Aset_inter_empty U hjq hq hne]; exact rule4_le U hR4 q j l

lemma part3 (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DS2 U X X' used) (p q : Fin n)
    (hpq : Resents U X p q) : ¬ Envies I.v X' q p := by
  have hX0 := hX
  have hd0 := hd
  have hH := hX.1
  obtain ⟨⟨⟨hO, hU, hF, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  have hqres : IsResented U X q := ⟨p, hpq⟩
  have hpnr : ¬ IsResented U X p := resenter_not_resented hH hpq
  unfold Envies
  rw [not_lt, hR5 q hqres]
  refine le_trans ?_ (hDP p q hpq).2
  apply comp_le I hI q
  intro j
  by_cases hjq : j = q
  · rw [hjq, Eij_self]; simp
  by_cases hjp : j = p
  · rw [hjp]
    have h3 := ((hR3 p hpnr).2.2 q hqres).1 hpq
    dsimp only [Holds] at h3
    rw [Eij_comm I.graph q p, h3]
    apply v_mono I q
    exact Finset.subset_inter Finset.subset_union_left (by rw [Eij_comm]; exact b_sub U q p)
  · have hXq : X q ∩ I.graph.Eij q j = ∅ := by
      rw [(hDP p q hpq).1]
      exact Finset.disjoint_iff_inter_eq_empty.1
        ((Eij_disj I.graph q (Ne.symm hjp)).mono_left (a_sub U q p))
    exact le_trans (aset_bound hX0 hd0 hjq hXq (Ne.symm hjp) (fun w => hh p q w hpq))
      (v_mono I q (Finset.inter_subset_inter Finset.subset_union_right (subset_refl _)))

lemma noenvy_s (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DS2 U X X' used) (st : Fin n × Fin n)
    (hst : st ∈ used) (j : Fin n) (hjs : j ≠ st.1) (hjr : ¬ IsResented U X j) :
    I.v st.1 (X' j) ≤ I.v st.1 (X' st.1) := by
  obtain ⟨⟨⟨hO, hU, hF, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  obtain ⟨s, t⟩ := st
  dsimp only at hjs ⊢
  have hsp := hUsed _ hst
  have hXsE : X s ⊆ I.graph.Eij s t := support_sub hsp
  obtain ⟨hst', hsnr, htnr, hXs⟩ := hsp
  obtain ⟨h2a, h2b, h2c⟩ := hR2 _ hst
  dsimp only at h2a h2b h2c
  have hXsub : X s ⊆ X' s := by
    intro g hg
    have : g ∈ X s ∩ I.graph.E t := Finset.mem_inter.2 ⟨hg, Eij_subset_E' I.graph s t (hXsE hg)⟩
    rw [← h2b] at this; exact (Finset.mem_inter.1 this).1
  let R' := Finset.univ.filter (fun q => IsResented U X q ∧ ¬ Resents U X s q)
  let W := R'.biUnion (fun q => U.a s q)
  have key1 : I.v s (X' j) ≤ I.v s (U.a s j ∪ W) := by
    apply comp_le I hI s
    intro q
    by_cases hqj : q = j
    · rw [hqj]
      exact le_trans (rule4_le U hR4 s j j)
        (v_mono I s (Finset.subset_inter Finset.subset_union_left (a_sub U s j)))
    by_cases hqR : q ∈ R'
    · refine le_trans (rule4_le U hR4 s q j) (v_mono I s (Finset.subset_inter ?_ (a_sub U s q)))
      exact (Finset.subset_biUnion_of_mem (fun q => U.a s q) hqR).trans Finset.subset_union_right
    suffices hc : I.graph.Eij s q ⊆ X' s ∪ X' q by
      rw [covered hA' hjs (Ne.symm hqj) hc]; exact v_mono I s (Finset.empty_subset _)
    by_cases hqs : q = s
    · rw [hqs, Eij_self]; exact Finset.empty_subset _
    by_cases hqt : q = t
    · rw [hqt]
      intro g hg
      by_cases hgX : g ∈ X s
      · exact Finset.mem_union_left _ (hXsub hgX)
      · have : g ∈ X' t ∩ I.graph.Eij t s := by
          rw [h2a]; exact Finset.mem_sdiff.2 ⟨hg, hgX⟩
        exact Finset.mem_union_right _ (Finset.mem_inter.1 this).1
    by_cases hqr : IsResented U X q
    · have hsq : Resents U X s q := by
        by_contra hc
        exact hqR (Finset.mem_filter.2 ⟨Finset.mem_univ _, hqr, hc⟩)
      apply cover_of_holds (A := U.b q s) (B := U.a q s)
      · exact ((hR3 s hsnr).2.2 q hqr).1 hsq
      · show X' q ∩ _ = _
        rw [hR5 q hqr, hres s q hsq]; exact Finset.inter_eq_left.2 (a_sub U q s)
      · rw [Finset.union_comm, Eij_comm]; exact (U.cover q s).ge
    · exact rule1_cover (hR1 s q (Ne.symm hqs) hsnr hqr)
  have key2 : I.v s (U.a s j ∪ W) ≤ I.v s (X s ∪ W) := by
    apply cancel_union (hI s) W
    · rw [Finset.disjoint_biUnion_left]
      intro q hq
      obtain ⟨hqr, -⟩ := (Finset.mem_filter.1 hq).2
      have hqj : q ≠ j := fun h => hjr (h ▸ hqr)
      have hqt : q ≠ t := fun h => htnr (h ▸ hqr)
      rw [Finset.disjoint_union_right]
      exact ⟨((Eij_disj I.graph s hqj).mono_left (a_sub U s q)).mono_right (a_sub U s j),
        ((Eij_disj I.graph s hqt).mono_left (a_sub U s q)).mono_right hXsE⟩
    · by_contra hc; exact hjr ⟨s, Ne.symm hjs, lt_of_not_ge hc⟩
  have key3 : X s ∪ W ⊆ X' s := by
    refine Finset.union_subset hXsub (Finset.biUnion_subset.2 ?_)
    intro q hq
    obtain ⟨⟨r, hr⟩, hns⟩ := (Finset.mem_filter.1 hq).2
    have hrs : r ≠ s := fun h => hns (h ▸ hr)
    exact sub_of_holds (((hR3 s hsnr).2.2 q ⟨r, hr⟩).2 r hr hrs)
  exact le_trans key1 (le_trans key2 (v_mono I s key3))

lemma part4b (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DS2 U X X' used) (st : Fin n × Fin n)
    (hst : st ∈ used) (j : Fin n) (hjs : j ≠ st.1) : ¬ StronglyEnvies I.v X' st.1 j := by
  by_cases hjr : IsResented U X j
  · exact part2 hI hX hd j hjr st.1 (Ne.symm hjs)
  rintro ⟨g, hg, hlt⟩
  have := v_mono I st.1 (Finset.erase_subset g (X' j))
  linarith [noenvy_s hI hX hd st hst j hjs hjr]

lemma part4a (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DS2 U X X' used) (st : Fin n × Fin n)
    (hst : st ∈ used) (i : Fin n) (his : i ≠ st.1) : ¬ Envies I.v X' i st.1 := by
  have h1 := part1 hI hX hd
  have hX0 := hX
  have hd0 := hd
  have hH := hX.1
  obtain ⟨⟨⟨hO, hU, hF, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  obtain ⟨s, t⟩ := st
  dsimp only at his ⊢
  have hsp := hUsed _ hst
  have hXsE : X s ⊆ I.graph.Eij s t := support_sub hsp
  obtain ⟨hst', hsnr, htnr, hXs⟩ := hsp
  obtain ⟨h2a, h2b, h2c⟩ := hR2 _ hst
  dsimp only at h2a h2b h2c
  unfold Envies
  rw [not_lt]
  by_cases hit : i = t
  · rw [hit]
    have e : I.v t (X' s) = I.v t (X s) := by rw [I.supported t (X' s), h2b, ← I.supported]
    rw [e]
    refine le_trans ?_ (h1 t)
    have hnr : I.v t (U.a t s) ≤ I.v t (X t) := by
      by_contra hc; exact hsnr ⟨t, Ne.symm hst', lt_of_not_ge hc⟩
    rcases hXs with h | h <;> rw [h]
    · exact le_trans (le_a_ij U t s).1 hnr
    · exact le_trans (U.a_ge_b t s) hnr
  by_cases hir : IsResented U X i
  · obtain ⟨r, hr⟩ := hir
    by_cases hrs : r = s
    · rw [hrs] at hr; exact not_lt.1 (part3 hI hX0 hd0 s i hr)
    rw [hR5 i ⟨r, hr⟩]
    refine le_trans ?_ (hDP r i hr).2
    have hXi := hres r i hr
    have hrnr : ¬ IsResented U X r := resenter_not_resented hH hr
    apply comp_le I hI i
    intro j
    by_cases hji : j = i
    · rw [hji, Eij_self]; simp
    by_cases hjr : j = r
    · rw [hjr]
      have hcov : I.graph.Eij i r ⊆ X' i ∪ X' r := by
        apply cover_of_holds (A := U.a i r) (B := U.b i r)
        · show X' i ∩ _ = _
          rw [hR5 i ⟨r, hr⟩, hXi]; exact Finset.inter_eq_left.2 (a_sub U i r)
        · exact ((hR3 r hrnr).2.2 i ⟨r, hr⟩).1 hr
        · exact (U.cover i r).ge
      rw [covered hA' (Ne.symm his) (fun h => hrs h.symm) hcov]
      exact v_mono I i (Finset.empty_subset _)
    by_cases hjs : j = s
    · rw [hjs]
      have hXiE : X i ∩ I.graph.Eij i s = ∅ := by
        rw [hXi]
        exact Finset.disjoint_iff_inter_eq_empty.1
          ((Eij_disj I.graph i hrs).mono_left (a_sub U i r))
      have hXsE' : X s ∩ I.graph.Eij i s = ∅ := by
        rw [Eij_comm I.graph i s]
        exact Finset.disjoint_iff_inter_eq_empty.1
          ((Eij_disj I.graph s (fun h => hit h.symm)).mono_left hXsE)
      refine le_trans (rule4_le U hR4 i s s) (v_mono I i ?_)
      rw [← Aset_inter_empty U (Ne.symm his) hXiE hXsE']
      exact Finset.inter_subset_inter Finset.subset_union_right (subset_refl _)
    · have hXiE : X i ∩ I.graph.Eij i j = ∅ := by
        rw [hXi]
        exact Finset.disjoint_iff_inter_eq_empty.1
          ((Eij_disj I.graph i (fun h => hjr h.symm)).mono_left (a_sub U i r))
      exact le_trans (aset_bound hX0 hd0 hji hXiE (fun h => hjs h.symm) (fun w => hh r i w hr))
        (v_mono I i (Finset.inter_subset_inter Finset.subset_union_right (subset_refl _)))
  · by_cases hiu : ∃ st' ∈ used, i = st'.1
    · obtain ⟨st', hst'', rfl⟩ := hiu
      exact noenvy_s hI hX0 hd0 st' hst'' s (Ne.symm his) hsnr
    have hiu' : ∀ st' ∈ used, i ≠ st'.1 := fun st' h e => hiu ⟨st', h, e⟩
    apply comp_le I hI i
    intro q
    by_cases hqi : q = i
    · rw [hqi, Eij_self]; simp
    by_cases hqs : q = s
    · rw [hqs]
      obtain ⟨c1, c2⟩ := h2c i hir his hit hiu'
      dsimp only [Holds] at c1 c2
      rw [c1, Eij_comm I.graph i s, c2]; exact U.a_ge_b i s
    by_cases hqt : q = t
    · rw [hqt]
      have : X' s ∩ I.graph.Eij i t = ∅ := by
        ext g
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hg1 hg2
        have : g ∈ X' s ∩ I.graph.E t := Finset.mem_inter.2 ⟨hg1, Eij_subset_E' I.graph i t hg2⟩
        rw [h2b] at this
        have hg3 := hXsE (Finset.mem_inter.1 this).1
        rw [Eij_comm I.graph i t] at hg2
        rw [Eij_comm I.graph s t] at hg3
        exact Finset.disjoint_left.1 (Eij_disj I.graph t (fun h => his h.symm)) hg3 hg2
      rw [this]; exact v_mono I i (Finset.empty_subset _)
    by_cases hqr : IsResented U X q
    · obtain ⟨r, hr⟩ := hqr
      by_cases hri : r = i
      · rw [hri] at hr
        have hcov : I.graph.Eij i q ⊆ X' i ∪ X' q := by
          apply cover_of_holds (A := U.b q i) (B := U.a q i)
          · exact ((hR3 i hir).2.2 q ⟨i, hr⟩).1 hr
          · show X' q ∩ _ = _
            rw [hR5 q ⟨i, hr⟩, hres i q hr]; exact Finset.inter_eq_left.2 (a_sub U q i)
          · rw [Finset.union_comm, Eij_comm]; exact (U.cover q i).ge
        rw [covered hA' (Ne.symm his) (fun h => hqs h.symm) hcov]
        exact v_mono I i (Finset.empty_subset _)
      · have c := ((hR3 i hir).2.2 q ⟨r, hr⟩).2 r hr hri
        dsimp only [Holds] at c
        rw [c]; exact rule4_le U hR4 i q s
    · have hcov := rule1_cover (U := U) (hR1 i q (Ne.symm hqi) hir hqr)
      rw [covered hA' (Ne.symm his) (fun h => hqs h.symm) hcov]
      exact v_mono I i (Finset.empty_subset _)

end EFXMultigraph.S5L57

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L57

open EFXMultigraph EFXMultigraph.S5H

variable {n m : ℕ}

structure Cfg (n m : ℕ) where
  Γ : Multigraph n m
  a : Fin n → Fin n → Finset (Fin m)
  X : Alloc n m
  R : Fin n → Fin n → Prop
  s1 : Fin n
  t1 : Fin n
  s2 : Fin n
  t2 : Fin n

def Rs (c : Cfg n m) (x : Fin n) : Prop := ∃ y, c.R y x

noncomputable def sOf (c : Cfg n m) (p : Fin n) : Fin n :=
  if p = c.s1 ∨ p = c.t1 then c.s2 else c.s1

noncomputable def half (c : Cfg n m) (p q : Fin n) (g : Fin m) : Fin n :=
  if c.R p q then (if g ∈ c.a q p then q else p) else (if g ∈ c.a p q then p else sOf c p)

noncomputable def halfS (c : Cfg n m) (s z : Fin n) (g : Fin m) : Fin n :=
  if (s = c.s1 ∧ z = c.t1) ∨ (s = c.s2 ∧ z = c.t2) then (if g ∈ c.X s then s else z)
  else (if g ∈ c.a z s then z else s)

noncomputable def r4d (c : Cfg n m) (p q : Fin n) (g : Fin m) : Fin n :=
  if (c.X p ∩ c.Γ.Eij p q).Nonempty then (if g ∈ c.X p then p else q)
  else if (c.X q ∩ c.Γ.Eij p q).Nonempty then (if g ∈ c.X q then q else p)
  else (if g ∈ c.a p q then p else q)

noncomputable def ownU (c : Cfg n m) (p q : Fin n) (g : Fin m) : Fin n :=
  if Rs c p ∧ Rs c q then (if g ∈ c.a (min p q) (max p q) then c.s1 else c.s2)
  else if Rs c q then half c p q g
  else if Rs c p then half c q p g
  else if (p = c.s1 ∨ p = c.s2) ∧ (q = c.s1 ∨ q = c.s2) then
    (if g ∈ c.a c.s1 c.s2 then c.s1 else c.s2)
  else if p = c.s1 ∨ p = c.s2 then halfS c p q g
  else if q = c.s1 ∨ q = c.s2 then halfS c q p g
  else r4d c (min p q) (max p q) g

lemma ownU_symm (c : Cfg n m) (p q : Fin n) (g : Fin m) : ownU c p q g = ownU c q p g := by
  unfold ownU
  by_cases hp : Rs c p <;> by_cases hq : Rs c q
  · simp only [hp, hq, and_self, if_true, min_comm, max_comm]
  · simp only [hp, hq, and_false, false_and, if_false, if_true]
  · simp only [hp, hq, and_false, false_and, if_false, if_true]
  · simp only [hp, hq, and_false, false_and, if_false]
    by_cases hpS : p = c.s1 ∨ p = c.s2 <;> by_cases hqS : q = c.s1 ∨ q = c.s2
    · simp only [hpS, hqS, and_self, if_true]
    · simp only [hpS, hqS, and_false, false_and, if_false, if_true]
    · simp only [hpS, hqS, and_false, false_and, if_false, if_true]
    · simp only [hpS, hqS, and_false, false_and, if_false, min_comm, max_comm]

noncomputable def owner (c : Cfg n m) (g : Fin m) : Fin n :=
  if h : ∃ pq : Fin n × Fin n, c.Γ.ends g = s(pq.1, pq.2) then
    ownU c (Classical.choose h).1 (Classical.choose h).2 g
  else c.s1

noncomputable def dumpAlloc (c : Cfg n m) : Alloc n m :=
  fun x => Finset.univ.filter (fun g => owner c g = x)

lemma mem_dump (c : Cfg n m) (x : Fin n) (g : Fin m) : g ∈ dumpAlloc c x ↔ owner c g = x := by
  simp [dumpAlloc]

lemma owner_eq (c : Cfg n m) {p q : Fin n} {g : Fin m} (hg : g ∈ c.Γ.Eij p q) :
    owner c g = ownU c p q g := by
  have he : c.Γ.ends g = s(p, q) := (mem_Eij c.Γ p q g).1 hg
  have h : ∃ pq : Fin n × Fin n, c.Γ.ends g = s(pq.1, pq.2) := ⟨(p, q), he⟩
  unfold owner
  rw [dif_pos h]
  have hs : s(p, q) = s((Classical.choose h).1, (Classical.choose h).2) :=
    he.symm.trans (Classical.choose_spec h)
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]
  · rw [← h1, ← h2, ownU_symm]

lemma dump_alloc (c : Cfg n m) : IsAllocation (dumpAlloc c) := by
  intro x y hxy
  rw [Finset.disjoint_left]
  intro g h1 h2
  rw [mem_dump] at h1 h2
  exact hxy (h1.symm.trans h2)

lemma dump_complete (c : Cfg n m) : IsComplete (dumpAlloc c) := by
  unfold IsComplete allocated
  ext g
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact ⟨owner c g, (mem_dump c _ g).2 rfl⟩

lemma sOf_mem (c : Cfg n m) (p : Fin n) : sOf c p = c.s1 ∨ sOf c p = c.s2 := by
  unfold sOf; split_ifs <;> simp

lemma half_mem (c : Cfg n m) (p q : Fin n) (g : Fin m) :
    half c p q g = p ∨ half c p q g = q ∨ half c p q g = c.s1 ∨ half c p q g = c.s2 := by
  unfold half
  rcases sOf_mem c p with h1 | h1 <;> split_ifs <;> simp [h1]

lemma halfS_mem (c : Cfg n m) (p q : Fin n) (g : Fin m) :
    halfS c p q g = p ∨ halfS c p q g = q := by
  unfold halfS; split_ifs <;> simp

lemma r4d_mem (c : Cfg n m) (p q : Fin n) (g : Fin m) :
    r4d c p q g = p ∨ r4d c p q g = q := by
  unfold r4d; split_ifs <;> simp

lemma ownU_mem (c : Cfg n m) (p q : Fin n) (g : Fin m) :
    ownU c p q g = p ∨ ownU c p q g = q ∨ ownU c p q g = c.s1 ∨ ownU c p q g = c.s2 := by
  unfold ownU
  split_ifs
  · simp
  · simp
  · rcases half_mem c p q g with h | h | h | h <;> simp [h]
  · rcases half_mem c q p g with h | h | h | h <;> simp [h]
  · simp
  · simp
  · rcases halfS_mem c p q g with h | h <;> simp [h]
  · rcases halfS_mem c q p g with h | h <;> simp [h]
  · rcases r4d_mem c (min p q) (max p q) g with h | h <;> rw [h]
    · rcases min_choice p q with h' | h' <;> simp [h']
    · rcases max_choice p q with h' | h' <;> simp [h']

lemma inter_split (c : Cfg n m) {p q x y : Fin n} {C : Finset (Fin m)} (hxy : x ≠ y)
    (h : ∀ g ∈ c.Γ.Eij p q, ownU c p q g = if g ∈ C then x else y) :
    dumpAlloc c x ∩ c.Γ.Eij p q = C ∩ c.Γ.Eij p q ∧
      dumpAlloc c y ∩ c.Γ.Eij p q = c.Γ.Eij p q \ C ∧
      ∀ l, l ≠ x → l ≠ y → dumpAlloc c l ∩ c.Γ.Eij p q = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · ext g
    simp only [Finset.mem_inter, mem_dump]
    constructor
    · rintro ⟨h1, h2⟩
      rw [owner_eq c h2, h g h2] at h1
      refine ⟨?_, h2⟩
      by_contra hC; rw [if_neg hC] at h1; exact hxy h1.symm
    · rintro ⟨h1, h2⟩
      rw [owner_eq c h2, h g h2, if_pos h1]; exact ⟨rfl, h2⟩
  · ext g
    simp only [Finset.mem_inter, mem_dump, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [owner_eq c h2, h g h2] at h1
      refine ⟨h2, fun hC => ?_⟩
      rw [if_pos hC] at h1; exact hxy h1
    · rintro ⟨h2, h1⟩
      rw [owner_eq c h2, h g h2, if_neg h1]; exact ⟨rfl, h2⟩
  · intro l hlx hly
    ext g
    simp only [Finset.mem_inter, mem_dump, Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    rw [owner_eq c h2, h g h2] at h1
    split_ifs at h1
    · exact hlx h1.symm
    · exact hly h1.symm

end EFXMultigraph.S5L57

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L57

open EFXMultigraph EFXMultigraph.S5H

variable {n m : ℕ} {I : MultigraphInstance n m}

abbrev cfgOf (U : UnitBundles I) (X : Alloc n m) (s1 t1 s2 t2 : Fin n) : Cfg n m :=
  ⟨I.graph, U.a, X, Resents U X, s1, t1, s2, t2⟩

def Good (U : UnitBundles I) (X : Alloc n m) (s1 t1 s2 t2 : Fin n) : Prop :=
  IsHeightOne U X ∧ IsSupportPair U X s1 t1 ∧ IsSupportPair U X s2 t2 ∧
    s1 ≠ s2 ∧ s1 ≠ t2 ∧ t1 ≠ s2 ∧ t1 ≠ t2

lemma ex_pair (Γ : Multigraph n m) (g : Fin m) : ∃ u v, g ∈ Γ.Eij u v := by
  obtain ⟨⟨u, v⟩, h⟩ := Quot.exists_rep (Γ.ends g)
  exact ⟨u, v, (mem_Eij Γ u v g).2 h.symm⟩

def IsPU (U : UnitBundles I) (i j : Fin n) (B : Finset (Fin m)) : Prop :=
  B = U.a i j ∨ B = U.b i j ∨ B = U.a j i ∨ B = U.b j i

lemma IsPU_symm {U : UnitBundles I} {i j : Fin n} {B : Finset (Fin m)} (h : IsPU U i j B) :
    IsPU U j i B := by
  unfold IsPU at *; tauto

section Ev

variable (c : Cfg n m) {p q : Fin n} (g : Fin m)

lemma ev_RR (hp : Rs c p) (hq : Rs c q) :
    ownU c p q g = if g ∈ c.a (min p q) (max p q) then c.s1 else c.s2 := by
  simp [ownU, hp, hq]

lemma ev_PR (hp : ¬ Rs c p) (hq : Rs c q) : ownU c p q g = half c p q g := by
  simp [ownU, hp, hq]

lemma ev_RP (hp : Rs c p) (hq : ¬ Rs c q) : ownU c p q g = half c q p g := by
  simp [ownU, hp, hq]

lemma ev_SS (hp : ¬ Rs c p) (hq : ¬ Rs c q) (hpS : p = c.s1 ∨ p = c.s2)
    (hqS : q = c.s1 ∨ q = c.s2) : ownU c p q g = if g ∈ c.a c.s1 c.s2 then c.s1 else c.s2 := by
  unfold ownU; rw [if_neg (by tauto), if_neg hq, if_neg hp, if_pos ⟨hpS, hqS⟩]

lemma ev_SN (hp : ¬ Rs c p) (hq : ¬ Rs c q) (hpS : p = c.s1 ∨ p = c.s2)
    (hqS : ¬ (q = c.s1 ∨ q = c.s2)) : ownU c p q g = halfS c p q g := by
  unfold ownU; rw [if_neg (by tauto), if_neg hq, if_neg hp, if_neg (by tauto), if_pos hpS]

lemma ev_NS (hp : ¬ Rs c p) (hq : ¬ Rs c q) (hpS : ¬ (p = c.s1 ∨ p = c.s2))
    (hqS : q = c.s1 ∨ q = c.s2) : ownU c p q g = halfS c q p g := by
  unfold ownU
  rw [if_neg (by tauto), if_neg hq, if_neg hp, if_neg (by tauto), if_neg hpS, if_pos hqS]

lemma ev_NN (hp : ¬ Rs c p) (hq : ¬ Rs c q) (hpS : ¬ (p = c.s1 ∨ p = c.s2))
    (hqS : ¬ (q = c.s1 ∨ q = c.s2)) : ownU c p q g = r4d c (min p q) (max p q) g := by
  unfold ownU
  rw [if_neg (by tauto), if_neg hq, if_neg hp, if_neg (by tauto), if_neg hpS, if_neg hqS]

lemma half_R (h : c.R p q) : half c p q g = if g ∈ c.a q p then q else p := by
  simp [half, h]

lemma half_nR (h : ¬ c.R p q) : half c p q g = if g ∈ c.a p q then p else sOf c p := by
  simp [half, h]

lemma halfS_SP (h : (p = c.s1 ∧ q = c.t1) ∨ (p = c.s2 ∧ q = c.t2)) :
    halfS c p q g = if g ∈ c.X p then p else q := by
  simp only [halfS, if_pos h]

lemma halfS_nSP (h : ¬ ((p = c.s1 ∧ q = c.t1) ∨ (p = c.s2 ∧ q = c.t2))) :
    halfS c p q g = if g ∈ c.a q p then q else p := by
  simp only [halfS, if_neg h]

end Ev

section

variable {U : UnitBundles I} {X : Alloc n m} {s1 t1 s2 t2 : Fin n}
  (hG : Good U X s1 t1 s2 t2)
include hG

lemma g_s1 : ¬ IsResented U X s1 := hG.2.1.2.1
lemma g_t1 : ¬ IsResented U X t1 := hG.2.1.2.2.1
lemma g_s2 : ¬ IsResented U X s2 := hG.2.2.1.2.1
lemma g_t2 : ¬ IsResented U X t2 := hG.2.2.1.2.2.1
lemma g_st1 : s1 ≠ t1 := hG.2.1.1
lemma g_st2 : s2 ≠ t2 := hG.2.2.1.1

lemma sOf_ne (p : Fin n) : sOf (cfgOf U X s1 t1 s2 t2) p ≠ p := by
  obtain ⟨-, -, -, h12, h1t2, ht1s2, -⟩ := hG
  unfold sOf
  dsimp only
  split_ifs with h
  · rcases h with rfl | rfl
    · exact Ne.symm h12
    · exact Ne.symm ht1s2
  · intro e; exact h (Or.inl e.symm)

lemma r4d_form (u v : Fin n) (huv : u ≠ v) :
    ∃ (C : Finset (Fin m)) (x y : Fin n), x ≠ y ∧ IsPU U u v (C ∩ I.graph.Eij u v) ∧
      (∀ g ∈ I.graph.Eij u v, r4d (cfgOf U X s1 t1 s2 t2) u v g = if g ∈ C then x else y) ∧
      ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  have hU := hG.1.1.2.1
  by_cases h1 : (X u ∩ I.graph.Eij u v).Nonempty
  · refine ⟨X u, u, v, huv, ?_, fun g _ => by simp only [r4d]; rw [if_pos h1], Or.inl ⟨rfl, rfl⟩⟩
    rcases (hU u).1 v (Ne.symm huv) with h | h | h <;> dsimp only [Holds] at h
    · left; exact h
    · right; right; right; exact h
    · rw [h] at h1; simp at h1
  by_cases h2 : (X v ∩ I.graph.Eij u v).Nonempty
  · refine ⟨X v, v, u, Ne.symm huv, ?_, fun g _ => by simp only [r4d]; rw [if_neg h1, if_pos h2],
      Or.inr ⟨rfl, rfl⟩⟩
    rw [Eij_comm] at h2 ⊢
    rcases (hU v).1 u huv with h | h | h <;> dsimp only [Holds] at h
    · right; right; left; exact h
    · right; left; exact h
    · rw [h] at h2; simp at h2
  · refine ⟨U.a u v, u, v, huv, Or.inl (Finset.inter_eq_left.2 (a_sub U u v)),
      fun g _ => by simp only [r4d]; rw [if_neg h1, if_neg h2], Or.inl ⟨rfl, rfl⟩⟩

lemma split_form (p q : Fin n) (hpq : p ≠ q) :
    ∃ (C : Finset (Fin m)) (x y : Fin n), x ≠ y ∧ IsPU U p q (C ∩ I.graph.Eij p q) ∧
      (∀ g ∈ I.graph.Eij p q, ownU (cfgOf U X s1 t1 s2 t2) p q g = if g ∈ C then x else y) ∧
      (¬ IsResented U X p → ¬ IsResented U X q → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
  have hsoff := sOf_ne hG
  obtain ⟨hH, hsp1, hsp2, h12, h1t2, ht1s2, ht1t2⟩ := hG
  have hsub1 := support_sub hsp1
  have hsub2 := support_sub hsp2
  set c := cfgOf U X s1 t1 s2 t2 with hc
  have aPU : ∀ i j : Fin n, (i = p ∧ j = q) ∨ (i = q ∧ j = p) →
      IsPU U p q (U.a i j ∩ I.graph.Eij p q) := by
    rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; exact Finset.inter_eq_left.2 (a_sub U _ _)
    · right; right; left; rw [Eij_comm]; exact Finset.inter_eq_left.2 (a_sub U _ _)
  by_cases hp : IsResented U X p <;> by_cases hq : IsResented U X q
  · -- both resented
    refine ⟨U.a (min p q) (max p q), s1, s2, h12, ?_, fun g _ => ev_RR c g hp hq,
      fun h => absurd hp h⟩
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]; exact aPU p q (Or.inl ⟨rfl, rfl⟩)
    · rw [min_eq_right h, max_eq_left h]; exact aPU q p (Or.inr ⟨rfl, rfl⟩)
  · -- p resented, q root
    by_cases hR : Resents U X q p
    · refine ⟨U.a p q, p, q, hpq, aPU p q (Or.inl ⟨rfl, rfl⟩), fun g _ => ?_,
        fun h => absurd hp h⟩
      rw [ev_RP c g hp hq, half_R c g hR]
    · refine ⟨U.a q p, q, sOf c q, (hsoff q).symm, aPU q p (Or.inr ⟨rfl, rfl⟩),
        fun g _ => ?_, fun h => absurd hp h⟩
      rw [ev_RP c g hp hq, half_nR c g hR]
  · -- p root, q resented
    by_cases hR : Resents U X p q
    · refine ⟨U.a q p, q, p, Ne.symm hpq, aPU q p (Or.inr ⟨rfl, rfl⟩), fun g _ => ?_,
        fun _ h => absurd hq h⟩
      rw [ev_PR c g hp hq, half_R c g hR]
    · refine ⟨U.a p q, p, sOf c p, (hsoff p).symm, aPU p q (Or.inl ⟨rfl, rfl⟩),
        fun g _ => ?_, fun _ h => absurd hq h⟩
      rw [ev_PR c g hp hq, half_nR c g hR]
  · -- both roots
    by_cases hpS : p = s1 ∨ p = s2 <;> by_cases hqS : q = s1 ∨ q = s2
    · have hpq' : (p = s1 ∧ q = s2) ∨ (p = s2 ∧ q = s1) := by
        rcases hpS with rfl | rfl <;> rcases hqS with rfl | rfl
        · exact absurd rfl hpq
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hpq
      refine ⟨U.a s1 s2, s1, s2, h12, ?_, fun g _ => ev_SS c g hp hq hpS hqS, fun _ _ => ?_⟩
      · rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact aPU p q (Or.inl ⟨rfl, rfl⟩)
        · exact aPU q p (Or.inr ⟨rfl, rfl⟩)
      · rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    · by_cases hsp : (p = s1 ∧ q = t1) ∨ (p = s2 ∧ q = t2)
      · refine ⟨X p, p, q, hpq, ?_, fun g _ => ?_, fun _ _ => Or.inl ⟨rfl, rfl⟩⟩
        · have hsp' : IsSupportPair U X p q := by
            rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hsp1
            · exact hsp2
          rw [Finset.inter_eq_left.2 (support_sub hsp')]
          rcases hsp'.2.2.2 with h | h
          · left; exact h
          · right; right; right; exact h
        · rw [ev_SN c g hp hq hpS hqS, halfS_SP c g hsp]
      · refine ⟨U.a q p, q, p, Ne.symm hpq, aPU q p (Or.inr ⟨rfl, rfl⟩), fun g _ => ?_,
          fun _ _ => Or.inr ⟨rfl, rfl⟩⟩
        rw [ev_SN c g hp hq hpS hqS, halfS_nSP c g hsp]
    · by_cases hsp : (q = s1 ∧ p = t1) ∨ (q = s2 ∧ p = t2)
      · refine ⟨X q, q, p, Ne.symm hpq, ?_, fun g _ => ?_, fun _ _ => Or.inr ⟨rfl, rfl⟩⟩
        · have hsp' : IsSupportPair U X q p := by
            rcases hsp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hsp1
            · exact hsp2
          rw [Eij_comm, Finset.inter_eq_left.2 (support_sub hsp')]
          rcases hsp'.2.2.2 with h | h
          · right; right; left; exact h
          · right; left; exact h
        · rw [ev_NS c g hp hq hpS hqS, halfS_SP c g hsp]
      · refine ⟨U.a p q, p, q, hpq, aPU p q (Or.inl ⟨rfl, rfl⟩), fun g _ => ?_,
          fun _ _ => Or.inl ⟨rfl, rfl⟩⟩
        rw [ev_NS c g hp hq hpS hqS, halfS_nSP c g hsp]
    · rcases le_total p q with h | h
      · obtain ⟨C, x, y, hxy, hC, hown, hr⟩ := r4d_form ⟨hH, hsp1, hsp2, h12, h1t2, ht1s2, ht1t2⟩ p q hpq
        refine ⟨C, x, y, hxy, hC, fun g hg => ?_, fun _ _ => hr⟩
        rw [ev_NN c g hp hq hpS hqS, min_eq_left h, max_eq_right h]; exact hown g hg
      · obtain ⟨C, x, y, hxy, hC, hown, hr⟩ :=
          r4d_form ⟨hH, hsp1, hsp2, h12, h1t2, ht1s2, ht1t2⟩ q p (Ne.symm hpq)
        refine ⟨C, x, y, hxy, ?_, fun g hg => ?_, fun _ _ => ?_⟩
        · rw [Eij_comm]; exact IsPU_symm hC
        · rw [ev_NN c g hp hq hpS hqS, min_eq_right h, max_eq_left h]
          exact hown g (by rw [Eij_comm]; exact hg)
        · rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩

end

end EFXMultigraph.S5L57

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L57

open EFXMultigraph EFXMultigraph.S5H

variable {n m : ℕ} {I : MultigraphInstance n m}

section

variable {U : UnitBundles I} {X : Alloc n m} {s1 t1 s2 t2 : Fin n}

lemma inter_split' {p q x y : Fin n} {C : Finset (Fin m)} (hxy : x ≠ y)
    (h : ∀ g ∈ I.graph.Eij p q, ownU (cfgOf U X s1 t1 s2 t2) p q g = if g ∈ C then x else y) :
    dumpAlloc (cfgOf U X s1 t1 s2 t2) x ∩ I.graph.Eij p q = C ∩ I.graph.Eij p q ∧
      dumpAlloc (cfgOf U X s1 t1 s2 t2) y ∩ I.graph.Eij p q = I.graph.Eij p q \ C ∧
      ∀ l, l ≠ x → l ≠ y → dumpAlloc (cfgOf U X s1 t1 s2 t2) l ∩ I.graph.Eij p q = ∅ :=
  inter_split _ hxy h

lemma owner_eq' {p q : Fin n} {g : Fin m} (hg : g ∈ I.graph.Eij p q) :
    owner (cfgOf U X s1 t1 s2 t2) g = ownU (cfgOf U X s1 t1 s2 t2) p q g :=
  owner_eq _ hg

lemma compl_PU {i j : Fin n} {D : Finset (Fin m)} (hD : IsPU U i j D) :
    ∃ A B : Finset (Fin m), ((A = U.a i j ∧ B = U.b i j) ∨ (A = U.a j i ∧ B = U.b j i)) ∧
      ((D = A ∧ I.graph.Eij i j \ D = B) ∨ (D = B ∧ I.graph.Eij i j \ D = A)) := by
  rcases hD with rfl | rfl | rfl | rfl
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, E_sdiff_a U i j⟩⟩
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, E_sdiff_b U i j⟩⟩
  · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, by rw [Eij_comm]; exact E_sdiff_a U j i⟩⟩
  · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, by rw [Eij_comm]; exact E_sdiff_b U j i⟩⟩

end

section

variable {U : UnitBundles I} {X : Alloc n m} {s1 t1 s2 t2 : Fin n}
  (hG : Good U X s1 t1 s2 t2)
include hG

lemma d_rule4 (i j : Fin n) (hij : i ≠ j) :
    ∃ A B : Finset (Fin m), ((A = U.a i j ∧ B = U.b i j) ∨ (A = U.a j i ∧ B = U.b j i)) ∧
      ∀ l, dumpAlloc (cfgOf U X s1 t1 s2 t2) l ∩ I.graph.Eij i j = ∅ ∨
        dumpAlloc (cfgOf U X s1 t1 s2 t2) l ∩ I.graph.Eij i j = A ∨
        dumpAlloc (cfgOf U X s1 t1 s2 t2) l ∩ I.graph.Eij i j = B := by
  obtain ⟨C, x, y, hxy, hC, hown, -⟩ := split_form hG i j hij
  obtain ⟨h1, h2, h3⟩ := inter_split' hxy hown
  rw [← Finset.sdiff_inter_self_right] at h2
  obtain ⟨A, B, hAB, hD⟩ := compl_PU hC
  refine ⟨A, B, hAB, fun l => ?_⟩
  by_cases hlx : l = x
  · rw [hlx, h1]; rcases hD with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> simp
  by_cases hly : l = y
  · rw [hly, h2]; rcases hD with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp
  exact Or.inl (h3 l hlx hly)

lemma d_rule1 (p r : Fin n) (hpr : p ≠ r) (hp : ¬ IsResented U X p) (hr : ¬ IsResented U X r) :
    ∃ A B : Finset (Fin m), ((A = U.a p r ∧ B = U.b p r) ∨ (A = U.a r p ∧ B = U.b r p)) ∧
      ((Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) p r A ∧
          Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) r p B) ∨
        (Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) p r B ∧
          Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) r p A)) := by
  obtain ⟨C, x, y, hxy, hC, hown, hroot⟩ := split_form hG p r hpr
  obtain ⟨h1, h2, -⟩ := inter_split' hxy hown
  rw [← Finset.sdiff_inter_self_right] at h2
  obtain ⟨A, B, hAB, hD⟩ := compl_PU hC
  refine ⟨A, B, hAB, ?_⟩
  unfold Holds
  rw [Eij_comm I.graph r p]
  rcases hroot hp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hD with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨h1.trans e1, h2.trans e2⟩
  · exact Or.inr ⟨h1.trans e1, h2.trans e2⟩
  · exact Or.inr ⟨h2.trans e2, h1.trans e1⟩
  · exact Or.inl ⟨h2.trans e2, h1.trans e1⟩

lemma S_vac {p q : Fin n} (hpS : p = s1 ∨ p = s2)
    (hq : ¬ ((p = s1 ∧ q = t1) ∨ (p = s2 ∧ q = t2))) : X p ∩ I.graph.Eij p q = ∅ := by
  obtain ⟨-, hsp1, hsp2, -⟩ := hG
  rcases hpS with rfl | rfl
  · have hqt : q ≠ t1 := fun h => hq (Or.inl ⟨rfl, h⟩)
    exact Finset.disjoint_iff_inter_eq_empty.1
      ((Eij_disj I.graph p (Ne.symm hqt)).mono_left (support_sub hsp1))
  · have hqt : q ≠ t2 := fun h => hq (Or.inr ⟨rfl, h⟩)
    exact Finset.disjoint_iff_inter_eq_empty.1
      ((Eij_disj I.graph p (Ne.symm hqt)).mono_left (support_sub hsp2))

lemma keep_or_take (p q : Fin n) (hp : ¬ IsResented U X p) (hpq : p ≠ q) :
    (∀ g, g ∈ X p → g ∈ I.graph.Eij p q → owner (cfgOf U X s1 t1 s2 t2) g = p) ∨
      (∀ g ∈ U.a p q, owner (cfgOf U X s1 t1 s2 t2) g = p) := by
  have hO := hG.1.1.1
  have hres := hG.1.1.2.2.2
  set c := cfgOf U X s1 t1 s2 t2 with hc
  have hp' : ¬ Rs c p := hp
  by_cases hq : IsResented U X q
  · by_cases hR : Resents U X p q
    · left; intro g hgX hgE
      rw [owner_eq' hgE, ev_PR c g hp' hq, half_R c g hR, if_neg]
      intro hga
      have : g ∈ X q := by rw [hres p q hR]; exact hga
      exact Finset.disjoint_left.1 (hO.1 hpq) hgX this
    · right; intro g hga
      rw [owner_eq' (a_sub U p q hga), ev_PR c g hp' hq, half_nR c g hR, if_pos hga]
  have hq' : ¬ Rs c q := hq
  by_cases hpS : p = s1 ∨ p = s2 <;> by_cases hqS : q = s1 ∨ q = s2
  · left; intro g hgX hgE
    have hsp : ¬ ((p = s1 ∧ q = t1) ∨ (p = s2 ∧ q = t2)) := by
      have e1 := hG.2.2.2.2.2.1
      have e2 := hG.2.2.2.2.1
      have e3 := hG.2.1.1
      have e4 := hG.2.2.1.1
      rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
      · rcases hqS with h | h
        · exact e3 h.symm
        · exact e1 h
      · rcases hqS with h | h
        · exact e2 h.symm
        · exact e4 h.symm
    have := S_vac hG hpS hsp
    have hg : g ∈ X p ∩ I.graph.Eij p q := Finset.mem_inter.2 ⟨hgX, hgE⟩
    rw [this] at hg; simp at hg
  · left; intro g hgX hgE
    by_cases hsp : (p = s1 ∧ q = t1) ∨ (p = s2 ∧ q = t2)
    · rw [owner_eq' hgE, ev_SN c g hp' hq' hpS hqS, halfS_SP c g hsp, if_pos hgX]
    · have := S_vac hG hpS hsp
      have hg : g ∈ X p ∩ I.graph.Eij p q := Finset.mem_inter.2 ⟨hgX, hgE⟩
      rw [this] at hg; simp at hg
  · by_cases hsp : (q = s1 ∧ p = t1) ∨ (q = s2 ∧ p = t2)
    · left; intro g hgX hgE
      rw [owner_eq' hgE, ev_NS c g hp' hq' hpS hqS, halfS_SP c g hsp, if_neg]
      intro hgq; exact Finset.disjoint_left.1 (hO.1 hpq) hgX hgq
    · right; intro g hga
      rw [owner_eq' (a_sub U p q hga), ev_NS c g hp' hq' hpS hqS, halfS_nSP c g hsp, if_pos hga]
  · left; intro g hgX hgE
    rw [owner_eq' hgE, ev_NN c g hp' hq' hpS hqS]
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
      simp only [r4d]
      rw [if_pos ⟨g, Finset.mem_inter.2 ⟨hgX, hgE⟩⟩, if_pos hgX]
    · rw [min_eq_right h, max_eq_left h]
      simp only [r4d]
      split_ifs with h1 h2 h3 h4
      · exact absurd (Finset.disjoint_left.1 (hO.1 hpq) hgX h2) id
      · rfl
      · rfl
      · exact absurd ⟨g, Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact hgE⟩⟩ h3
      · exact absurd ⟨g, Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact hgE⟩⟩ h3

lemma d_rule3 (p : Fin n) (hp : ¬ IsResented U X p) :
    (∀ q, U.a p q ⊆ X p → U.a p q ⊆ dumpAlloc (cfgOf U X s1 t1 s2 t2) p) ∧
    (∀ q, U.b q p ⊆ X p → U.a p q ⊆ dumpAlloc (cfgOf U X s1 t1 s2 t2) p ∨
      U.b q p ⊆ dumpAlloc (cfgOf U X s1 t1 s2 t2) p) ∧
    (∀ q, IsResented U X q →
      (Resents U X p q → Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) p q (U.b q p)) ∧
      (∀ r, Resents U X r q → r ≠ p →
        Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) p q (U.a p q))) := by
  have hB := hG.1.1
  set c := cfgOf U X s1 t1 s2 t2 with hc
  have hp' : ¬ Rs c p := hp
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ⟨fun hR => ?_, fun r hr hrp => ?_⟩⟩
  · by_cases hpq : p = q
    · subst hpq; have := a_sub U p p; rw [Eij_self] at this
      rw [Finset.subset_empty.1 this]; exact Finset.empty_subset _
    rcases keep_or_take hG p q hp hpq with h | h
    · intro g hg; rw [mem_dump]; exact h g (hq hg) (a_sub U p q hg)
    · intro g hg; rw [mem_dump]; exact h g hg
  · by_cases hpq : p = q
    · subst hpq; left; have := a_sub U p p; rw [Eij_self] at this
      rw [Finset.subset_empty.1 this]; exact Finset.empty_subset _
    rcases keep_or_take hG p q hp hpq with h | h
    · right; intro g hg; rw [mem_dump]
      exact h g (hq hg) (by rw [Eij_comm]; exact b_sub U q p hg)
    · left; intro g hg; rw [mem_dump]; exact h g hg
  · have hpq : p ≠ q := hR.1
    have hq' : Rs c q := hq
    have := (inter_split' (s1 := s1) (t1 := t1) (s2 := s2) (t2 := t2) hpq.symm
      (fun g _ => by rw [ev_PR c g hp' hq', half_R c g hR])).2.1
    unfold Holds; rw [this, Eij_comm, E_sdiff_a]
  · have hpq : p ≠ q := fun h => hp (h ▸ hq)
    have hq' : Rs c q := hq
    have hnR : ¬ Resents U X p q := fun h => hrp (resent_unique hB hr h)
    have := (inter_split' (s1 := s1) (t1 := t1) (s2 := s2) (t2 := t2) (sOf_ne hG p).symm
      (fun g _ => by rw [ev_PR c g hp' hq', half_nR c g hnR])).1
    unfold Holds; rw [this]; exact Finset.inter_eq_left.2 (a_sub U p q)

lemma d_rule5 (q : Fin n) (hq : IsResented U X q) :
    dumpAlloc (cfgOf U X s1 t1 s2 t2) q = X q := by
  have hH := hG.1
  have hres := hG.1.1.2.2.2
  set c := cfgOf U X s1 t1 s2 t2 with hc
  have hq' : Rs c q := hq
  ext g
  rw [mem_dump]
  constructor
  · intro hown
    obtain ⟨u, v, hg⟩ := ex_pair I.graph g
    rw [owner_eq' hg] at hown
    have hqS : q ≠ s1 ∧ q ≠ s2 := ⟨fun h => g_s1 hG (h ▸ hq), fun h => g_s2 hG (h ▸ hq)⟩
    have key : ∀ z, g ∈ I.graph.Eij q z → ownU c q z g = q → g ∈ X q := by
      intro z hgz hz
      have hqz : q ≠ z := by intro h; rw [h, Eij_self] at hgz; simp at hgz
      by_cases hzr : IsResented U X z
      · rw [ev_RR c g hq' hzr] at hz
        split_ifs at hz
        · exact absurd hz.symm hqS.1
        · exact absurd hz.symm hqS.2
      · have hz' : ¬ Rs c z := hzr
        rw [ownU_symm, ev_PR c g hz' hq'] at hz
        by_cases hR : Resents U X z q
        · rw [half_R c g hR] at hz
          split_ifs at hz with h
          · rw [hres z q hR]; exact h
          · exact absurd hz (Ne.symm hqz)
        · rw [half_nR c g hR] at hz
          split_ifs at hz with h
          · exact absurd hz (Ne.symm hqz)
          · exfalso
            rcases sOf_mem c z with h' | h' <;> rw [h'] at hz
            · exact hqS.1 hz.symm
            · exact hqS.2 hz.symm
    rcases ownU_mem c u v g with h | h | h | h <;> rw [h] at hown
    · subst hown; exact key v hg (by rw [h])
    · subst hown; exact key u (by rw [Eij_comm]; exact hg) (by rw [ownU_symm, h])
    · exact absurd hown.symm hqS.1
    · exact absurd hown.symm hqS.2
  · intro hgX
    obtain ⟨r, hr⟩ := hq
    have hXq := hres r q hr
    have hr' : ¬ Rs c r := resenter_not_resented hH hr
    have hga : g ∈ U.a q r := hXq ▸ hgX
    rw [owner_eq' (p := r) (q := q) (by rw [Eij_comm]; exact a_sub U q r hga),
      ev_PR c g hr' hq', half_R c g hr, if_pos hga]

lemma own_root_notS (t z : Fin n) (g : Fin m) (ht : ¬ IsResented U X t)
    (htS : ¬ (t = s1 ∨ t = s2)) :
    ownU (cfgOf U X s1 t1 s2 t2) t z g = t ∨ ownU (cfgOf U X s1 t1 s2 t2) t z g = z ∨
      ownU (cfgOf U X s1 t1 s2 t2) t z g = sOf (cfgOf U X s1 t1 s2 t2) t := by
  set c := cfgOf U X s1 t1 s2 t2 with hc
  have ht' : ¬ Rs c t := ht
  by_cases hz : Rs c z
  · rw [ev_PR c g ht' hz]; unfold half; split_ifs <;> simp
  by_cases hzS : z = s1 ∨ z = s2
  · rw [ev_NS c g ht' hz htS hzS]; rcases halfS_mem c z t g with h | h <;> simp [h]
  · rw [ev_NN c g ht' hz htS hzS]
    rcases r4d_mem c (min t z) (max t z) g with h | h <;> rw [h]
    · rcases min_choice t z with h' | h' <;> simp [h']
    · rcases max_choice t z with h' | h' <;> simp [h']

lemma d_rule2 (s t s' : Fin n) (hS : (s = s1 ∧ t = t1 ∧ s' = s2) ∨ (s = s2 ∧ t = t2 ∧ s' = s1)) :
    Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) t s (I.graph.Eij s t \ X s) ∧
    dumpAlloc (cfgOf U X s1 t1 s2 t2) s ∩ I.graph.E t = X s ∩ I.graph.E t ∧
    ∀ p, ¬ IsResented U X p → p ≠ s → p ≠ t → p ≠ s1 → p ≠ s2 →
      Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) p s (U.a p s) ∧
      Holds I.graph (dumpAlloc (cfgOf U X s1 t1 s2 t2)) s p (U.b p s) := by
  obtain ⟨hH, hsp1, hsp2, h12, h1t2, ht1s2, ht1t2⟩ := hG
  have hG' : Good U X s1 t1 s2 t2 := ⟨hH, hsp1, hsp2, h12, h1t2, ht1s2, ht1t2⟩
  set c := cfgOf U X s1 t1 s2 t2 with hc
  have hsp : IsSupportPair U X s t := by
    rcases hS with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · exact hsp1
    · exact hsp2
  have hsS : s = s1 ∨ s = s2 := by rcases hS with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have htS : ¬ (t = s1 ∨ t = s2) := by
    rcases hS with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · rintro (h | h)
      · exact hsp1.1 h.symm
      · exact ht1s2 h
    · rintro (h | h)
      · exact h1t2 h.symm
      · exact hsp2.1 h.symm
  have hSP : (s = s1 ∧ t = t1) ∨ (s = s2 ∧ t = t2) := by
    rcases hS with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hs' : ¬ Rs c s := hsp.2.1
  have ht' : ¬ Rs c t := hsp.2.2.1
  have hst := hsp.1
  have hXs := support_sub hsp
  have hown : ∀ g ∈ I.graph.Eij s t, ownU c s t g = if g ∈ X s then s else t := fun g _ => by
    rw [ev_SN c g hs' ht' hsS htS, halfS_SP c g hSP]
  refine ⟨?_, ?_, fun p hp hps hpt hp1 hp2 => ?_⟩
  · unfold Holds; rw [Eij_comm]; exact (inter_split' hst hown).2.1
  · ext g
    simp only [Finset.mem_inter, mem_dump]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [E_eq_biUnion, Finset.mem_biUnion] at h2
      obtain ⟨z, -, hgz⟩ := h2
      rw [owner_eq' hgz] at h1
      by_cases hzs : z = s
      · rw [hzs, ownU_symm, hown g (by rw [Eij_comm]; rw [hzs] at hgz; exact hgz)] at h1
        split_ifs at h1 with h
        · exact h
        · exact absurd h1 (Ne.symm hst)
      · exfalso
        have hsOf : sOf c t = s' := by
          show (if t = s1 ∨ t = t1 then s2 else s1) = s'
          rcases hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rw [if_pos (Or.inr rfl)]
          · rw [if_neg]
            rintro (h | h)
            · exact h1t2 h.symm
            · exact ht1t2 h.symm
        have hs's : s' ≠ s := by
          rcases hS with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
          · exact Ne.symm h12
          · exact h12
        rcases own_root_notS hG' t z g hsp.2.2.1 htS with h | h | h <;> rw [h] at h1
        · exact hst h1.symm
        · exact hzs h1
        · rw [hsOf] at h1; exact hs's h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [owner_eq' (hXs h1), hown g (hXs h1), if_pos h1]
  · have hp' : ¬ Rs c p := hp
    have hpS : ¬ (p = s1 ∨ p = s2) := by rintro (h | h) <;> contradiction
    have hnSP : ¬ ((s = c.s1 ∧ p = c.t1) ∨ (s = c.s2 ∧ p = c.t2)) := by
      rcases hS with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hpt h
        · exact h12 h
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact h12 h.symm
        · exact hpt h
    have hown2 : ∀ g ∈ I.graph.Eij s p, ownU c s p g = if g ∈ U.a p s then p else s :=
      fun g _ => by rw [ev_SN c g hs' hp' hsS hpS, halfS_nSP c g hnSP]
    obtain ⟨e1, e2, -⟩ := inter_split' hps hown2
    unfold Holds
    refine ⟨?_, ?_⟩
    · rw [Eij_comm, e1]; exact Finset.inter_eq_left.2 (by rw [Eij_comm]; exact a_sub U p s)
    · rw [e2, Eij_comm, E_sdiff_a]

lemma d_incident (y : Fin n) (hy1 : y ≠ s1) (hy2 : y ≠ s2) :
    dumpAlloc (cfgOf U X s1 t1 s2 t2) y ⊆ I.graph.E y := by
  intro g hg
  rw [mem_dump] at hg
  obtain ⟨u, v, huv⟩ := ex_pair I.graph g
  rw [owner_eq' huv] at hg
  rcases ownU_mem _ u v g with h | h | h | h <;> rw [h] at hg
  · subst hg; exact Eij_subset_E I.graph _ v huv
  · subst hg; exact Eij_subset_E' I.graph u _ huv
  · exact absurd hg.symm hy1
  · exact absurd hg.symm hy2

theorem dump_DS2 :
    DS2 U X (dumpAlloc (cfgOf U X s1 t1 s2 t2)) {(s1, t1), (s2, t2)} := by
  have hG' := hG
  obtain ⟨hH, hsp1, hsp2, h12, h1t2, ht1s2, ht1t2⟩ := hG
  refine ⟨dump_alloc _, dump_complete _, ?_, d_rule1 hG', ?_, d_rule3 hG', d_rule4 hG', ?_,
    d_rule5 hG'⟩
  · intro st hst
    simp only [Finset.mem_insert, Finset.mem_singleton] at hst
    rcases hst with rfl | rfl
    · exact hsp1
    · exact hsp2
  · intro st hst
    simp only [Finset.mem_insert, Finset.mem_singleton] at hst
    rcases hst with rfl | rfl
    · obtain ⟨a1, a2, a3⟩ := d_rule2 hG' s1 t1 s2 (Or.inl ⟨rfl, rfl, rfl⟩)
      refine ⟨a1, a2, fun p hp h1 h2 hu => a3 p hp h1 h2 ?_ ?_⟩
      · exact hu (s1, t1) (by simp)
      · exact hu (s2, t2) (by simp)
    · obtain ⟨a1, a2, a3⟩ := d_rule2 hG' s2 t2 s1 (Or.inr ⟨rfl, rfl, rfl⟩)
      refine ⟨a1, a2, fun p hp h1 h2 hu => a3 p hp h1 h2 ?_ ?_⟩
      · exact hu (s1, t1) (by simp)
      · exact hu (s2, t2) (by simp)
  · intro g hg l hgl hl
    apply hg
    have : g ∈ X l := by rw [← d_rule5 hG' l hl]; exact hgl
    exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, this⟩

end

end EFXMultigraph.S5L57

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L57

open EFXMultigraph EFXMultigraph.S5H

variable {n m : ℕ} {I : MultigraphInstance n m}

lemma E_inter_E (Γ : Multigraph n m) {x y : Fin n} (hxy : x ≠ y) :
    Γ.E x ∩ Γ.E y ⊆ Γ.Eij x y := by
  intro g hg
  rw [Finset.mem_inter, mem_E, mem_E] at hg
  exact (mem_Eij Γ x y g).2 ((Sym2.mem_and_mem_iff hxy).1 hg)

theorem dump_EFX (hI : I.Cancelable) {U : UnitBundles I} {X : Alloc n m} {s1 t1 s2 t2 : Fin n}
    (hDP : DumpingProperties U X) (hG : Good U X s1 t1 s2 t2) :
    IsCompleteEFX I.v (dumpAlloc (cfgOf U X s1 t1 s2 t2)) := by
  have hd := dump_DS2 hG
  have h1 := part1 hI hDP hd
  have hR4 := hd.2.2.2.2.2.2.1
  set X' := dumpAlloc (cfgOf U X s1 t1 s2 t2) with hX'
  have hm1 : (s1, t1) ∈ ({(s1, t1), (s2, t2)} : Finset (Fin n × Fin n)) := by simp
  have hm2 : (s2, t2) ∈ ({(s1, t1), (s2, t2)} : Finset (Fin n × Fin n)) := by simp
  refine ⟨hd.1, hd.2.1, fun x y hxy => ?_⟩
  by_cases hy : IsResented U X y
  · exact part2 hI hDP hd y hy x hxy
  have noSE : ¬ Envies I.v X' x y → ¬ StronglyEnvies I.v X' x y := by
    intro hne ⟨g, hg, hlt⟩
    have := v_mono I x (Finset.erase_subset g (X' y))
    exact hne (lt_of_lt_of_le hlt this)
  by_cases hy1 : y = s1
  · subst hy1; exact noSE (part4a hI hDP hd _ hm1 x hxy)
  by_cases hy2 : y = s2
  · subst hy2; exact noSE (part4a hI hDP hd _ hm2 x hxy)
  by_cases hx1 : x = s1
  · subst hx1; exact part4b hI hDP hd _ hm1 y (Ne.symm hxy)
  by_cases hx2 : x = s2
  · subst hx2; exact part4b hI hDP hd _ hm2 y (Ne.symm hxy)
  apply noSE
  unfold Envies
  rw [not_lt]
  have hinc := d_incident hG y hy1 hy2
  have e1 : I.v x (X' y) ≤ I.v x (X' y ∩ I.graph.Eij x y) := by
    rw [I.supported x (X' y)]
    apply v_mono I x
    intro g hg
    rw [Finset.mem_inter] at hg ⊢
    exact ⟨hg.1, E_inter_E I.graph hxy (Finset.mem_inter.2 ⟨hg.2, hinc hg.1⟩)⟩
  have e2 := rule4_le U hR4 x y y
  have e3 : I.v x (U.a x y) ≤ I.v x (X x) := by
    by_contra hc; exact hy ⟨x, hxy, lt_of_not_ge hc⟩
  linarith [h1 x]

lemma DP_of_noU1 {U : UnitBundles I} {X : Alloc n m} (hH : IsHeightOne U X)
    (hno : ∀ i j, ¬ U1Applicable U X i j) : DumpingProperties U X := by
  refine ⟨hH, fun p q hpq => ⟨hH.1.2.2.2 p q hpq, ?_⟩⟩
  by_contra hc
  exact hno p q ⟨hH, hpq, hH.1.2.2.2 p q hpq, lt_of_not_ge hc⟩

end EFXMultigraph.S5L57

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L57

open EFXMultigraph EFXMultigraph.S5H

variable {n m : ℕ}

def qList2 (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun p => (p, X p)) ++
    (List.finRange n).flatMap (fun p => (List.finRange n).map (fun q => (p, a p q)))

lemma qList2_length (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (qList2 a X).length = n + n * n := by
  simp [qList2, List.length_flatMap, List.sum_replicate]

def Rw (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (p q : Fin n) : Prop :=
  p ≠ q ∧ w p (X p) < w p (a p q)

def SPw (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (s t : Fin n) : Prop :=
  s ≠ t ∧ ¬ (∃ y, Rw a X w y s) ∧ ¬ (∃ y, Rw a X w y t) ∧ (X s = a s t ∨ X s = b t s)

def GoodW (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (τ : Fin n × Fin n × Fin n × Fin n) : Prop :=
  SPw a b X w τ.1 τ.2.1 ∧ SPw a b X w τ.2.2.1 τ.2.2.2 ∧ τ.1 ≠ τ.2.2.1 ∧ τ.1 ≠ τ.2.2.2 ∧
    τ.2.1 ≠ τ.2.2.1 ∧ τ.2.1 ≠ τ.2.2.2

noncomputable def stage2F (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ) : Alloc n m :=
  if h : ∃ τ, GoodW a b X w τ then
    dumpAlloc ⟨Γ, a, X, Rw a X w, (Classical.choose h).1, (Classical.choose h).2.1,
      (Classical.choose h).2.2.1, (Classical.choose h).2.2.2⟩
  else X

def P2 : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Prop :=
  fun n m I U X => IsHeightOne U X ∧ (∀ i j, ¬ U1Applicable U X i j) ∧
    ∃ s₁ t₁ s₂ t₂ : Fin n, IsSupportPair U X s₁ t₁ ∧ IsSupportPair U X s₂ t₂ ∧
      s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂

lemma stage2_ok {I : MultigraphInstance n m} (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hP : P2 n m I U X) :
    IsCompleteEFX I.v
      (stage2F I.graph U.a U.b X (OracleProg.restrictTo (qList2 U.a X) I.v)) := by
  obtain ⟨hH, hno, s1, t1, s2, t2, hsp1, hsp2, d1, d2, d3, d4⟩ := hP
  set w := OracleProg.restrictTo (qList2 U.a X) I.v with hw
  have hR : Rw U.a X w = Resents U X := by
    funext p q
    have e1 : w p (X p) = I.v p (X p) :=
      OracleProg.restrictTo_of_mem (by simp [qList2])
    have e2 : w p (U.a p q) = I.v p (U.a p q) :=
      OracleProg.restrictTo_of_mem (by simp [qList2])
    simp only [Rw, Resents, e1, e2]
  have hSP : ∀ s t, SPw U.a U.b X w s t ↔ IsSupportPair U X s t := by
    intro s t; simp only [SPw, IsSupportPair, IsResented, hR]
  have hex : ∃ τ, GoodW U.a U.b X w τ :=
    ⟨(s1, t1, s2, t2), (hSP _ _).2 hsp1, (hSP _ _).2 hsp2, d1, d2, d3, d4⟩
  unfold stage2F
  rw [dif_pos hex]
  have hτ := Classical.choose_spec hex
  obtain ⟨h1, h2, e1, e2, e3, e4⟩ := hτ
  rw [hR]
  exact dump_EFX hI (DP_of_noU1 hH hno) ⟨hH, (hSP _ _).1 h1, (hSP _ _).1 h2, e1, e2, e3, e4⟩

lemma stage2 : PolyTimeEFXFrom P2 := by
  refine PolyTimeFrom.ofAsk (fun n m Γ a b X => qList2 a X)
    (fun n m Γ a b X w => stage2F Γ a b X w) (Polynomial.X + Polynomial.X ^ 2) ?_ ?_
  · intro n m Γ a b X
    rw [qList2_length]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
    nlinarith
  · intro n m I U X hI hP
    exact stage2_ok hI U X hP

noncomputable def AsetD (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

lemma AsetD_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i : Fin n) :
    AsetD I.graph U.a X i = Aset U X i := rfl

noncomputable def updD (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i j : Fin n) : Alloc n m :=
  Function.update (Function.update X j (b i j ∪ AsetD Γ a X j)) i (a i j)

lemma updD_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i j : Fin n) :
    updD I.graph U.a U.b X i j = updateU1 U X i j := rfl

noncomputable def qList1 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j =>
    [(i, X i), (i, a i j), (j, X j), (j, b j i ∪ AsetD Γ a X j)]))

lemma qList1_length (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (qList1 Γ a b X).length = n * (n * 4) := by
  simp [qList1, List.length_flatMap, List.sum_replicate]

def CondW (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (w : Fin n → Finset (Fin m) → ℝ) (ij : Fin n × Fin n) : Prop :=
  ij.1 ≠ ij.2 ∧ w ij.1 (X ij.1) < w ij.1 (a ij.1 ij.2) ∧ X ij.2 = a ij.2 ij.1 ∧
    w ij.2 (X ij.2) < w ij.2 (b ij.2 ij.1 ∪ AsetD Γ a X ij.2)

noncomputable def pick1 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ) : Option (Alloc n m) :=
  if h : ∃ ij, CondW Γ a b X w ij then
    some (updD Γ a b X (Classical.choose h).1 (Classical.choose h).2)
  else none

noncomputable def step1 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) : OracleProg n m (Option (Alloc n m)) :=
  OracleProg.bind (OracleProg.ask (qList1 Γ a b X)) (fun w => OracleProg.ret (pick1 Γ a b X w))

def TwoSP {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) : Prop :=
  ∃ s₁ t₁ s₂ t₂ : Fin n, IsSupportPair U X s₁ t₁ ∧ IsSupportPair U X s₂ t₂ ∧
    s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂

section

variable {I : MultigraphInstance n m}

lemma condW_iff (U : UnitBundles I) (X : Alloc n m) (hH : IsHeightOne U X) (i j : Fin n) :
    CondW I.graph U.a U.b X (OracleProg.restrictTo (qList1 I.graph U.a U.b X) I.v) (i, j) ↔
      U1Applicable U X i j := by
  have mem : ∀ (k : Fin n) (S : Finset (Fin m)), (k, S) ∈ [(i, X i), (i, U.a i j), (j, X j),
      (j, U.b j i ∪ AsetD I.graph U.a X j)] → (k, S) ∈ qList1 I.graph U.a U.b X := by
    intro k S h
    simp only [qList1, List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨i, j, h⟩
  have e1 := OracleProg.restrictTo_of_mem (v := I.v) (mem i (X i) (by simp))
  have e2 := OracleProg.restrictTo_of_mem (v := I.v) (mem i (U.a i j) (by simp))
  have e3 := OracleProg.restrictTo_of_mem (v := I.v) (mem j (X j) (by simp))
  have e4 := OracleProg.restrictTo_of_mem (v := I.v)
    (mem j (U.b j i ∪ AsetD I.graph U.a X j) (by simp))
  rw [AsetD_eq] at e4
  simp only [CondW, AsetD_eq, e1, e2, e3, e4, U1Applicable, Resents]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨hH, ⟨h1, h2⟩, h3, h4⟩
  · rintro ⟨-, ⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩

lemma twoSP_step (hI : I.Cancelable) (U : UnitBundles I) (X : Alloc n m) (i j : Fin n)
    (hA : U1Applicable U X i j) (h2 : TwoSP U X) : TwoSP U (updateU1 U X i j) := by
  obtain ⟨s1, t1, s2, t2, sp1, sp2, d1, d2, d3, d4⟩ := h2
  have hjr : IsResented U X j := ⟨i, hA.2.1⟩
  have keep : ∀ s t, IsSupportPair U X s t → s ≠ i → t ≠ i → IsSupportPair U (updateU1 U X i j) s t := by
    intro s t hsp hsi hti
    have hsj : s ≠ j := fun h => hsp.2.1 (h ▸ hjr)
    refine ⟨hsp.1, fun ⟨x, hx⟩ => hsp.2.1 ⟨x, S5L56.resents_sub hA hI hx⟩,
      fun ⟨x, hx⟩ => hsp.2.2.1 ⟨x, S5L56.resents_sub hA hI hx⟩, ?_⟩
    rw [S5L56.upd_o X hsi hsj]; exact hsp.2.2.2
  have new : IsSupportPair U (updateU1 U X i j) i j :=
    ⟨S5L56.hij hA, S5L56.not_res_i hA hI, S5L56.not_res_j hA hI, Or.inl (S5L56.upd_i X i j)⟩
  have hj : ∀ s t, IsSupportPair U X s t → s ≠ j ∧ t ≠ j := fun s t hsp =>
    ⟨fun h => hsp.2.1 (h ▸ hjr), fun h => hsp.2.2.1 (h ▸ hjr)⟩
  by_cases hi : i = s1 ∨ i = t1
  · have hi2 : s2 ≠ i ∧ t2 ≠ i := by
      rcases hi with rfl | rfl
      · exact ⟨Ne.symm d1, Ne.symm d2⟩
      · exact ⟨Ne.symm d3, Ne.symm d4⟩
    exact ⟨s2, t2, i, j, keep s2 t2 sp2 hi2.1 hi2.2, new, hi2.1, (hj s2 t2 sp2).1, hi2.2,
      (hj s2 t2 sp2).2⟩
  · have hi1 : s1 ≠ i ∧ t1 ≠ i := ⟨fun h => hi (Or.inl h.symm), fun h => hi (Or.inr h.symm)⟩
    exact ⟨s1, t1, i, j, keep s1 t1 sp1 hi1.1 hi1.2, new, hi1.1, (hj s1 t1 sp1).1, hi1.2,
      (hj s1 t1 sp1).2⟩

lemma mu_le (U : UnitBundles I) (X : Alloc n m) : S5L56.mu U X ≤ n * n := by
  unfold S5L56.mu
  refine le_trans (Finset.card_filter_le _ _) ?_
  simp

end

def P1 : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Prop :=
  fun n m I U X => IsHeightOne U X ∧ TwoSP U X

def Q1 : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Alloc n m → Prop :=
  fun n m I U _ Y => IsHeightOne U Y ∧ TwoSP U Y ∧ ∀ i j, ¬ U1Applicable U Y i j

lemma stage1 : PolyTimeFrom P1 Q1 := by
  refine ⟨fun n m Γ a b X => OracleProg.loop (step1 Γ a b) (n * n + 1) X,
    4 * (Polynomial.X + 1) ^ 4, fun n m I U X hI hP => ?_⟩
  have hstep : ∀ s, (IsHeightOne U s ∧ TwoSP U s) → ∀ s', (step1 I.graph U.a U.b s).eval I.v = some s' →
      U1Step U s s' ∧ (IsHeightOne U s' ∧ TwoSP U s') := by
    intro s hs s' hs'
    simp only [step1, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret, pick1] at hs'
    split_ifs at hs' with h
    · cases hs'
      have hc := Classical.choose_spec h
      have hA : U1Applicable U s (Classical.choose h).1 (Classical.choose h).2 :=
        (condW_iff U s hs.1 _ _).1 hc
      rw [updD_eq]
      exact ⟨⟨_, _, hA, rfl⟩, S5L56.heightOne hA hI, twoSP_step hI U s _ _ hA hs.2⟩
  have hdone : ∀ s, (IsHeightOne U s ∧ TwoSP U s) → (step1 I.graph U.a U.b s).eval I.v = none →
      ∀ i j, ¬ U1Applicable U s i j := by
    intro s hs hs' i j hA
    simp only [step1, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret, pick1] at hs'
    split_ifs at hs' with h
    exact h ⟨(i, j), (condW_iff U s hs.1 i j).2 hA⟩
  have hcost : ∀ s, (IsHeightOne U s ∧ TwoSP U s) →
      (step1 I.graph U.a U.b s).queries I.v ≤ n * (n * 4) := by
    intro s _
    simp [step1, qList1_length]
  have hchain : ∀ (f : ℕ → Alloc n m) (len : ℕ), f 0 = X →
      (∀ i < len, U1Step U (f i) (f (i + 1))) → len < n * n + 1 := by
    intro f len _ hf
    have key : ∀ k ≤ len, S5L56.mu U (f k) + k ≤ S5L56.mu U (f 0) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have := S5L56.mu_lt hI (hf k (by omega))
        have := ih (by omega)
        omega
    have := key len le_rfl
    have := mu_le U (f 0)
    omega
  obtain ⟨hInv, hDone, -, hq⟩ := OracleProg.loop_spec I.v (step1 I.graph U.a U.b)
    (fun s => IsHeightOne U s ∧ TwoSP U s) (fun s => ∀ i j, ¬ U1Applicable U s i j) (U1Step U)
    (n * (n * 4)) hstep hdone hcost (n * n + 1) X hP hchain
  refine ⟨⟨hInv.1, hInv.2, hDone⟩, le_trans hq ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  have h1 : n * n + 1 ≤ (n + m + 1) ^ 2 := by
    have : (n + m + 1) ^ 2 = n * n + 1 + (m * m + 2 * n * m + 2 * n + 2 * m) := by ring
    rw [this]; exact Nat.le_add_right _ _
  have h2 : n * (n * 4) ≤ 4 * (n + m + 1) ^ 2 := by
    have : 4 * (n + m + 1) ^ 2 = n * (n * 4) + 4 * (m * m + 2 * n * m + 2 * n + 2 * m + 1) := by
      ring
    rw [this]; exact Nat.le_add_right _ _
  calc (n * n + 1) * (n * (n * 4)) ≤ (n + m + 1) ^ 2 * (4 * (n + m + 1) ^ 2) :=
        Nat.mul_le_mul h1 h2
    _ = 4 * (n + m + 1) ^ 4 := by ring

theorem lemma57 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s₁ t₁ s₂ t₂ : Fin n, IsSupportPair U X s₁ t₁ ∧ IsSupportPair U X s₂ t₂ ∧
        s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂ := by
  have h := PolyTimeEFXFrom.comp stage1 stage2 (fun n m I U X Y _ _ hQ =>
    ⟨hQ.1, hQ.2.2, hQ.2.1⟩)
  exact PolyTimeEFXFrom.mono h (fun n m I U X _ hP => hP)

end EFXMultigraph.S5L57

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s₁ t₁ s₂ t₂ : Fin n, IsSupportPair U X s₁ t₁ ∧ IsSupportPair U X s₂ t₂ ∧
        s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂ :=
  EFXMultigraph.S5L57.lemma57
