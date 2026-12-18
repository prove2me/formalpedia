-- Prove2me | solution 1 for EFXMultigraph.caseD_E10_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:27:08.494488+00:00
-- url     : https://prove2.me/submissions/2865d419-ec97-44b7-a0ef-0a1593669231

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical

namespace EFXMultigraph.PKG_EE

open EFXMultigraph

variable {n m : ℕ}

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


/-! ## The final allocation `X''` of Lemma E.10, defined good by good -/

/-- Who receives a good `g` of `E_{x,y}` in the dumping phase of Lemma E.10. Here `p` is the root,
`v = q_d`, `q = q_k`, `q1 = q_1`; every other agent `u` is non-resented. -/
noncomputable def ownXY (a : Fin n → Fin n → Finset (Fin m)) (p v q q1 x y : Fin n) (g : Fin m) :
    Fin n :=
  if (x = p ∧ y = v) ∨ (x = v ∧ y = p) then (if g ∈ a p v then p else v)
  else if (x = p ∧ y = q) ∨ (x = q ∧ y = p) then (if g ∈ a q p then q else v)
  else if (x = v ∧ y = q) ∨ (x = q ∧ y = v) then (if g ∈ a v q then v else q1)
  else if x = p then (if g ∈ a y p then y else v)
  else if y = p then (if g ∈ a x p then x else v)
  else if x = q then (if g ∈ a y q then y else v)
  else if y = q then (if g ∈ a x q then x else v)
  else if x = v then (if g ∈ a v y then v else y)
  else if y = v then (if g ∈ a v x then v else x)
  else (if g ∈ a (min x y) (max x y) then min x y else max x y)

/-- The owner of the good `g`. -/
noncomputable def owner (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (p v q q1 : Fin n) (g : Fin m) : Fin n :=
  ownXY a p v q q1 (Γ.ends g).out.1 (Γ.ends g).out.2 g

/-- The allocation `X''`: agent `x` receives the goods it owns. -/
noncomputable def alloc (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (p v q q1 : Fin n) : Alloc n m :=
  fun x => Finset.univ.filter fun g => owner Γ a p v q q1 g = x

lemma mem_alloc {Γ : Multigraph n m} {a : Fin n → Fin n → Finset (Fin m)} {p v q q1 x : Fin n}
    {g : Fin m} : g ∈ alloc Γ a p v q q1 x ↔ owner Γ a p v q q1 g = x := by
  simp [alloc]

lemma alloc_isAllocation (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (p v q q1 : Fin n) : IsAllocation (alloc Γ a p v q q1) := by
  intro x y hxy
  rw [Finset.disjoint_left]
  intro g h1 h2
  rw [mem_alloc] at h1 h2
  exact hxy (h1.symm.trans h2)

lemma alloc_complete (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (p v q q1 : Fin n) : IsComplete (alloc Γ a p v q q1) := by
  ext g
  simp [allocated, mem_alloc]

lemma ownXY_spec (a : Fin n → Fin n → Finset (Fin m)) (p v q q1 : Fin n)
    (hpv : p ≠ v) (hpq : p ≠ q) (hvq : v ≠ q) (x y : Fin n) (hxy : x ≠ y) (g : Fin m) :
    let o := ownXY a p v q q1 x y g
    (s(x, y) = s(p, v) ∧ ((o = p ∧ g ∈ a p v) ∨ (o = v ∧ g ∉ a p v))) ∨
    (s(x, y) = s(p, q) ∧ ((o = q ∧ g ∈ a q p) ∨ (o = v ∧ g ∉ a q p))) ∨
    (s(x, y) = s(v, q) ∧ ((o = v ∧ g ∈ a v q) ∨ (o = q1 ∧ g ∉ a v q))) ∨
    (∃ u, (u ≠ p ∧ u ≠ v ∧ u ≠ q) ∧ s(x, y) = s(p, u) ∧
      ((o = u ∧ g ∈ a u p) ∨ (o = v ∧ g ∉ a u p))) ∨
    (∃ u, (u ≠ p ∧ u ≠ v ∧ u ≠ q) ∧ s(x, y) = s(q, u) ∧
      ((o = u ∧ g ∈ a u q) ∨ (o = v ∧ g ∉ a u q))) ∨
    (∃ u, (u ≠ p ∧ u ≠ v ∧ u ≠ q) ∧ s(x, y) = s(v, u) ∧
      ((o = v ∧ g ∈ a v u) ∨ (o = u ∧ g ∉ a v u))) ∨
    (∃ u w, (u ≠ p ∧ u ≠ v ∧ u ≠ q) ∧ (w ≠ p ∧ w ≠ v ∧ w ≠ q) ∧ u < w ∧ s(x, y) = s(u, w) ∧
      ((o = u ∧ g ∈ a u w) ∨ (o = w ∧ g ∉ a u w))) := by
  intro o
  have ho : o = ownXY a p v q q1 x y g := rfl
  unfold ownXY at ho
  by_cases c1 : (x = p ∧ y = v) ∨ (x = v ∧ y = p)
  · rw [if_pos c1] at ho
    left
    refine ⟨?_, ?_⟩
    · rcases c1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · by_cases hg : g ∈ a p v
      · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
      · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c1] at ho
  by_cases c2 : (x = p ∧ y = q) ∨ (x = q ∧ y = p)
  · rw [if_pos c2] at ho
    right; left
    refine ⟨?_, ?_⟩
    · rcases c2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · by_cases hg : g ∈ a q p
      · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
      · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c2] at ho
  by_cases c3 : (x = v ∧ y = q) ∨ (x = q ∧ y = v)
  · rw [if_pos c3] at ho
    right; right; left
    refine ⟨?_, ?_⟩
    · rcases c3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    · by_cases hg : g ∈ a v q
      · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
      · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c3] at ho
  by_cases c4 : x = p
  · rw [if_pos c4] at ho
    subst c4
    right; right; right; left
    refine ⟨y, ⟨fun h => hxy h.symm, fun h => c1 (Or.inl ⟨rfl, h⟩), fun h => c2 (Or.inl ⟨rfl, h⟩)⟩,
      rfl, ?_⟩
    by_cases hg : g ∈ a y x
    · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
    · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c4] at ho
  by_cases c5 : y = p
  · rw [if_pos c5] at ho
    subst c5
    right; right; right; left
    refine ⟨x, ⟨c4, fun h => c1 (Or.inr ⟨h, rfl⟩), fun h => c2 (Or.inr ⟨h, rfl⟩)⟩,
      Sym2.eq_swap, ?_⟩
    by_cases hg : g ∈ a x y
    · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
    · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c5] at ho
  by_cases c6 : x = q
  · rw [if_pos c6] at ho
    subst c6
    right; right; right; right; left
    refine ⟨y, ⟨c5, fun h => c3 (Or.inr ⟨rfl, h⟩), fun h => hxy h.symm⟩, rfl, ?_⟩
    by_cases hg : g ∈ a y x
    · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
    · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c6] at ho
  by_cases c7 : y = q
  · rw [if_pos c7] at ho
    subst c7
    right; right; right; right; left
    refine ⟨x, ⟨c4, fun h => c3 (Or.inl ⟨h, rfl⟩), c6⟩, Sym2.eq_swap, ?_⟩
    by_cases hg : g ∈ a x y
    · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
    · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c7] at ho
  by_cases c8 : x = v
  · rw [if_pos c8] at ho
    subst c8
    right; right; right; right; right; left
    refine ⟨y, ⟨c5, fun h => hxy h.symm, c7⟩, rfl, ?_⟩
    by_cases hg : g ∈ a x y
    · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
    · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c8] at ho
  by_cases c9 : y = v
  · rw [if_pos c9] at ho
    subst c9
    right; right; right; right; right; left
    refine ⟨x, ⟨c4, c8, c6⟩, Sym2.eq_swap, ?_⟩
    by_cases hg : g ∈ a y x
    · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
    · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩
  rw [if_neg c9] at ho
  right; right; right; right; right; right
  refine ⟨min x y, max x y, ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total x y with h | h
    · rw [min_eq_left h]; exact ⟨c4, c8, c6⟩
    · rw [min_eq_right h]; exact ⟨c5, c9, c7⟩
  · rcases le_total x y with h | h
    · rw [max_eq_right h]; exact ⟨c5, c9, c7⟩
    · rw [max_eq_left h]; exact ⟨c4, c8, c6⟩
  · rcases lt_or_gt_of_ne hxy with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  · rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact Sym2.eq_swap
  · by_cases hg : g ∈ a (min x y) (max x y)
    · rw [if_pos hg] at ho; exact Or.inl ⟨ho, hg⟩
    · rw [if_neg hg] at ho; exact Or.inr ⟨ho, hg⟩

section Spec

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma mem_b_of {x y : Fin n} {g : Fin m} (he : I.graph.ends g = s(x, y)) (hna : g ∉ U.a x y) :
    g ∈ U.b x y := by
  rw [← E_sdiff_a U x y, Finset.mem_sdiff, mem_Eij]; exact ⟨he, hna⟩

lemma ends_of_a {x y : Fin n} {g : Fin m} (h : g ∈ U.a x y) : I.graph.ends g = s(x, y) :=
  (mem_Eij _ _ _ _).1 (a_sub U x y h)

lemma ends_of_b {x y : Fin n} {g : Fin m} (h : g ∈ U.b x y) : I.graph.ends g = s(x, y) :=
  (mem_Eij _ _ _ _).1 (b_sub U x y h)

/-- The owner of every good, by the type of its edge. -/
lemma owner_spec (p v q q1 : Fin n) (hpv : p ≠ v) (hpq : p ≠ q) (hvq : v ≠ q) (g : Fin m) :
    let o := owner I.graph U.a p v q q1 g
    let e := I.graph.ends g
    (e = s(p, v) ∧ ((o = p ∧ g ∈ U.a p v) ∨ (o = v ∧ g ∈ U.b p v))) ∨
    (e = s(p, q) ∧ ((o = q ∧ g ∈ U.a q p) ∨ (o = v ∧ g ∈ U.b q p))) ∨
    (e = s(v, q) ∧ ((o = v ∧ g ∈ U.a v q) ∨ (o = q1 ∧ g ∈ U.b v q))) ∨
    (∃ u, (u ≠ p ∧ u ≠ v ∧ u ≠ q) ∧ e = s(p, u) ∧
      ((o = u ∧ g ∈ U.a u p) ∨ (o = v ∧ g ∈ U.b u p))) ∨
    (∃ u, (u ≠ p ∧ u ≠ v ∧ u ≠ q) ∧ e = s(q, u) ∧
      ((o = u ∧ g ∈ U.a u q) ∨ (o = v ∧ g ∈ U.b u q))) ∨
    (∃ u, (u ≠ p ∧ u ≠ v ∧ u ≠ q) ∧ e = s(v, u) ∧
      ((o = v ∧ g ∈ U.a v u) ∨ (o = u ∧ g ∈ U.b v u))) ∨
    (∃ u w, (u ≠ p ∧ u ≠ v ∧ u ≠ q) ∧ (w ≠ p ∧ w ≠ v ∧ w ≠ q) ∧ u < w ∧ e = s(u, w) ∧
      ((o = u ∧ g ∈ U.a u w) ∨ (o = w ∧ g ∈ U.b u w))) := by
  intro o e
  have h0 : s((I.graph.ends g).out.1, (I.graph.ends g).out.2) = I.graph.ends g := Quot.out_eq _
  have hne : (I.graph.ends g).out.1 ≠ (I.graph.ends g).out.2 := by
    intro h
    apply I.graph.loopless g
    rw [← h0, h]
    exact Sym2.mk_isDiag_iff.2 rfl
  have hs := ownXY_spec U.a p v q q1 hpv hpq hvq _ _ hne g
  simp only [h0] at hs
  have hoe : o = ownXY U.a p v q q1 (I.graph.ends g).out.1 (I.graph.ends g).out.2 g := rfl
  rw [← hoe] at hs
  have he : e = I.graph.ends g := rfl
  rw [← he] at hs
  rcases hs with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨u, hu, h1, h2 | h2⟩ |
    ⟨u, hu, h1, h2 | h2⟩ | ⟨u, hu, h1, h2 | h2⟩ | ⟨u, w, hu, hw, huw, h1, h2 | h2⟩
  · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inl ⟨h1, Or.inr ⟨h2.1, mem_b_of U h1 h2.2⟩⟩
  · exact Or.inr (Or.inl ⟨h1, Or.inl h2⟩)
  · exact Or.inr (Or.inl ⟨h1, Or.inr ⟨h2.1, mem_b_of U (h1.trans Sym2.eq_swap) h2.2⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, Or.inl h2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, Or.inr ⟨h2.1, mem_b_of U h1 h2.2⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, h1, Or.inl h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, h1, Or.inr ⟨h2.1,
      mem_b_of U (h1.trans Sym2.eq_swap) h2.2⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, h1, Or.inl h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, h1, Or.inr ⟨h2.1,
      mem_b_of U (h1.trans Sym2.eq_swap) h2.2⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, h1, Or.inl h2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, h1, Or.inr ⟨h2.1,
      mem_b_of U h1 h2.2⟩⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, w, hu, hw, huw, h1, Or.inl h2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, w, hu, hw, huw, h1, Or.inr ⟨h2.1,
      mem_b_of U h1 h2.2⟩⟩)))))

end Spec

/-! ## Membership facts about `X''` -/

section Views

lemma ab_disj {I : MultigraphInstance n m} (U : UnitBundles I) {x y : Fin n} {g : Fin m}
    (h1 : g ∈ U.a x y) (h2 : g ∈ U.b x y) : False :=
  Finset.disjoint_left.1 (U.disjoint x y) h1 h2

variable {I : MultigraphInstance n m} (U : UnitBundles I) (p v q q1 : Fin n)
  (hpv : p ≠ v) (hpq : p ≠ q) (hvq : v ≠ q) (h1p : q1 ≠ p) (h1v : q1 ≠ v) (h1q : q1 ≠ q)
include hpv hpq hvq h1p h1v h1q


lemma Yp_sub : alloc I.graph U.a p v q q1 p ⊆ U.a p v := by
  intro g hg
  rw [mem_alloc] at hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨u, w, hu, hw, huw, h1, h2⟩ <;>
  grind

lemma apv_sub_Yp : U.a p v ⊆ alloc I.graph U.a p v q q1 p := by
  intro g hg
  rw [mem_alloc]
  have hE := ends_of_a U hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨u, hu, h1, h2⟩ | ⟨u, w, hu, hw, huw, h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yq_sub : alloc I.graph U.a p v q q1 q ⊆ U.a q p := by
  intro g hg
  rw [mem_alloc] at hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  grind

lemma aqp_sub_Yq : U.a q p ⊆ alloc I.graph U.a p v q q1 q := by
  intro g hg
  rw [mem_alloc]
  have hE := ends_of_a U hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma bpv_sub_Yv : U.b p v ⊆ alloc I.graph U.a p v q q1 v := by
  intro g hg
  rw [mem_alloc]
  have hE := ends_of_b U hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma avq_sub_Yv : U.a v q ⊆ alloc I.graph U.a p v q q1 v := by
  intro g hg
  rw [mem_alloc]
  have hE := ends_of_a U hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma avu_sub_Yv {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) : U.a v u ⊆ alloc I.graph U.a p v q q1 v := by
  intro g hg
  rw [mem_alloc]
  have hE := ends_of_a U hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma aup_sub_Yu {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) : U.a u p ⊆ alloc I.graph U.a p v q q1 u := by
  intro g hg
  rw [mem_alloc]
  have hE := ends_of_a U hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma auq_sub_Yu {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) : U.a u q ⊆ alloc I.graph U.a p v q q1 u := by
  intro g hg
  rw [mem_alloc]
  have hE := ends_of_a U hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma bvu_sub_Yu {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) : U.b v u ⊆ alloc I.graph U.a p v q q1 u := by
  intro g hg
  rw [mem_alloc]
  have hE := ends_of_b U hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yv_Epv : alloc I.graph U.a p v q q1 v ∩ I.graph.Eij p v ⊆ U.b p v := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yv_Epw {w : Fin n} (hwp : w ≠ p) (hwv : w ≠ v) : alloc I.graph U.a p v q q1 v ∩ I.graph.Eij p w ⊆ U.b w p := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yu_Ep {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) : alloc I.graph U.a p v q q1 u ∩ I.graph.E p ⊆ U.a u p := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_E] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [h1, Sym2.mem_iff] at hE <;> grind [ab_disj]

lemma Yv_Eqp : alloc I.graph U.a p v q q1 v ∩ I.graph.Eij q p ⊆ U.b q p := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yv_Eqv : alloc I.graph U.a p v q q1 v ∩ I.graph.Eij q v ⊆ U.a v q := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yv_Eqw {w : Fin n} (hwp : w ≠ p) (hwv : w ≠ v) (hwq : w ≠ q) : alloc I.graph U.a p v q q1 v ∩ I.graph.Eij q w ⊆ U.b w q := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yq1_Eqv : alloc I.graph U.a p v q q1 q1 ∩ I.graph.Eij q v ⊆ U.b v q := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yq1_Eqq1 : alloc I.graph U.a p v q q1 q1 ∩ I.graph.Eij q q1 ⊆ U.a q1 q := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yq1_Eqw {w : Fin n} (hwv : w ≠ v) (hw1 : w ≠ q1) : alloc I.graph U.a p v q q1 q1 ∩ I.graph.Eij q w ⊆ ∅ := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yu_Eq {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) (hu1 : u ≠ q1) : alloc I.graph U.a p v q q1 u ∩ I.graph.E q ⊆ U.a u q := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_E] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [h1, Sym2.mem_iff] at hE <;> grind [ab_disj]

lemma Yu_Evu {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) : alloc I.graph U.a p v q q1 u ∩ I.graph.Eij v u ⊆ U.b v u := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yu_Evq {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) : alloc I.graph U.a p v q q1 u ∩ I.graph.Eij v q ⊆ U.b v q := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yu_Evw {u w : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) (hwu : w ≠ u) (hwq : w ≠ q) : alloc I.graph U.a p v q q1 u ∩ I.graph.Eij v w ⊆ ∅ := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_Eij] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [hE, Sym2.eq_iff] at h1 <;> grind [ab_disj]

lemma Yv_Eu {u : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) : alloc I.graph U.a p v q q1 v ∩ I.graph.E u ⊆ U.a v u ∪ U.b u p ∪ U.b u q := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_E] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [h1, Sym2.mem_iff] at hE <;> grind [ab_disj]

lemma Yu'_Eu_lt {u u2 : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) (h2p : u2 ≠ p) (h2v : u2 ≠ v) (h2q : u2 ≠ q) (hlt : u2 < u) : alloc I.graph U.a p v q q1 u2 ∩ I.graph.E u ⊆ U.a u2 u := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_E] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [h1, Sym2.mem_iff] at hE <;> grind [ab_disj]

lemma Yu'_Eu_gt {u u2 : Fin n} (hup : u ≠ p) (huv : u ≠ v) (huq : u ≠ q) (h2p : u2 ≠ p) (h2v : u2 ≠ v) (h2q : u2 ≠ q) (hlt : u < u2) : alloc I.graph U.a p v q q1 u2 ∩ I.graph.E u ⊆ U.b u u2 := by
  intro g hg
  rw [Finset.mem_inter, mem_alloc, mem_E] at hg
  obtain ⟨hg, hE⟩ := hg
  rcases owner_spec U p v q q1 hpv hpq hvq g with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', hu', h1, h2⟩ | ⟨u', w', hu', hw', huw', h1, h2⟩ <;>
  rw [h1, Sym2.mem_iff] at hE <;> grind [ab_disj]

end Views

/-! ## Pieces of `A_i(X)` -/

section Pieces

variable {I : MultigraphInstance n m} (U : UnitBundles I) {X : Alloc n m}

lemma disj_of_sub {A B : Finset (Fin m)} {x y z w : Fin n} (hA : A ⊆ I.graph.Eij x y)
    (hB : B ⊆ I.graph.Eij z w) (h : s(x, y) ≠ s(z, w)) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  exact h (Eij_inter_eq I.graph (hA h1) (hB h2))

lemma inter_eq_empty_of_sub {A : Finset (Fin m)} {x y z w : Fin n} (hA : A ⊆ I.graph.Eij x y)
    (h : s(x, y) ≠ s(z, w)) : A ∩ I.graph.Eij z w = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (disj_of_sub hA (Finset.Subset.refl _) h)

lemma a_sub_Aset {i w : Fin n} (hwi : w ≠ i) (h1 : X i ∩ I.graph.Eij i w = ∅)
    (h2 : X w ∩ I.graph.Eij i w = ∅) : U.a i w ⊆ Aset U X i := by
  have hA := Aset_inter_empty U hwi h1 h2
  intro g hg
  have : g ∈ Aset U X i ∩ I.graph.Eij i w := by rw [hA]; exact hg
  exact (Finset.mem_inter.1 this).1

lemma piece_empty (hU : IsUnitary U X) {i w : Fin n} (hwi : w ≠ i)
    (h1 : X i ∩ I.graph.Eij i w = ∅) :
    ∃ W, W ⊆ I.graph.Eij i w ∧ W ⊆ Aset U X i ∧ I.v i (U.b w i) ≤ I.v i W := by
  by_cases h2 : X w ∩ I.graph.Eij i w = ∅
  · exact ⟨U.a i w, a_sub U i w, a_sub_Aset U hwi h1 h2, (le_a_ij U i w).2.1⟩
  · have hne : (X w ∩ I.graph.Eij i w).Nonempty := Finset.nonempty_iff_ne_empty.2 h2
    have hA := Aset_inter_nonempty U hwi h1 hne
    refine ⟨I.graph.Eij i w \ X w, Finset.sdiff_subset, ?_, ?_⟩
    · intro g hg
      have : g ∈ Aset U X i ∩ I.graph.Eij i w := by rw [hA]; exact hg
      exact (Finset.mem_inter.1 this).1
    · rcases (hU w).1 i hwi.symm with h | h | h
      · have h' : X w ∩ I.graph.Eij w i = U.a w i := h
        apply I.mono
        intro g hg
        refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
        · rw [Eij_comm]; exact b_sub U w i hg
        · intro hgX
          have : g ∈ X w ∩ I.graph.Eij w i := Finset.mem_inter.2 ⟨hgX, b_sub U w i hg⟩
          rw [h'] at this
          exact ab_disj U this hg
      · have h' : X w ∩ I.graph.Eij w i = U.b i w := h
        refine le_trans (le_a_ij U i w).2.1 (I.mono _ _ _ ?_)
        intro g hg
        refine Finset.mem_sdiff.2 ⟨a_sub U i w hg, ?_⟩
        intro hgX
        have : g ∈ X w ∩ I.graph.Eij w i :=
          Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact a_sub U i w hg⟩
        rw [h'] at this
        exact ab_disj U hg this
      · have h' : X w ∩ I.graph.Eij w i = ∅ := h
        rw [Eij_comm] at h'
        exact absurd h' h2

lemma piece_gen (hU : IsUnitary U X) {i w : Fin n} (hwi : w ≠ i) :
    ∃ W, W ⊆ I.graph.Eij i w ∧ W ⊆ Aset U X i ∪ X i ∧ I.v i (U.b w i) ≤ I.v i W := by
  rcases (hU i).1 w hwi with h | h | h
  · exact ⟨U.a i w, a_sub U i w, (sub_of_holds h).trans Finset.subset_union_right,
      (le_a_ij U i w).2.1⟩
  · refine ⟨U.b w i, ?_, (sub_of_holds h).trans Finset.subset_union_right, le_refl _⟩
    rw [Eij_comm]; exact b_sub U w i
  · obtain ⟨W, h1, h2, h3⟩ := piece_empty U hU hwi h
    exact ⟨W, h1, h2.trans Finset.subset_union_left, h3⟩

end Pieces

/-! ## The core: `X''` is a complete EFX allocation -/

section Core

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma noSE_of_le {Y : Alloc n m} {i j : Fin n} (h : I.v i (Y j) ≤ I.v i (Y i)) :
    ¬ StronglyEnvies I.v Y i j := by
  rintro ⟨g, -, hlt⟩
  have := I.mono i _ _ (Finset.erase_subset g (Y j))
  linarith

lemma le_of_inter_E {S T : Finset (Fin m)} {i : Fin n} (h : S ∩ I.graph.E i ⊆ T) :
    I.v i S ≤ I.v i T := by
  rw [v_inter_E I i S]; exact I.mono i _ _ h

lemma inter_E_empty {S : Finset (Fin m)} {x y i : Fin n} (hS : S ⊆ I.graph.Eij x y)
    (hix : i ≠ x) (hiy : i ≠ y) : S ∩ I.graph.E i ⊆ ∅ := by
  intro g hg
  rw [Finset.mem_inter] at hg
  exact absurd (hS hg.1) (Finset.disjoint_left.1 (E_disj_Eij I.graph hix hiy) hg.2)

lemma Eij_self_le {i : Fin n} (S T : Finset (Fin m)) :
    I.v i (S ∩ I.graph.Eij i i) ≤ I.v i (T ∩ I.graph.Eij i i) := by
  rw [Eij_self]; simp

theorem core (hI : I.Cancelable) (X : Alloc n m) (p v q q1 : Fin n)
    (hpv : p ≠ v) (hpq : p ≠ q) (hvq : v ≠ q) (h1p : q1 ≠ p) (h1v : q1 ≠ v) (h1q : q1 ≠ q)
    (hO : IsOrientation I.graph X) (hU : IsUnitary U X)
    (hXq1 : X q1 = U.a q1 p) (hXv : X v = U.a v p) (hXq : X q = U.a q p)
    (hXO : ∀ u, u ≠ p → u ≠ v → u ≠ q → X u = U.a u p ∨ X u = U.a u q)
    (hB : I.v p (Aset U X p ∪ X p) < I.v p (U.a p v))
    (hqfav : ∀ u, u ≠ q → I.v q (U.a q u) ≤ I.v q (U.a q p))
    (hpfav : ∀ u, u ≠ p → u ≠ v → u ≠ q → I.v p (U.a p u) ≤ I.v p (U.a p v))
    (hE1q : I.v q (U.b p q ∪ Aset U X q) ≤ I.v q (U.a q p))
    (hHV : ∀ u, u ≠ p → u ≠ v → u ≠ q →
      I.v u (U.a v u ∪ U.b u p ∪ U.b u q) ≤ I.v u (U.a u p ∪ U.a u q ∪ U.b v u)) :
    IsCompleteEFX I.v (alloc I.graph U.a p v q q1) := by
  set Y := alloc I.graph U.a p v q q1 with hYdef
  refine ⟨alloc_isAllocation _ _ _ _ _ _, alloc_complete _ _ _ _ _ _, ?_⟩
  have hXp : I.v p (X p) < I.v p (U.a p v) :=
    lt_of_le_of_lt (I.mono p _ _ Finset.subset_union_right) hB
  have hYp : I.v p (U.a p v) ≤ I.v p (Y p) :=
    I.mono p _ _ (apv_sub_Yp U p v q q1 hpv hpq hvq h1p h1v h1q)
  have hYq : I.v q (U.a q p) ≤ I.v q (Y q) :=
    I.mono q _ _ (aqp_sub_Yq U p v q q1 hpv hpq hvq h1p h1v h1q)
  have hYpsub := Yp_sub U p v q q1 hpv hpq hvq h1p h1v h1q
  have hYqsub := Yq_sub U p v q q1 hpv hpq hvq h1p h1v h1q
  -- `a_{q,v}` and `a_{q,u}` (`u` non-resented by `q`'s side) lie in `A_q(X)`
  have hXq_E : ∀ w, w ≠ p → X q ∩ I.graph.Eij q w = ∅ := by
    intro w hw
    rw [hXq]; apply inter_eq_empty_of_sub (a_sub U q p)
    rw [Ne, Sym2.eq_iff]; grind
  have haqv : U.a q v ⊆ Aset U X q := by
    apply a_sub_Aset U hvq (hXq_E v hpv.symm)
    rw [hXv]; apply inter_eq_empty_of_sub (a_sub U v p)
    rw [Ne, Sym2.eq_iff]; grind
  intro i j hij
  by_cases hip : i = p
  · rw [hip] at hij ⊢
    by_cases hjv : j = v
    · rw [hjv]
      apply noSE_of_le
      refine le_trans ?_ (le_trans hB.le hYp)
      apply comp_le I hI p
      intro w
      by_cases hwp : w = p
      · rw [hwp]; exact Eij_self_le _ _
      obtain ⟨W, hWE, hWZ, hWv⟩ := piece_gen U hU hwp
      have hWsub : W ⊆ (Aset U X p ∪ X p) ∩ I.graph.Eij p w :=
        Finset.subset_inter hWZ hWE
      refine le_trans ?_ (le_trans hWv (I.mono _ _ _ hWsub))
      by_cases hwv : w = v
      · rw [hwv]
        rw [hwv] at hWv
        exact le_trans (I.mono _ _ _ (Yv_Epv U p v q q1 hpv hpq hvq h1p h1v h1q))
          (b_le_ji U p v).2
      · exact I.mono _ _ _ (Yv_Epw U p v q q1 hpv hpq hvq h1p h1v h1q hwp hwv)
    by_cases hjq : j = q
    · rw [hjq]
      rintro ⟨g, hg, hlt⟩
      have hga := hYqsub hg
      have h1 : I.v p ((Y q).erase g) ≤ I.v p ((U.a q p).erase g) :=
        I.mono _ _ _ (Finset.erase_subset_erase g hYqsub)
      have h2 : I.v p ((U.a q p).erase g) ≤ I.v p (U.b q p) := by
        by_contra hc
        push Not at hc
        exact (U.feasible q p).2 ⟨g, hga, hc⟩
      have h3 := b_le_X hO hU q p
      linarith
    apply noSE_of_le
    have hjp : j ≠ p := fun h => hij (h.symm)
    calc I.v p (Y j) ≤ I.v p (U.a j p) :=
          le_of_inter_E (Yu_Ep U p v q q1 hpv hpq hvq h1p h1v h1q hjp hjv hjq)
      _ ≤ I.v p (U.a p j) := (le_a_ij U p j).1
      _ ≤ I.v p (U.a p v) := hpfav j hjp hjv hjq
      _ ≤ I.v p (Y p) := hYp
  by_cases hiv : i = v
  · rw [hiv] at hij ⊢
    by_cases hjp : j = p
    · rw [hjp]
      rintro ⟨g, hg, hlt⟩
      have hga := hYpsub hg
      have h1 : I.v v ((Y p).erase g) ≤ I.v v ((U.a p v).erase g) :=
        I.mono _ _ _ (Finset.erase_subset_erase g hYpsub)
      have h2 : I.v v ((U.a p v).erase g) ≤ I.v v (U.b p v) := by
        by_contra hc
        push Not at hc
        exact (U.feasible p v).2 ⟨g, hga, hc⟩
      have h3 : I.v v (U.b p v) ≤ I.v v (Y v) :=
        I.mono _ _ _ (bpv_sub_Yv U p v q q1 hpv hpq hvq h1p h1v h1q)
      linarith
    apply noSE_of_le
    by_cases hjq : j = q
    · rw [hjq]
      refine le_trans (le_of_inter_E (subset_trans ?_ (inter_E_empty (a_sub U q p) hvq hpv.symm)))
        (I.mono _ _ _ (Finset.empty_subset _))
      exact Finset.inter_subset_inter_right hYqsub
    have hjv : j ≠ v := fun h => hij h.symm
    apply comp_le I hI v
    intro w
    by_cases hwu : w = j
    · rw [hwu]
      refine le_trans (I.mono _ _ _ (Yu_Evu U p v q q1 hpv hpq hvq h1p h1v h1q hjp hjv hjq))
        (le_trans (U.a_ge_b v j) (I.mono _ _ _ (Finset.subset_inter ?_ (a_sub U v j))))
      exact avu_sub_Yv U p v q q1 hpv hpq hvq h1p h1v h1q hjp hjv hjq
    by_cases hwq : w = q
    · rw [hwq]
      refine le_trans (I.mono _ _ _ (Yu_Evq U p v q q1 hpv hpq hvq h1p h1v h1q hjp hjv hjq))
        (le_trans (U.a_ge_b v q) (I.mono _ _ _ (Finset.subset_inter ?_ (a_sub U v q))))
      exact avq_sub_Yv U p v q q1 hpv hpq hvq h1p h1v h1q
    exact le_trans (I.mono _ _ _ (Yu_Evw U p v q q1 hpv hpq hvq h1p h1v h1q hjp hjv hjq hwu hwq))
      (I.mono _ _ _ (Finset.empty_subset _))
  by_cases hiq : i = q
  · rw [hiq] at hij ⊢
    apply noSE_of_le
    by_cases hjp : j = p
    · rw [hjp]
      refine le_trans (le_of_inter_E (subset_trans ?_ (inter_E_empty (a_sub U p v) hpq.symm hvq.symm)))
        (I.mono _ _ _ (Finset.empty_subset _))
      exact Finset.inter_subset_inter_right hYpsub
    by_cases hjv : j = v
    · rw [hjv]
      refine le_trans ?_ (le_trans hE1q hYq)
      apply comp_le I hI q
      intro w
      by_cases hwq : w = q
      · rw [hwq]; exact Eij_self_le _ _
      by_cases hwp : w = p
      · rw [hwp]
        refine le_trans (I.mono _ _ _ (Yv_Eqp U p v q q1 hpv hpq hvq h1p h1v h1q))
          (le_trans (b_le_ji U q p).2 (I.mono _ _ _ (Finset.subset_inter
            Finset.subset_union_left ?_)))
        rw [Eij_comm]; exact b_sub U p q
      by_cases hwv : w = v
      · rw [hwv]
        refine le_trans (I.mono _ _ _ (Yv_Eqv U p v q q1 hpv hpq hvq h1p h1v h1q))
          (le_trans (le_a_ij U q v).1 (I.mono _ _ _ (Finset.subset_inter
            (haqv.trans Finset.subset_union_right) (a_sub U q v))))
      obtain ⟨W, hWE, hWA, hWv⟩ := piece_empty U hU hwq (hXq_E w hwp)
      exact le_trans (I.mono _ _ _ (Yv_Eqw U p v q q1 hpv hpq hvq h1p h1v h1q hwp hwv hwq))
        (le_trans hWv (I.mono _ _ _ (Finset.subset_inter (hWA.trans Finset.subset_union_right) hWE)))
    by_cases hj1 : j = q1
    · rw [hj1]
      refine le_trans ?_ (le_trans hE1q hYq)
      apply comp_le I hI q
      intro w
      by_cases hwv : w = v
      · rw [hwv]
        refine le_trans (I.mono _ _ _ (Yq1_Eqv U p v q q1 hpv hpq hvq h1p h1v h1q))
          (le_trans (le_a_ij U q v).2.1 (I.mono _ _ _ (Finset.subset_inter
            (haqv.trans Finset.subset_union_right) (a_sub U q v))))
      by_cases hw1 : w = q1
      · rw [hw1]
        have haq1 : U.a q q1 ⊆ Aset U X q := by
          apply a_sub_Aset U h1q (hXq_E q1 h1p)
          rw [hXq1]; apply inter_eq_empty_of_sub (a_sub U q1 p)
          rw [Ne, Sym2.eq_iff]; grind
        refine le_trans (I.mono _ _ _ (Yq1_Eqq1 U p v q q1 hpv hpq hvq h1p h1v h1q))
          (le_trans (le_a_ij U q q1).1 (I.mono _ _ _ (Finset.subset_inter
            (haq1.trans Finset.subset_union_right) (a_sub U q q1))))
      exact le_trans (I.mono _ _ _ (Yq1_Eqw U p v q q1 hpv hpq hvq h1p h1v h1q hwv hw1))
        (I.mono _ _ _ (Finset.empty_subset _))
    have hjq : j ≠ q := fun h => hij h.symm
    calc I.v q (Y j) ≤ I.v q (U.a j q) :=
          le_of_inter_E (Yu_Eq U p v q q1 hpv hpq hvq h1p h1v h1q hjp hjv hjq hj1)
      _ ≤ I.v q (U.a q j) := (le_a_ij U q j).1
      _ ≤ I.v q (U.a q p) := hqfav j hjq
      _ ≤ I.v q (Y q) := hYq
  -- `i` is a non-resented agent other than `p`, `v`, `q`
  apply noSE_of_le
  have hYi : U.a i p ∪ U.a i q ∪ U.b v i ⊆ Y i :=
    Finset.union_subset (Finset.union_subset (aup_sub_Yu U p v q q1 hpv hpq hvq h1p h1v h1q hip hiv hiq)
      (auq_sub_Yu U p v q q1 hpv hpq hvq h1p h1v h1q hip hiv hiq))
      (bvu_sub_Yu U p v q q1 hpv hpq hvq h1p h1v h1q hip hiv hiq)
  by_cases hjp : j = p
  · rw [hjp]
    refine le_trans (le_of_inter_E (subset_trans ?_ (inter_E_empty (a_sub U p v) hip hiv)))
      (I.mono _ _ _ (Finset.empty_subset _))
    exact Finset.inter_subset_inter_right hYpsub
  by_cases hjq : j = q
  · rw [hjq]
    refine le_trans (le_of_inter_E (subset_trans ?_ (inter_E_empty (a_sub U q p) hiq hip)))
      (I.mono _ _ _ (Finset.empty_subset _))
    exact Finset.inter_subset_inter_right hYqsub
  by_cases hjv : j = v
  · rw [hjv]
    exact le_trans (le_of_inter_E (Yv_Eu U p v q q1 hpv hpq hvq h1p h1v h1q hip hiv hiq))
      (le_trans (hHV i hip hiv hiq) (I.mono _ _ _ hYi))
  -- two non-resented agents
  have hXiY : I.v i (X i) ≤ I.v i (Y i) := by
    apply I.mono
    rcases hXO i hip hiv hiq with h | h <;> rw [h] <;> intro g hg <;> apply hYi <;> simp [hg]
  have hXi_disj : ∀ B : Finset (Fin m), B ⊆ I.graph.Eij i j → Disjoint B (X i) := by
    intro B hB
    rcases hXO i hip hiv hiq with h | h <;> rw [h] <;>
    · apply disj_of_sub hB (a_sub U _ _)
      rw [Ne, Sym2.eq_iff]; grind
  have hXj_disj : ∀ B : Finset (Fin m), B ⊆ I.graph.Eij i j → Disjoint B (X j) := by
    intro B hB
    rcases hXO j hjp hjv hjq with h | h <;> rw [h] <;>
    · apply disj_of_sub hB (a_sub U _ _)
      rw [Ne, Sym2.eq_iff]; grind
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · -- `i < j`: `j` holds `b_{i,j}` of `E_{i,j}`
    refine le_trans (le_of_inter_E (Yu'_Eu_gt U p v q q1 hpv hpq hvq h1p h1v h1q hip hiv hiq
      hjp hjv hjq hlt)) (le_trans ?_ hXiY)
    apply (hU i).2 _ (isUnit_b hij)
    exact unalloc_of hO (b_sub U i j) (hXi_disj _ (b_sub U i j)) (hXj_disj _ (b_sub U i j))
  · -- `j < i`: `j` holds `a_{j,i}`
    refine le_trans (le_of_inter_E (Yu'_Eu_lt U p v q q1 hpv hpq hvq h1p h1v h1q hip hiv hiq
      hjp hjv hjq hlt)) (le_trans ?_ hXiY)
    have hsub : U.a j i ⊆ I.graph.Eij i j := by rw [Eij_comm]; exact a_sub U j i
    apply (hU i).2 _ (isUnit_a (Ne.symm hij))
    exact unalloc_of hO hsub (hXi_disj _ hsub) (hXj_disj _ hsub)

end Core

/-! ## The comparisons of non-resented agents with `v = q_d` (Lemma E.10, last part) -/

section HV

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma dom3E (hI : I.Cancelable) {i x1 x2 x3 : Fin n} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    (h23 : x2 ≠ x3) {S1 T1 S2 T2 S3 T3 : Finset (Fin m)}
    (hS1 : S1 ⊆ I.graph.Eij i x1) (hT1 : T1 ⊆ I.graph.Eij i x1)
    (hS2 : S2 ⊆ I.graph.Eij i x2) (hT2 : T2 ⊆ I.graph.Eij i x2)
    (hS3 : S3 ⊆ I.graph.Eij i x3) (hT3 : T3 ⊆ I.graph.Eij i x3)
    (h1 : I.v i S1 ≤ I.v i T1) (h2 : I.v i S2 ≤ I.v i T2) (h3 : I.v i S3 ≤ I.v i T3) :
    I.v i (S1 ∪ S2 ∪ S3) ≤ I.v i (T1 ∪ T2 ∪ T3) := by
  have d12 : Disjoint (S1 ∪ T1) (S2 ∪ T2) :=
    Finset.disjoint_of_subset_left (Finset.union_subset hS1 hT1)
      (Finset.disjoint_of_subset_right (Finset.union_subset hS2 hT2) (Eij_disj I.graph i h12))
  have d3 : Disjoint (S1 ∪ S2 ∪ (T1 ∪ T2)) (S3 ∪ T3) := by
    apply Finset.disjoint_of_subset_right (Finset.union_subset hS3 hT3)
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨Finset.disjoint_of_subset_left hS1 (Eij_disj I.graph i h13),
      Finset.disjoint_of_subset_left hS2 (Eij_disj I.graph i h23)⟩,
      Finset.disjoint_of_subset_left hT1 (Eij_disj I.graph i h13),
      Finset.disjoint_of_subset_left hT2 (Eij_disj I.graph i h23)⟩
  exact obs21 (hI i) (obs21 (hI i) h1 h2 d12) h3 d3

lemma a_sub' (x y : Fin n) : U.a x y ⊆ I.graph.Eij y x := by rw [Eij_comm]; exact a_sub U x y
lemma b_sub' (x y : Fin n) : U.b x y ⊆ I.graph.Eij y x := by rw [Eij_comm]; exact b_sub U x y

lemma union3_comm {A B C : Finset (Fin m)} : A ∪ B ∪ C = B ∪ A ∪ C := by
  rw [Finset.union_comm A B]
lemma union3_comm23 {A B C : Finset (Fin m)} : A ∪ B ∪ C = A ∪ C ∪ B := by
  rw [Finset.union_assoc, Finset.union_comm B C, ← Finset.union_assoc]

/-- `q_1` does not envy `q_d`: Lemma E.9. -/
lemma HV_E9 (hI : I.Cancelable) {p V Q u : Fin n} (hpV : p ≠ V) (hpQ : p ≠ Q) (hVQ : V ≠ Q)
    (hE9 : I.v u (U.b p u ∪ U.a u V ∪ U.a u Q) ≤ I.v u (U.a u p ∪ U.b V u ∪ U.b Q u)) :
    I.v u (U.a V u ∪ U.b u p ∪ U.b u Q) ≤ I.v u (U.a u p ∪ U.a u Q ∪ U.b V u) := by
  have s1 : I.v u (U.a V u ∪ U.b u p ∪ U.b u Q) ≤ I.v u (U.a u V ∪ U.b p u ∪ U.a u Q) :=
    dom3E hI hpV.symm hVQ hpQ (a_sub' U V u) (a_sub U u V) (b_sub U u p) (b_sub' U p u)
      (b_sub U u Q) (a_sub U u Q) (le_a_ij U u V).1 (b_le_ji U u p).2 (U.a_ge_b u Q)
  have s2 : I.v u (U.a u p ∪ U.b V u ∪ U.b Q u) ≤ I.v u (U.a u p ∪ U.b V u ∪ U.a u Q) :=
    dom3E hI hpV hpQ hVQ (a_sub U u p) (a_sub U u p) (b_sub' U V u) (b_sub' U V u)
      (b_sub' U Q u) (a_sub U u Q) le_rfl le_rfl (le_a_ij U u Q).2.1
  have e1 : U.a u V ∪ U.b p u ∪ U.a u Q = U.b p u ∪ U.a u V ∪ U.a u Q := by
    ext g; simp only [Finset.mem_union]; tauto
  have e2 : U.a u p ∪ U.b V u ∪ U.a u Q = U.a u p ∪ U.a u Q ∪ U.b V u := by
    ext g; simp only [Finset.mem_union]; tauto
  rw [e1] at s1
  rw [e2] at s2
  linarith

/-- `q_i` (`1 < i < d`) does not envy `q_d`: Corollary E.6 (Lemma E.1). -/
lemma HV_E1 (hI : I.Cancelable) {X : Alloc n m} {p V Q u : Fin n} (hpV : p ≠ V) (hpQ : p ≠ Q)
    (hVQ : V ≠ Q) (hsub : U.a u V ∪ U.a u Q ⊆ Aset U X u)
    (hE1 : I.v u (U.b p u ∪ Aset U X u) ≤ I.v u (U.a u p)) :
    I.v u (U.a V u ∪ U.b u p ∪ U.b u Q) ≤ I.v u (U.a u p ∪ U.a u Q ∪ U.b V u) := by
  have s1 : I.v u (U.a V u ∪ U.b u p ∪ U.b u Q) ≤ I.v u (U.a u V ∪ U.b p u ∪ U.a u Q) :=
    dom3E hI hpV.symm hVQ hpQ (a_sub' U V u) (a_sub U u V) (b_sub U u p) (b_sub' U p u)
      (b_sub U u Q) (a_sub U u Q) (le_a_ij U u V).1 (b_le_ji U u p).2 (U.a_ge_b u Q)
  have s2 : U.a u V ∪ U.b p u ∪ U.a u Q ⊆ U.b p u ∪ Aset U X u := by
    intro g hg
    simp only [Finset.mem_union] at hg ⊢
    rcases hg with (h | h) | h
    · exact Or.inr (hsub (Finset.mem_union_left _ h))
    · exact Or.inl h
    · exact Or.inr (hsub (Finset.mem_union_right _ h))
  have s3 : I.v u (U.a u p) ≤ I.v u (U.a u p ∪ U.a u Q ∪ U.b V u) :=
    I.mono _ _ _ (Finset.subset_union_left.trans Finset.subset_union_left)
  linarith [I.mono u _ _ s2]

/-- `r_1` does not envy `q_d`, from the reduced inequality of Lemma E.8. -/
lemma HV_E8 (hI : I.Cancelable) {p V Q u : Fin n} (hpV : p ≠ V) (hpQ : p ≠ Q) (hVQ : V ≠ Q)
    (hL : I.v u (U.b Q u ∪ U.a u p ∪ U.a u V) < I.v u (U.a u Q ∪ U.b p u ∪ U.b V u)) :
    I.v u (U.a V u ∪ U.b u p ∪ U.b u Q) ≤ I.v u (U.a u p ∪ U.a u Q ∪ U.b V u) := by
  have s1 : I.v u (U.a V u ∪ U.b u p ∪ U.b u Q) ≤ I.v u (U.a u V ∪ U.a u p ∪ U.b Q u) :=
    dom3E hI hpV.symm hVQ hpQ (a_sub' U V u) (a_sub U u V) (b_sub U u p) (a_sub U u p)
      (b_sub U u Q) (b_sub' U Q u) (le_a_ij U u V).1 (U.a_ge_b u p) (b_le_ji U u Q).2
  have e1 : U.a u V ∪ U.a u p ∪ U.b Q u = U.b Q u ∪ U.a u p ∪ U.a u V := by
    ext g; simp only [Finset.mem_union]; tauto
  have s2 : I.v u (U.a u Q ∪ U.b p u ∪ U.b V u) ≤ I.v u (U.a u Q ∪ U.a u p ∪ U.b V u) :=
    dom3E hI hpQ.symm hVQ.symm hpV (a_sub U u Q) (a_sub U u Q) (b_sub' U p u) (a_sub U u p)
      (b_sub' U V u) (b_sub' U V u) le_rfl (le_a_ij U u p).2.1 le_rfl
  have e2 : U.a u Q ∪ U.a u p ∪ U.b V u = U.a u p ∪ U.a u Q ∪ U.b V u := by
    ext g; simp only [Finset.mem_union]; tauto
  rw [e1] at s1
  rw [e2] at s2
  linarith

/-- `r_j` (`1 < j ≤ ℓ`) does not envy `q_d`: Corollary E.6, third item. -/
lemma HV_dual (hI : I.Cancelable) {p V Q u : Fin n} (hpV : p ≠ V) (hpQ : p ≠ Q) (hVQ : V ≠ Q)
    (hup : u ≠ p) (huV : u ≠ V)
    (hD : I.v u (U.b Q u ∪ (Finset.univ.filter fun w => w ≠ u ∧ w ≠ Q).biUnion (U.a u)) ≤
      I.v u (U.a u Q)) :
    I.v u (U.a V u ∪ U.b u p ∪ U.b u Q) ≤ I.v u (U.a u p ∪ U.a u Q ∪ U.b V u) := by
  have s1 : I.v u (U.a V u ∪ U.b u p ∪ U.b u Q) ≤ I.v u (U.a u V ∪ U.a u p ∪ U.b Q u) :=
    dom3E hI hpV.symm hVQ hpQ (a_sub' U V u) (a_sub U u V) (b_sub U u p) (a_sub U u p)
      (b_sub U u Q) (b_sub' U Q u) (le_a_ij U u V).1 (U.a_ge_b u p) (b_le_ji U u Q).2
  have s2 : U.a u V ∪ U.a u p ∪ U.b Q u ⊆
      U.b Q u ∪ (Finset.univ.filter fun w => w ≠ u ∧ w ≠ Q).biUnion (U.a u) := by
    intro g hg
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hg ⊢
    rcases hg with (h | h) | h
    · exact Or.inr ⟨V, ⟨huV.symm, hVQ⟩, h⟩
    · exact Or.inr ⟨p, ⟨hup.symm, hpQ⟩, h⟩
    · exact Or.inl h
  have s3 : I.v u (U.a u Q) ≤ I.v u (U.a u p ∪ U.a u Q ∪ U.b V u) :=
    I.mono _ _ _ (Finset.subset_union_right.trans Finset.subset_union_left)
  linarith [I.mono u _ _ s2]

end HV

section E8

variable {I : MultigraphInstance n m} (U : UnitBundles I)

/-- Lemma E.8's inequality restricted to `q_d`: the other `q_i` cancel, since for them
`b_{q_i,r_1} ⪯_{r_1} a_{r_1,q_i}`. -/
lemma E8_reduce (hI : I.Cancelable) {p : Fin n} {d : ℕ} (q : Fin (d + 1) → Fin n)
    (hqinj : Function.Injective q) (hqp : ∀ i, q i ≠ p) {u : Fin n} (huq : ∀ i, u ≠ q i)
    (hup : u ≠ p) (hd : 1 ≤ d)
    (hE8 : I.v u (U.b (q (Fin.last d)) u ∪ U.a u p ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.a u (q i.castSucc))) <
      I.v u (U.a u (q (Fin.last d)) ∪ U.b p u ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) u))) :
    I.v u (U.b (q (Fin.last d)) u ∪ U.a u p ∪ U.a u (q ⟨d - 1, by omega⟩)) <
      I.v u (U.a u (q (Fin.last d)) ∪ U.b p u ∪ U.b (q ⟨d - 1, by omega⟩) u) := by
  set Q := q (Fin.last d) with hQ
  set V := q ⟨d - 1, by omega⟩ with hV
  set N := (Finset.univ : Finset (Fin d)).filter (fun i => i.val ≠ d - 1) with hN
  have hcs : ∀ i : Fin d, i.val ≠ d - 1 → q i.castSucc ≠ Q ∧ q i.castSucc ≠ V := by
    intro i hi
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hqinj h
      rw [Fin.ext_iff] at this; simp at this; omega
    · have := hqinj h
      rw [Fin.ext_iff] at this; simp at this; omega
  by_contra hc
  push Not at hc
  have hBA : I.v u (N.biUnion fun i => U.b (q i.castSucc) u) ≤
      I.v u (N.biUnion fun i => U.a u (q i.castSucc)) := by
    apply sum_le (hI u)
    · intro i _ j _ hij
      have hne : q i.castSucc ≠ q j.castSucc := fun h =>
        hij (Fin.castSucc_injective _ (hqinj h))
      exact Finset.disjoint_of_subset_left
        (Finset.union_subset (b_sub' U _ u) (a_sub U u _))
        (Finset.disjoint_of_subset_right (Finset.union_subset (b_sub' U _ u) (a_sub U u _))
          (Eij_disj I.graph u hne))
    · intro i _; exact (le_a_ij U u _).2.1
  have hdisj : Disjoint ((U.a u Q ∪ U.b p u ∪ U.b V u) ∪ (U.b Q u ∪ U.a u p ∪ U.a u V))
      ((N.biUnion fun i => U.b (q i.castSucc) u) ∪ (N.biUnion fun i => U.a u (q i.castSucc))) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    have hE1 : I.graph.ends g = s(u, Q) ∨ I.graph.ends g = s(u, p) ∨ I.graph.ends g = s(u, V) := by
      simp only [Finset.mem_union] at h1
      rcases h1 with ((h | h) | h) | (h | h) | h
      · exact Or.inl (ends_of_a U h)
      · exact Or.inr (Or.inl ((ends_of_b U h).trans Sym2.eq_swap))
      · exact Or.inr (Or.inr ((ends_of_b U h).trans Sym2.eq_swap))
      · exact Or.inl ((ends_of_b U h).trans Sym2.eq_swap)
      · exact Or.inr (Or.inl (ends_of_a U h))
      · exact Or.inr (Or.inr (ends_of_a U h))
    have hE2 : ∃ i : Fin d, i.val ≠ d - 1 ∧ I.graph.ends g = s(u, q i.castSucc) := by
      simp only [Finset.mem_union, Finset.mem_biUnion, hN, Finset.mem_filter, Finset.mem_univ,
        true_and] at h2
      rcases h2 with ⟨i, hi, h⟩ | ⟨i, hi, h⟩
      · exact ⟨i, hi, (ends_of_b U h).trans Sym2.eq_swap⟩
      · exact ⟨i, hi, ends_of_a U h⟩
    obtain ⟨i, hi, he⟩ := hE2
    have hc1 := hcs i hi
    have hc2 := hqp i.castSucc
    rcases hE1 with h | h | h <;> rw [h, Sym2.eq_iff] at he <;> grind
  have h2 := obs21 (hI u) hc hBA hdisj
  have h3 : U.a u Q ∪ U.b p u ∪ (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) u)
      ⊆ (U.a u Q ∪ U.b p u ∪ U.b V u) ∪ (N.biUnion fun i => U.b (q i.castSucc) u) := by
    intro g hg
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, hN,
      Finset.mem_filter] at hg ⊢
    rcases hg with (h | h) | ⟨i, h⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · by_cases hi : i.val = d - 1
      · have : i.castSucc = ⟨d - 1, by omega⟩ := by ext; simp [hi]
        rw [this] at h
        exact Or.inl (Or.inr h)
      · exact Or.inr ⟨i, hi, h⟩
  have h4 : (U.b Q u ∪ U.a u p ∪ U.a u V) ∪ (N.biUnion fun i => U.a u (q i.castSucc)) ⊆
      U.b Q u ∪ U.a u p ∪ (Finset.univ : Finset (Fin d)).biUnion (fun i => U.a u (q i.castSucc)) := by
    intro g hg
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, hN,
      Finset.mem_filter] at hg ⊢
    rcases hg with ((h | h) | h) | ⟨i, -, h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · refine Or.inr ⟨⟨d - 1, by omega⟩, ?_⟩
      have : (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ := rfl
      rw [this]; exact h
    · exact Or.inr ⟨i, h⟩
  have := I.mono u _ _ h3
  have := I.mono u _ _ h4
  linarith

end E8

/-! ## Main case D with `d ≥ 2`, `ℓ ≥ 1` (Lemma E.10) -/

section Main

theorem main_math {I : MultigraphInstance n m} (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hD : InMainCaseD U X) (hs : CaseDSetup U X p d q l r) (hd : 2 ≤ d) (hl : 1 ≤ l)
    (hE1 : CaseDE1Prop U X p d q) (hE5 : CaseDE5Prop U X p d q l r)
    (hDual : CaseDDualExplicit U p d q l r) (hE8 : CaseDE8Ineq U X p d q l r)
    (hE9 : CaseDE9Ineq U X p d q) :
    IsCompleteEFX I.v (alloc I.graph U.a p (q ⟨d - 1, by omega⟩) (q (Fin.last d)) (q 0)) := by
  obtain ⟨hSH, -, hnB, -, -⟩ := hD
  obtain ⟨hO, hU, -, hbas⟩ := hSH.1.1
  obtain ⟨hqinj, -, hqp, hrp, hqr, hcov, hres, hmono, -⟩ := hs
  have hqne : ∀ i j : Fin (d + 1), i.val ≠ j.val → q i ≠ q j :=
    fun i j h e => h (congrArg Fin.val (hqinj e))
  have hpV : p ≠ q ⟨d - 1, by omega⟩ := (hqp _).symm
  have hpQ : p ≠ q (Fin.last d) := (hqp _).symm
  have hVQ : q ⟨d - 1, by omega⟩ ≠ q (Fin.last d) := hqne _ _ (by simp; omega)
  have h1p : q 0 ≠ p := hqp 0
  have h1V : q 0 ≠ q ⟨d - 1, by omega⟩ := hqne _ _ (by simp; omega)
  have h1Q : q 0 ≠ q (Fin.last d) := hqne _ _ (by simp; omega)
  have hRes : ∀ i, Resents U X p (q i) := fun i => (hres p (q i)).2 ⟨rfl, i, rfl⟩
  have hXqi : ∀ i, X (q i) = U.a (q i) p := fun i => hbas p (q i) (hRes i)
  have hnotres_r : ∀ j, ¬ IsResented U X (r j) := by
    rintro j ⟨x, hx⟩
    obtain ⟨-, i, hi⟩ := (hres x (r j)).1 hx
    exact hqr i j hi.symm
  have hXr : ∀ j, X (r j) = U.a (r j) (q (Fin.last d)) :=
    fun j => hE5.1 (r j) (hnotres_r j) (hrp j)
  have hclass : ∀ u, u ≠ p → u ≠ q ⟨d - 1, by omega⟩ → u ≠ q (Fin.last d) →
      (∃ i : Fin (d + 1), u = q i ∧ i.val + 2 ≤ d) ∨ ∃ j, u = r j := by
    intro u hup huV huQ
    rcases hcov u with h | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact absurd h hup
    · left
      refine ⟨i, rfl, ?_⟩
      have h1 : i.val ≠ d - 1 := fun h => huV (congrArg q (Fin.ext (by simp [h])))
      have h2 : i.val ≠ d := fun h => huQ (congrArg q (Fin.ext (by simp [h])))
      have h3 := i.isLt
      omega
    · exact Or.inr ⟨j, rfl⟩
  apply core U hI X p _ _ (q 0) hpV hpQ hVQ h1p h1V h1Q hO hU (hXqi 0) (hXqi _) (hXqi _)
  · intro u hup huV huQ
    rcases hclass u hup huV huQ with ⟨i, rfl, -⟩ | ⟨j, rfl⟩
    · exact Or.inl (hXqi i)
    · exact Or.inr (hXr j)
  · by_contra h
    push Not at h
    exact hnB ⟨_, p, hRes _, h⟩
  · intro u huQ
    have hnr : ¬ Resents U X (q (Fin.last d)) u := fun h => hpQ ((hres _ u).1 h).1.symm
    rw [← hXqi (Fin.last d)]
    by_contra h
    push Not at h
    exact hnr ⟨huQ.symm, h⟩
  · intro u hup huV huQ
    rcases hclass u hup huV huQ with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
    · exact hmono (show i ≤ ⟨d - 1, by omega⟩ by rw [Fin.le_iff_val_le_val]; simp; omega)
    · have hnr : ¬ Resents U X p (r j) := fun h => by
        obtain ⟨-, i, hi⟩ := (hres p (r j)).1 h
        exact hqr i j hi.symm
      have : I.v p (U.a p (r j)) ≤ I.v p (X p) := by
        by_contra h
        push Not at h
        exact hnr ⟨(hrp j).symm, h⟩
      exact le_trans this (hRes _).2.le
  · exact hE1 (Fin.last d) (by simp; omega)
  · intro u hup huV huQ
    rcases hclass u hup huV huQ with ⟨i, rfl, hi⟩ | ⟨j, rfl⟩
    · by_cases hi0 : i.val = 0
      · have : i = 0 := Fin.ext hi0
        rw [this]
        exact HV_E9 U hI hpV hpQ hVQ (hE9 ⟨d - 1, by omega⟩ (by simp; omega))
      · refine HV_E1 U hI hpV hpQ hVQ ?_ (hE1 i (by omega))
        have hqip := hqp i
        apply Finset.union_subset
        · apply a_sub_Aset U (Ne.symm huV)
          · rw [hXqi i]; apply inter_eq_empty_of_sub (a_sub U _ _)
            rw [Ne, Sym2.eq_iff]; grind
          · rw [hXqi _]; apply inter_eq_empty_of_sub (a_sub U _ _)
            rw [Ne, Sym2.eq_iff]; grind
        · apply a_sub_Aset U (Ne.symm huQ)
          · rw [hXqi i]; apply inter_eq_empty_of_sub (a_sub U _ _)
            rw [Ne, Sym2.eq_iff]; grind
          · rw [hXqi _]; apply inter_eq_empty_of_sub (a_sub U _ _)
            rw [Ne, Sym2.eq_iff]; grind
    · by_cases hj0 : j.val = 0
      · apply HV_E8 U hI hpV hpQ hVQ
        exact E8_reduce U hI q hqinj hqp (fun i => (hqr i j).symm) (hrp j) (by omega)
          (hE8 j hj0)
      · exact HV_dual U hI hpV hpQ hVQ (hrp j) huV (hDual.1 j (by omega))

/-- The algorithm: output the explicit allocation `X''` for the guessed agents
`(p, q_d, q_k, q_1)` (no value queries). -/
theorem poly4 : PolyTimeEFXFrom4 (fun n m I U X i j k l' =>
    InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
      (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧ 2 ≤ d ∧ 1 ≤ l ∧
        CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧ CaseDDualExplicit U p d q l r ∧
        CaseDE8Ineq U X p d q l r ∧ CaseDE9Ineq U X p d q ∧
        i = p ∧ j = q ⟨d - 1, by omega⟩ ∧ k = q (Fin.last d) ∧ l' = q 0) := by
  refine ⟨fun n m Γ a _ _ i j k l' => OracleProg.ret (alloc Γ a i j k l'), 0, ?_⟩
  intro n m I U X i j k l' hI hP
  obtain ⟨hD, p, d, q, l, r, hs, hd, hl, h1, h5, hdu, h8, h9, hi, hj, hk, hl'⟩ := hP
  refine ⟨?_, by simp⟩
  simp only [OracleProg.eval_ret]
  rw [hi, hj, hk, hl']
  exact main_math hI U X p d q l r hD hs hd hl h1 h5 hdu h8 h9

end Main

end EFXMultigraph.PKG_EE

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          2 ≤ d ∧ 1 ≤ l ∧ CaseDE1Prop U X p d q ∧ CaseDE5Prop U X p d q l r ∧
          CaseDDualExplicit U p d q l r ∧ CaseDE8Ineq U X p d q l r ∧ CaseDE9Ineq U X p d q := by
  apply PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists EFXMultigraph.PKG_EE.poly4)
  rintro n m I U X - ⟨hD, p, d, q, l, r, hs, hd, hl, h1, h5, hdu, h8, h9⟩
  exact ⟨p, q ⟨d - 1, by omega⟩, q (Fin.last d), q 0, hD, p, d, q, l, r, hs, hd, hl, h1, h5, hdu,
    h8, h9, rfl, rfl, rfl, rfl⟩
