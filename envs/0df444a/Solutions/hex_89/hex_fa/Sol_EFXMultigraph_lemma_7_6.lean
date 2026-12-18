-- Prove2me | solution 1 for EFXMultigraph.lemma_7_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:51:18.006984+00:00
-- url     : https://prove2.me/submissions/c75abc75-4ef5-4b86-b0f6-dfa027bc1f6a

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_91.hex_fc.Thm_EFXMultigraph_lemma_7_5
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_a5.hex_11.Thm_EFXMultigraph_observation_3_2
import Theorems.hex_3c.hex_b1.Thm_EFXMultigraph_observation_2_12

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

section CaseB

variable {n m : ℕ}

/-- `A_i(X)` computed from the multigraph and the table `a` only. -/
noncomputable def AsetG (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma AsetG_eq (X : Alloc n m) (i : Fin n) : AsetG I.graph U.a X i = Aset U X i := rfl

lemma Aset_sub_E (X : Alloc n m) (j : Fin n) : Aset U X j ⊆ I.graph.E j := by
  intro g hg
  simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_sdiff] at hg
  rcases hg with ⟨k, -, hk⟩ | ⟨k, -, hk, -⟩
  · exact Eij_subset_E _ _ _ (a_sub U _ _ hk)
  · exact Eij_subset_E _ _ _ hk

/-- `A_j(X) ∩ E_{j,k}`. -/
lemma Aset_inter (X : Alloc n m) {j k : Fin n} (hkj : k ≠ j) :
    Aset U X j ∩ I.graph.Eij j k =
      if X j ∩ I.graph.Eij j k = ∅ then
        (if X k ∩ I.graph.Eij j k = ∅ then U.a j k else I.graph.Eij j k \ X k) else ∅ := by
  ext g
  simp only [Aset, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨k', ⟨-, h1, h2⟩, hg⟩ | ⟨k', ⟨-, h1, h2⟩, hg, hg'⟩, hE⟩
    · have : k' = k := by
        by_contra hne; exact Finset.disjoint_left.1 (Eij_disj hne) (a_sub U _ _ hg) hE
      subst this; simp [h1, h2, hg]
    · have : k' = k := by
        by_contra hne; exact Finset.disjoint_left.1 (Eij_disj hne) hg hE
      subst this
      rw [if_pos h1, if_neg (Finset.nonempty_iff_ne_empty.1 h2)]
      exact Finset.mem_sdiff.2 ⟨hg, hg'⟩
  · intro h
    split_ifs at h with h1 h2
    · exact ⟨Or.inl ⟨k, ⟨hkj, h1, h2⟩, h⟩, a_sub U _ _ h⟩
    · rw [Finset.mem_sdiff] at h
      exact ⟨Or.inr ⟨k, ⟨hkj, h1, Finset.nonempty_iff_ne_empty.2 h2⟩, h.1, h.2⟩, h.1⟩
    · simp at h

/-- The invariant before calling Lemma 7.5: `(i, j)` a support pair, `i` resents nobody, every agent
but `j` holds at most one unit bundle. -/
def InvB (X : Alloc n m) (i j : Fin n) : Prop :=
  IsHeightOne U X ∧ IsSupportPair U X i j ∧ (∀ y, ¬ Resents U X i y) ∧
    ∀ x, x ≠ j → HoldsAtMostOneUnit U X x

lemma unitary_second_mono {X Y : Alloc n m} (hsub : ∀ x, X x ⊆ Y x) {i : Fin n}
    (hX : ∀ B, U.IsUnit B → Disjoint B (allocated X) → I.v i B ≤ I.v i (X i)) :
    ∀ B, U.IsUnit B → Disjoint B (allocated Y) → I.v i B ≤ I.v i (Y i) := by
  intro B hB hd
  have hd' : Disjoint B (allocated X) := by
    refine Finset.disjoint_of_subset_right ?_ hd
    intro g hg; rw [mem_allocated] at hg ⊢; obtain ⟨y, hy⟩ := hg; exact ⟨y, hsub y hy⟩
  exact (hX B hB hd').trans (mono (hsub i))

lemma prepB {X : Alloc n m} (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) {i j : Fin n}
    (hji : Resents U X j i) (hB : I.v j (U.a j i) ≤ I.v j (Aset U X j ∪ X j)) :
    InvB U (Function.update X j (X j ∪ Aset U X j)) i j := by
  obtain ⟨⟨hbasic, hsimple⟩, hh⟩ := hX
  obtain ⟨hO, hUn, hF, h4⟩ := hbasic
  have hij : i ≠ j := fun h => hji.1 h.symm
  have hjnr : ¬ IsResented U X j := fun ⟨u, hu⟩ => hh.2 u j i hu hji
  have hinone : ∀ y, ¬ Resents U X i y := fun y hy => hh.2 j i y hji hy
  have hXi : X i = U.a i j := h4 j i hji
  have hAdis := (observation_3_2 I hI U X ⟨hO, hUn, hF, h4⟩).1 j
  set Y := Function.update X j (X j ∪ Aset U X j) with hYdef
  have hYj : Y j = X j ∪ Aset U X j := by simp [hYdef]
  have hYo : ∀ x, x ≠ j → Y x = X x := fun x hx => by simp [hYdef, hx]
  have hsubY : ∀ x, X x ⊆ Y x := by
    intro x; by_cases hx : x = j
    · subst hx; rw [hYj]; exact Finset.subset_union_left
    · rw [hYo x hx]
  have hres : ∀ u w, Resents U Y u w → Resents U X u w := by
    intro u w ⟨hne, hlt⟩; exact ⟨hne, lt_of_le_of_lt (mono (hsubY u)) hlt⟩
  -- orientation
  have hOY : IsOrientation I.graph Y := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · have key : ∀ x y, x ≠ y → x = j → Disjoint (Y x) (Y y) := by
        intro x y hxy hx; subst hx; rw [hYj, hYo y (Ne.symm hxy)]
        refine Finset.disjoint_union_left.2 ⟨hO.1 hxy, ?_⟩
        refine Finset.disjoint_of_subset_right ?_ hAdis
        intro g hg; rw [mem_allocated]; exact ⟨y, hg⟩
      by_cases hx : x = j
      · exact key x y hxy hx
      by_cases hy : y = j
      · exact (key y x (Ne.symm hxy) hy).symm
      show Disjoint (Y x) (Y y); rw [hYo x hx, hYo y hy]; exact hO.1 hxy
    · by_cases hx : x = j
      · subst hx; rw [hYj]; exact Finset.union_subset (hO.2 _) (Aset_sub_E U X _)
      · rw [hYo x hx]; exact hO.2 x
  -- unitary
  have hUY : IsUnitary U Y := by
    intro x
    refine ⟨fun k hkx => ?_, unitary_second_mono U hsubY (hUn x).2⟩
    by_cases hx : x = j
    · subst hx
      unfold Holds; rw [hYj, Finset.union_inter_distrib_right, Aset_inter U X hkx]
      by_cases h1 : X x ∩ I.graph.Eij x k = ∅
      · rw [if_pos h1, h1, Finset.empty_union]
        by_cases h2 : X k ∩ I.graph.Eij x k = ∅
        · rw [if_pos h2]; exact Or.inl rfl
        · rw [if_neg h2]
          have hk := (hUn k).1 x (Ne.symm hkx)
          unfold Holds at hk
          rw [Eij_comm I.graph k x] at hk
          have hsd : I.graph.Eij x k \ X k = I.graph.Eij x k \ (X k ∩ I.graph.Eij x k) := by
            ext g; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          rw [hsd]
          rcases hk with hk | hk | hk
          · rw [hk]; right; left; rw [b_eq U k x, Eij_comm]
          · rw [hk]; left; rw [a_eq U x k]
          · exact absurd hk h2
      · rw [if_neg h1, Finset.union_empty]; exact (hUn x).1 k hkx
    · unfold Holds; rw [hYo x hx]; exact (hUn x).1 k hkx
  have hfix : ∀ u w, Resents U Y u w → Y w = X w := by
    intro u w h; have hw : w ≠ j := fun hw => hjnr ⟨u, hw ▸ hres u w h⟩
    exact hYo w hw
  have hHY : IsHeightOne U Y := heightOne_of_sub U ⟨⟨hO, hUn, hF, h4⟩, hh.2⟩ hOY hUY hres hfix
  refine ⟨hHY, ⟨hij, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hu' := hres u i hu
    have : u = j := observation_2_12 I hI U X ⟨hO, hUn, hF, h4⟩ i u j hu' hji
    subst this
    apply (lt_irrefl (I.v u (Y u))) (lt_of_lt_of_le hu.2 ?_)
    rw [hYj, Finset.union_comm]; exact hB
  · rintro ⟨u, hu⟩; exact hjnr ⟨u, hres u j hu⟩
  · left; rw [hYo i hij, hXi]
  · intro y hy; exact hinone y (hres i y hy)
  · intro x hx; rw [HoldsAtMostOneUnit, HoldsExactlyOneUnit, hYo x hx]; exact hsimple x

lemma fillB {Y : Alloc n m} {i j x : Fin n} (hY : InvB U Y i j) (hxj : x ≠ j)
    (hx : ¬ HoldsExactlyOneUnit U Y x) {B : Finset (Fin m)} (hB : IsChoose U Y x B) :
    InvB U (Function.update Y x B) i j ∧ HoldsExactlyOneUnit U (Function.update Y x B) x := by
  obtain ⟨hH, ⟨hij, hinr, hjnr, hYi⟩, hinone, hamo⟩ := hY
  obtain ⟨⟨hO, hUn, hF, h4⟩, hh⟩ := hH
  have hYx : Y x = ∅ := by
    rcases hamo x hxj with h | h
    · exact h
    · exact absurd h hx
  have hxi : x ≠ i := by
    rintro rfl; apply hx; exact ⟨j, Ne.symm hij, hYi⟩
  -- a free candidate exists (from `E_{x,j}`)
  have hfree : ∃ B', FreeCandidate U Y x B' := by
    have hj := (hUn j).1 x hxj
    unfold Holds at hj
    have hgood : ∀ C : Finset (Fin m), C ⊆ I.graph.Eij x j → Disjoint C (Y j ∩ I.graph.Eij j x) →
        Disjoint C (allocated Y) := by
      intro C hC hd
      rw [Finset.disjoint_left]; intro g hgC hgA
      rw [mem_allocated] at hgA; obtain ⟨y, hy⟩ := hgA
      rcases holder hO (hC hgC) hy with rfl | rfl
      · rw [hYx] at hy; simp at hy
      · exact Finset.disjoint_left.1 hd hgC
          (Finset.mem_inter.2 ⟨hy, by rw [Eij_comm]; exact hC hgC⟩)
    rcases hj with hj | hj | hj
    · refine ⟨U.b j x, ⟨j, Ne.symm hxj, Or.inr rfl⟩, hgood _ ?_ ?_⟩
      · rw [Eij_comm]; exact b_sub U j x
      · rw [hj]; exact (U.disjoint j x).symm
    · refine ⟨U.a x j, ⟨j, Ne.symm hxj, Or.inl rfl⟩, hgood _ (a_sub U x j) ?_⟩
      rw [hj]; exact U.disjoint x j
    · refine ⟨U.a x j, ⟨j, Ne.symm hxj, Or.inl rfl⟩, hgood _ (a_sub U x j) ?_⟩
      rw [hj]; exact Finset.disjoint_empty_right _
  obtain ⟨⟨⟨k, hkx, hBk⟩, hBdis⟩, hBmax⟩ := hB.1 hfree
  have hBE : B ⊆ I.graph.Eij x k := by
    rcases hBk with rfl | rfl
    · exact a_sub U x k
    · rw [Eij_comm]; exact b_sub U k x
  set Y' := Function.update Y x B with hY'
  have hY'x : Y' x = B := by simp [hY']
  have hY'o : ∀ y, y ≠ x → Y' y = Y y := fun y hy => by simp [hY', hy]
  have hsubY : ∀ y, Y y ⊆ Y' y := by
    intro y; by_cases hy : y = x
    · subst hy; rw [hYx]; exact Finset.empty_subset _
    · rw [hY'o y hy]
  have hres : ∀ u w, Resents U Y' u w → Resents U Y u w := by
    intro u w ⟨hne, hlt⟩; exact ⟨hne, lt_of_le_of_lt (mono (hsubY u)) hlt⟩
  have hOY : IsOrientation I.graph Y' := by
    refine ⟨fun y z hyz => ?_, fun y => ?_⟩
    · have key : ∀ y z, y ≠ z → y = x → Disjoint (Y' y) (Y' z) := by
        intro y z hyz hy; subst hy; rw [hY'x, hY'o z (Ne.symm hyz)]
        refine Finset.disjoint_of_subset_right ?_ hBdis
        intro g hg; rw [mem_allocated]; exact ⟨z, hg⟩
      by_cases hy : y = x
      · exact key y z hyz hy
      by_cases hz : z = x
      · exact (key z y (Ne.symm hyz) hz).symm
      show Disjoint (Y' y) (Y' z); rw [hY'o y hy, hY'o z hz]; exact hO.1 hyz
    · by_cases hy : y = x
      · subst hy; rw [hY'x]; exact hBE.trans (Eij_subset_E _ _ _)
      · rw [hY'o y hy]; exact hO.2 y
  have hUY : IsUnitary U Y' := by
    intro y
    by_cases hy : y = x
    · subst hy
      refine ⟨fun l hly => ?_, fun B' hB' hd => ?_⟩
      · unfold Holds; rw [hY'x]
        by_cases hl : l = k
        · subst hl; rw [Finset.inter_eq_left.2 hBE]
          rcases hBk with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · right; right
          exact Finset.disjoint_iff_inter_eq_empty.1
            (Finset.disjoint_of_subset_left hBE (Eij_disj (Ne.symm hl)))
      · have := (hUn y).2 B' hB'
          (Finset.disjoint_of_subset_right (by
            intro g hg; rw [mem_allocated] at hg ⊢; obtain ⟨z, hz⟩ := hg; exact ⟨z, hsubY z hz⟩) hd)
        rw [hY'x]; refine this.trans ?_; rw [hYx]; exact mono (Finset.empty_subset _)
    · refine ⟨fun l hly => ?_, unitary_second_mono U hsubY (hUn y).2⟩
      unfold Holds; rw [hY'o y hy]; exact (hUn y).1 l hly
  have hfix : ∀ u w, Resents U Y' u w → Y' w = Y w := by
    intro u w h
    have hw : w ≠ x := by
      rintro rfl; apply hx; exact ⟨u, (hres u w h).1, Or.inl (h4 u w (hres u w h))⟩
    exact hY'o w hw
  refine ⟨⟨heightOne_of_sub U ⟨⟨hO, hUn, hF, h4⟩, hh⟩ hOY hUY hres hfix,
    ⟨hij, fun ⟨u, hu⟩ => hinr ⟨u, hres u i hu⟩, fun ⟨u, hu⟩ => hjnr ⟨u, hres u j hu⟩,
      by rw [hY'o i (Ne.symm hxi)]; exact hYi⟩,
    fun y hy => hinone y (hres i y (by exact hy)), fun y hy => ?_⟩, ⟨k, hkx, by rw [hY'x]; exact hBk⟩⟩
  · by_cases hyx : y = x
    · subst hyx; right; exact ⟨k, hkx, by rw [hY'x]; exact hBk⟩
    · unfold HoldsAtMostOneUnit HoldsExactlyOneUnit; rw [hY'o y hyx]; exact hamo y hy

/-- The filling loop: every agent but `j` that does not hold exactly one unit bundle gets
`Choose`. -/
noncomputable def fillProg (C : Alloc n m → Fin n → OracleProg n m (Finset (Fin m)))
    (heo : Alloc n m → Fin n → Prop) (j : Fin n) :
    List (Fin n) → Alloc n m → OracleProg n m (Alloc n m)
  | [], Y => OracleProg.ret Y
  | x :: L, Y => if x ≠ j ∧ ¬ heo Y x then
      OracleProg.bind (C Y x) (fun B => fillProg C heo j L (Function.update Y x B))
    else fillProg C heo j L Y

lemma fillProg_spec (v : Fin n → Finset (Fin m) → ℝ)
    (C : Alloc n m → Fin n → OracleProg n m (Finset (Fin m)))
    (heo : Alloc n m → Fin n → Prop) (j : Fin n) (Inv : Alloc n m → Prop) (c : ℕ)
    (hstep : ∀ Y x, Inv Y → x ≠ j → ¬ heo Y x →
      Inv (Function.update Y x ((C Y x).eval v)) ∧ heo (Function.update Y x ((C Y x).eval v)) x)
    (hkeep : ∀ Y x y B, y ≠ x → heo Y y → heo (Function.update Y x B) y)
    (hcost : ∀ Y x, (C Y x).queries v ≤ c) :
    ∀ (L : List (Fin n)) (Y : Alloc n m), Inv Y →
      Inv ((fillProg C heo j L Y).eval v) ∧
      (∀ y, (y ∈ L ∨ heo Y y) → y ≠ j → heo ((fillProg C heo j L Y).eval v) y) ∧
      (fillProg C heo j L Y).queries v ≤ L.length * c := by
  intro L
  induction L with
  | nil => intro Y hY; simp only [fillProg, OracleProg.eval_ret, OracleProg.queries_ret]; simp_all
  | cons x L ih =>
    intro Y hY
    simp only [fillProg]
    split_ifs with hc
    · obtain ⟨hI', hx'⟩ := hstep Y x hY hc.1 hc.2
      obtain ⟨h1, h2, h3⟩ := ih _ hI'
      simp only [OracleProg.eval_bind, OracleProg.queries_bind, List.length_cons]
      refine ⟨h1, fun y hy hyj => h2 y ?_ hyj, ?_⟩
      · by_cases hyx : y = x
        · subst hyx; exact Or.inr hx'
        · rcases hy with hy | hy
          · rcases List.mem_cons.1 hy with h | h
            · exact absurd h hyx
            · exact Or.inl h
          · exact Or.inr (hkeep _ _ _ _ hyx hy)
      · have := hcost Y x; nlinarith
    · obtain ⟨h1, h2, h3⟩ := ih Y hY
      refine ⟨h1, fun y hy hyj => h2 y ?_ hyj, ?_⟩
      · rcases hy with hy | hy
        · rcases List.mem_cons.1 hy with h | h
          · subst h; right; by_contra hn; exact hc ⟨hyj, hn⟩
          · exact Or.inl h
        · exact Or.inr hy
      · simp only [List.length_cons]; nlinarith

end CaseB

end EFXMultigraph.S7

open EFXMultigraph in
theorem solution : PolyTimeEFXFrom fun n m I U X => InMainCaseB U X := by
  obtain ⟨A5, p5, hA5⟩ := lemma_7_5
  obtain ⟨C, pC, hC⟩ := choose_poly
  let heoG : ∀ n m : ℕ, (Fin n → Fin n → Finset (Fin m)) → (Fin n → Fin n → Finset (Fin m)) →
      Alloc n m → Fin n → Prop :=
    fun n m a b Y x => ∃ k, k ≠ x ∧ (Y x = a x k ∨ Y x = b k x)
  have h4 : PolyTimeEFXFrom4 (fun n m I U X i j _ _ =>
      InMainCaseB U X ∧ Resents U X j i ∧ I.v j (U.a j i) ≤ I.v j (Aset U X j ∪ X j)) := by
    refine ⟨fun n m Γ a b X i j _ _ => OracleProg.bind
      (S7.fillProg (fun Y x => C n m Γ a b Y x) (heoG n m a b) j (List.finRange n)
        (Function.update X j (X j ∪ S7.AsetG Γ a X j)))
      (fun Y => A5 n m Γ a b Y), Polynomial.X * pC + p5, ?_⟩
    intro n m I U X i j _ _ hI ⟨hB, hji, hval⟩
    have h0 := S7.prepB U hI hB.1 hji hval
    have hfill := S7.fillProg_spec I.v (fun Y x => C n m I.graph U.a U.b Y x) (heoG n m U.a U.b) j
      (fun Y => S7.InvB U Y i j) (pC.eval (n + m))
      (fun Y x hY hxj hx => by
        have := S7.fillB U hY hxj hx (hC n m I U Y x).1
        exact this)
      (fun Y x y B hyx hy => by
        obtain ⟨k, hk, h⟩ := hy
        exact ⟨k, hk, by simp only [Function.update_of_ne hyx]; exact h⟩)
      (fun Y x => (hC n m I U Y x).2)
      (List.finRange n) (Function.update X j (X j ∪ S7.AsetG I.graph U.a X j)) h0
    obtain ⟨hInv, hheo, hq⟩ := hfill
    set Y := (S7.fillProg (fun Y x => C n m I.graph U.a U.b Y x) (heoG n m U.a U.b) j
      (List.finRange n) (Function.update X j (X j ∪ S7.AsetG I.graph U.a X j))).eval I.v with hYdef
    have hpre : IsHeightOne U Y ∧ ∃ s t : Fin n, IsSupportPair U Y s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U Y x) ∧ ∀ y, ¬ Resents U Y s y :=
      ⟨hInv.1, i, j, hInv.2.1, fun x hx => hheo x (Or.inl (List.mem_finRange x)) hx, hInv.2.2.1⟩
    obtain ⟨hE, hc⟩ := hA5 n m I U Y hI hpre
    refine ⟨by simpa [hYdef] using hE, ?_⟩
    simp only [OracleProg.queries_bind, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    rw [← hYdef]
    simp only [List.length_finRange] at hq
    have : n * pC.eval (n + m) ≤ (n + m) * pC.eval (n + m) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4) ?_
  intro n m I U X _ hB
  obtain ⟨i, j, hji, hval⟩ := hB.2.2
  exact ⟨i, j, i, i, hB, hji, hval⟩
