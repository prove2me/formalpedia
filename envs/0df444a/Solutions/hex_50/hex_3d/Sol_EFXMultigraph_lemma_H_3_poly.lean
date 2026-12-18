-- Prove2me | solution 1 for EFXMultigraph.lemma_H_3_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:58:14.209614+00:00
-- url     : https://prove2.me/submissions/8de11a33-1ff9-4401-b9eb-77b46ddf09af

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_02.hex_94.Thm_EFXMultigraph_lemma_2_8
import Theorems.hex_18.hex_66.Thm_EFXMultigraph_observation_2_11
import Theorems.hex_3c.hex_b1.Thm_EFXMultigraph_observation_2_12
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_8d.hex_97.Thm_EFXMultigraph_reduceTrees_poly
import Theorems.hex_90.hex_56.Thm_EFXMultigraph_lemma_4_3g
import Theorems.hex_3e.hex_fb.Thm_EFXMultigraph_reduceTrees_progress_43g
import Theorems.hex_99.hex_70.Thm_EFXMultigraph_lemma_4_6g
import Theorems.hex_aa.hex_3d.Thm_EFXMultigraph_lemma_H_1_poly
import Theorems.hex_91.hex_fc.Thm_EFXMultigraph_lemma_7_5

set_option autoImplicit false
set_option linter.unusedVariables false

open Classical



namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

lemma mem_Eij {Γ : Multigraph n m} {i j : Fin n} {g : Fin m} :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by simp [Multigraph.Eij]

lemma mem_E {Γ : Multigraph n m} {i : Fin n} {g : Fin m} :
    g ∈ Γ.E i ↔ i ∈ Γ.ends g := by simp [Multigraph.E]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp [mem_Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g; simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_sub_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left i j

lemma Eij_sub_E' (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E j := by
  rw [Eij_comm]; exact Eij_sub_E Γ j i

lemma Eij_eq_of_mem {Γ : Multigraph n m} {a b c d : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij a b) (h2 : g ∈ Γ.Eij c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [mem_Eij] at h1 h2; rw [h1] at h2; exact Sym2.eq_iff.1 h2

lemma Eij_right_eq {Γ : Multigraph n m} {i j k : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij i k) : j = k := by
  rcases Eij_eq_of_mem h1 h2 with h | h
  · exact h.2
  · exact h.2.trans h.1

lemma Eij_disj (Γ : Multigraph n m) {i j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) :=
  Finset.disjoint_left.2 fun _ h1 h2 => hjk (Eij_right_eq h1 h2)

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = (Finset.univ.erase i).biUnion (Γ.Eij i) := by
  ext g
  simp only [mem_E, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, mem_Eij]
  constructor
  · intro h
    refine ⟨Sym2.Mem.other h, ?_, (Sym2.other_spec h).symm⟩
    intro he
    apply Γ.loopless g
    have := Sym2.other_spec h
    rw [← this, he]; exact Sym2.mk_isDiag_iff.2 rfl
  · rintro ⟨j, -, hj⟩; rw [hj]; exact Sym2.mem_mk_left i j

section Units

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right

lemma a_sub' (i j : Fin n) : U.a i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact a_sub U i j

lemma b_sub' (i j : Fin n) : U.b i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact b_sub U i j

lemma b_eq (i j : Fin n) : U.b i j = I.graph.Eij i j \ U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_left]
  exact (Finset.sdiff_eq_self_of_disjoint (U.disjoint i j).symm).symm

lemma a_eq (i j : Fin n) : U.a i j = I.graph.Eij i j \ U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_right]
  exact (Finset.sdiff_eq_self_of_disjoint (U.disjoint i j)).symm

/-- the four unit bundles of the block `E_{c,d}` -/
def IsUnitOf (c d : Fin n) (B : Finset (Fin m)) : Prop :=
  B = U.a c d ∨ B = U.b c d ∨ B = U.a d c ∨ B = U.b d c

lemma IsUnitOf.symm {c d : Fin n} {B : Finset (Fin m)} (h : IsUnitOf U c d B) :
    IsUnitOf U d c B := by
  unfold IsUnitOf at *; tauto

lemma IsUnitOf.sub {c d : Fin n} {B : Finset (Fin m)} (h : IsUnitOf U c d B) :
    B ⊆ I.graph.Eij c d := by
  rcases h with h | h | h | h <;> subst h
  · exact a_sub U c d
  · exact b_sub U c d
  · exact a_sub' U d c
  · exact b_sub' U d c

lemma v_b_le_a (i j : Fin n) : I.v i (U.b i j) ≤ I.v i (U.a i j) := U.a_ge_b i j
lemma v_aji_le (i j : Fin n) : I.v i (U.a j i) ≤ I.v i (U.a i j) :=
  le_trans (le_max_left _ _) (U.balanced i j).1
lemma v_bji_le (i j : Fin n) : I.v i (U.b j i) ≤ I.v i (U.a i j) :=
  le_trans (le_max_right _ _) (U.balanced i j).1
lemma v_bij_le_aji (i j : Fin n) : I.v i (U.b i j) ≤ I.v i (U.a j i) :=
  le_trans (U.balanced i j).2 (min_le_left _ _)
lemma v_bij_le_bji (i j : Fin n) : I.v i (U.b i j) ≤ I.v i (U.b j i) :=
  le_trans (U.balanced i j).2 (min_le_right _ _)

lemma v_unit_le {c d : Fin n} {B : Finset (Fin m)} (h : IsUnitOf U c d B) :
    I.v c (B) ≤ I.v c (U.a c d) := by
  rcases h with h | h | h | h <;> subst h
  · exact le_rfl
  · exact v_b_le_a U c d
  · exact v_aji_le U c d
  · exact v_bji_le U c d

end Units

section Blockwise

variable {I : MultigraphInstance n m}

lemma v_mono (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T :=
  I.mono i S T h

lemma v_empty_le (i : Fin n) (S : Finset (Fin m)) : I.v i ∅ ≤ I.v i S :=
  I.mono i ∅ S (Finset.empty_subset S)

/-- Iterated Observation 2.1 over the blocks `E_{x,j}`. -/
lemma blockwise (hI : I.Cancelable) (x : Fin n) (J : Finset (Fin n))
    (S T : Fin n → Finset (Fin m))
    (hS : ∀ j ∈ J, S j ⊆ I.graph.Eij x j) (hT : ∀ j ∈ J, T j ⊆ I.graph.Eij x j)
    (hle : ∀ j ∈ J, I.v x (S j) ≤ I.v x (T j)) :
    I.v x (J.biUnion S) ≤ I.v x (J.biUnion T) := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    apply observation_2_1 I.toFairDivisionInstance x (hI x)
    · exact hle j (Finset.mem_insert_self j J)
    · exact ih (fun k hk => hS k (Finset.mem_insert_of_mem hk))
        (fun k hk => hT k (Finset.mem_insert_of_mem hk))
        (fun k hk => hle k (Finset.mem_insert_of_mem hk))
    · rw [Finset.disjoint_left]
      intro g hg hg2
      have hgj : g ∈ I.graph.Eij x j := by
        rcases Finset.mem_union.1 hg with h | h
        · exact hS j (Finset.mem_insert_self j J) h
        · exact hT j (Finset.mem_insert_self j J) h
      have : ∃ k ∈ J, g ∈ I.graph.Eij x k := by
        rcases Finset.mem_union.1 hg2 with h | h
        · obtain ⟨k, hk, hgk⟩ := Finset.mem_biUnion.1 h
          exact ⟨k, hk, hS k (Finset.mem_insert_of_mem hk) hgk⟩
        · obtain ⟨k, hk, hgk⟩ := Finset.mem_biUnion.1 h
          exact ⟨k, hk, hT k (Finset.mem_insert_of_mem hk) hgk⟩
      obtain ⟨k, hk, hgk⟩ := this
      have := Eij_right_eq hgj hgk
      subst this; exact hj hk

lemma v_eq_blocks (x : Fin n) (Z : Finset (Fin m)) :
    I.v x Z = I.v x ((Finset.univ.erase x).biUnion fun j => Z ∩ I.graph.Eij x j) := by
  rw [I.supported x Z]
  congr 1
  rw [E_eq_biUnion, Finset.inter_biUnion]

/-- No envy through blocks: if every block of `Z` is dominated by a block `T j` and the union of
the `T j` is worth at most `w` for `x`, then `Z` is worth at most `w` for `x`. -/
lemma le_of_blocks (hI : I.Cancelable) (x : Fin n) (Z : Finset (Fin m))
    (T : Fin n → Finset (Fin m)) (hT : ∀ j, j ≠ x → T j ⊆ I.graph.Eij x j)
    (hle : ∀ j, j ≠ x → I.v x (Z ∩ I.graph.Eij x j) ≤ I.v x (T j)) (w : ℝ)
    (hw : I.v x ((Finset.univ.erase x).biUnion T) ≤ w) : I.v x Z ≤ w := by
  rw [v_eq_blocks x Z]
  refine le_trans (blockwise hI x _ _ T (fun j _ => Finset.inter_subset_right)
    (fun j hj => hT j (Finset.ne_of_mem_erase hj)) (fun j hj => hle j (Finset.ne_of_mem_erase hj))) hw

end Blockwise

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-! ## The dumping allocation of Lemma H.1 -/

/-- the parent of a resented agent (some agent resenting her) -/
noncomputable def par (R : Fin n → Fin n → Prop) (y : Fin n) : Fin n :=
  if h : ∃ z, R z y then h.choose else y

/-- a root different from `s` that resents somebody (exists when main case D does not apply) -/
noncomputable def rstar (R : Fin n → Fin n → Prop) (s : Fin n) : Fin n :=
  if h : ∃ z, z ≠ s ∧ ∃ w, R z w then h.choose else s

/-- the receiver of the good `g ∈ E_{x,y}` in the dumping phase -/
noncomputable def own (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (s : Fin n) (R : Fin n → Fin n → Prop) (x y : Fin n) (g : Fin m) : Fin n :=
  if ¬ (∃ z, R z x) ∧ ¬ (∃ z, R z y) then
    (if (X x ∩ Γ.Eij x y).Nonempty then (if g ∈ X x then x else y)
     else if (X y ∩ Γ.Eij x y).Nonempty then (if g ∈ X y then y else x)
     else (if g ∈ a x y then x else y))
  else if ¬ (∃ z, R z x) then
    (if par R y = x then (if g ∈ a y x then y else x) else (if g ∈ a x y then x else par R y))
  else if ¬ (∃ z, R z y) then
    (if par R x = y then (if g ∈ a x y then x else y) else (if g ∈ a y x then y else par R x))
  else
    (if par R x = par R y then
       (if par R x = s then (if g ∈ a x y then s else rstar R s)
        else (if g ∈ a x y then par R x else s))
     else if par R x ≠ s then (if g ∈ a x y then s else par R x)
     else (if g ∈ a y x then s else par R y))

noncomputable def owner (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (s : Fin n) (R : Fin n → Fin n → Prop) (g : Fin m) : Fin n :=
  own Γ a X s R (Quot.out (Γ.ends g)).1 (Quot.out (Γ.ends g)).2 g

noncomputable def dumpAlloc (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (s : Fin n) (R : Fin n → Fin n → Prop) : Alloc n m :=
  fun z => Finset.univ.filter fun g => owner Γ a X s R g = z

lemma mem_dump {Γ : Multigraph n m} {a : Fin n → Fin n → Finset (Fin m)} {X : Alloc n m}
    {s : Fin n} {R : Fin n → Fin n → Prop} {z : Fin n} {g : Fin m} :
    g ∈ dumpAlloc Γ a X s R z ↔ owner Γ a X s R g = z := by
  simp [dumpAlloc]

lemma owner_cases {Γ : Multigraph n m} {a : Fin n → Fin n → Finset (Fin m)} {X : Alloc n m}
    {s : Fin n} {R : Fin n → Fin n → Prop} {c d : Fin n} :
    ∃ c' d', ((c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c)) ∧
      ∀ g ∈ Γ.Eij c d, owner Γ a X s R g = own Γ a X s R c' d' g := by
  refine ⟨(Quot.out (s(c, d) : Sym2 (Fin n))).1, (Quot.out (s(c, d) : Sym2 (Fin n))).2, ?_, ?_⟩
  · have h := Quot.out_eq (s(c, d) : Sym2 (Fin n))
    have h2 : s((Quot.out (s(c, d) : Sym2 (Fin n))).1, (Quot.out (s(c, d) : Sym2 (Fin n))).2) =
        s(c, d) := h
    exact Sym2.eq_iff.1 h2
  · intro g hg
    rw [mem_Eij] at hg
    simp only [owner, hg]

/-! ## Structural facts about simple height-one allocations -/

section Facts

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma par_spec {y : Fin n} (hy : IsResented U X y) : Resents U X (par (Resents U X) y) y := by
  have hy' : ∃ z, Resents U X z y := hy
  unfold par; rw [dif_pos hy']; exact hy'.choose_spec

lemma par_ne {y : Fin n} (hy : IsResented U X y) : par (Resents U X) y ≠ y :=
  (par_spec U X hy).1

lemma par_root (hX : IsHeightOne U X) {y : Fin n} (hy : IsResented U X y) :
    ¬ IsResented U X (par (Resents U X) y) := by
  rintro ⟨z, hz⟩; exact hX.2 _ _ _ hz (par_spec U X hy)

lemma X_child (hX : IsHeightOne U X) {y : Fin n} (hy : IsResented U X y) :
    X y = U.a y (par (Resents U X) y) :=
  hX.1.2.2.2 _ _ (par_spec U X hy)

lemma child_leaf (hX : IsHeightOne U X) {y : Fin n} (hy : IsResented U X y) (w : Fin n) :
    ¬ Resents U X y w := by
  intro h; obtain ⟨z, hz⟩ := hy; exact hX.2 _ _ _ hz h

lemma resenter_root (hX : IsHeightOne U X) {y w : Fin n} (h : Resents U X y w) :
    ¬ IsResented U X y := by
  rintro ⟨z, hz⟩; exact hX.2 _ _ _ hz h

lemma par_eq (hI : I.Cancelable) (hX : IsBasic U X) {y z : Fin n} (h : Resents U X z y) :
    par (Resents U X) y = z :=
  observation_2_12 I hI U X hX y _ _ (par_spec U X ⟨z, h⟩) h

/-- every bundle of a simple allocation lies in one block and is a unit bundle of it -/
lemma bundle_block (hX : IsSimple U X) (c : Fin n) :
    X c = ∅ ∨ ∃ w, w ≠ c ∧ X c ⊆ I.graph.Eij c w ∧ IsUnitOf U c w (X c) := by
  rcases hX.2 c with h | ⟨w, hw, h | h⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, hw, h ▸ a_sub U c w, Or.inl h⟩
  · exact Or.inr ⟨w, hw, h ▸ b_sub' U w c, Or.inr (Or.inr (Or.inr h))⟩

lemma bundle_in_block (hX : IsSimple U X) {c d : Fin n} (h : (X c ∩ I.graph.Eij c d).Nonempty) :
    X c ⊆ I.graph.Eij c d ∧ IsUnitOf U c d (X c) := by
  rcases bundle_block U X hX c with h0 | ⟨w, hw, hsub, hu⟩
  · rw [h0] at h; simp at h
  · obtain ⟨g, hg⟩ := h
    have := Eij_right_eq (hsub (Finset.mem_inter.1 hg).1) (Finset.mem_inter.1 hg).2
    subst this; exact ⟨hsub, hu⟩

lemma holder_end (hX : IsOrientation I.graph X) {z c d : Fin n} {g : Fin m} (hz : g ∈ X z)
    (hg : g ∈ I.graph.Eij c d) : z = c ∨ z = d := by
  have h1 := hX.2 z hz
  rw [mem_E] at h1; rw [mem_Eij] at hg; rw [hg] at h1
  exact Sym2.mem_iff.1 h1

lemma X_disj (hX : IsOrientation I.graph X) {c d : Fin n} (h : c ≠ d) : Disjoint (X c) (X d) :=
  hX.1 h

lemma mem_allocated {g : Fin m} : g ∈ allocated X ↔ ∃ z, g ∈ X z := by
  simp [allocated]

end Facts

end PKG_H
end EFXMultigraph




namespace EFXMultigraph.HS2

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


end EFXMultigraph.HS2

namespace EFXMultigraph.HS2

variable {n m : ℕ} {I : MultigraphInstance n m}

lemma holds_of_form (U : UnitBundles I) (x : Fin n) (S : Finset (Fin m))
    (hS : S = ∅ ∨ ∃ l, S = U.a x l ∨ S = U.b l x) (j : Fin n) :
    S ∩ I.graph.Eij x j = U.a x j ∨ S ∩ I.graph.Eij x j = U.b j x ∨
      S ∩ I.graph.Eij x j = ∅ := by
  rcases hS with h | ⟨l, h | h⟩
  · right; right; rw [h, Finset.empty_inter]
  · by_cases hlj : l = j
    · left; rw [h, hlj]; exact Finset.inter_eq_left.2 (a_sub U x j)
    · right; right; rw [h]
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (a_sub U x l) (Eij_disj I.graph x hlj))
  · by_cases hlj : l = j
    · right; left; rw [h, hlj]; exact Finset.inter_eq_left.2 (b_sub' U j x)
    · right; right; rw [h]
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (b_sub' U l x) (Eij_disj I.graph x hlj))

/-- In a unitary orientation, `x → y` forces `a_{x,y}` and `a_{y,x}` to share a good. -/
lemma resent_meet (U : UnitBundles I) (X : Alloc n m)
    (hOU : IsOrientation I.graph X ∧ IsUnitary U X)
    {x y : Fin n} (hr : Resents U X x y) : ¬ Disjoint (U.a x y) (U.a y x) := by
  intro hd
  have hsub : U.a x y ⊆ U.b y x := by
    intro g hg
    have hgE : g ∈ I.graph.Eij y x := a_sub' U x y hg
    rw [← U.cover y x] at hgE
    rcases Finset.mem_union.1 hgE with h | h
    · exact absurd h (Finset.disjoint_left.1 hd hg)
    · exact h
  exact absurd hr.2 (not_lt.2 (le_trans (mono I x hsub) (lemma25 U X hOU y x).1))

/-- `Choose(x)` dominates every unallocated unit bundle when `x` holds nothing and the other
agents satisfy the unit condition towards `x`. -/
lemma choose_dom (U : UnitBundles I) {Y : Alloc n m} (hYE : ∀ k, Y k ⊆ I.graph.E k)
    {x : Fin n} (hx : Y x = ∅)
    (hH : ∀ j, j ≠ x → Y j ∩ I.graph.Eij j x = U.a j x ∨ Y j ∩ I.graph.Eij j x = U.b x j ∨
      Y j ∩ I.graph.Eij j x = ∅)
    {B : Finset (Fin m)} (hB : IsChoose U Y x B) (C : Finset (Fin m)) (hC : U.IsUnit C)
    (hCd : Disjoint C (allocated Y)) : I.v x C ≤ I.v x B := by
  have hmax : ∀ C', FreeCandidate U Y x C' → I.v x C' ≤ I.v x B :=
    fun C' hC' => (hB.1 ⟨C', hC'⟩).2 C' hC'
  have holder : ∀ i j w g, g ∈ I.graph.Eij i j → g ∈ Y w → w = i ∨ w = j := by
    intro i j w g hg hw
    by_contra h; push Not at h
    exact Finset.disjoint_left.1 (Eij_inter_E_of_ne I.graph h.1 h.2) hg (hYE w hw)
  have notfree : ∀ j, j ≠ x → ¬ Disjoint (U.a x j) (allocated Y) →
      Y j ∩ I.graph.Eij j x = U.a j x ∧ ∃ g, g ∈ U.a j x ∧ g ∈ Y j := by
    intro j hj h
    obtain ⟨g, hga, hgal⟩ := Finset.not_disjoint_iff.1 h
    simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hgal
    obtain ⟨w, hw⟩ := hgal
    have hgE := a_sub U x j hga
    rcases holder _ _ w g hgE hw with h' | h'
    · rw [h', hx] at hw; simp at hw
    · rw [h'] at hw
      have hgin : g ∈ Y j ∩ I.graph.Eij j x := Finset.mem_inter.2 ⟨hw, by rw [Eij_comm]; exact hgE⟩
      rcases hH j hj with h'' | h'' | h''
      · rw [h''] at hgin; exact ⟨h'', g, hgin, hw⟩
      · rw [h''] at hgin; exact absurd hgin (Finset.disjoint_left.1 (U.disjoint x j) hga)
      · rw [h''] at hgin; simp at hgin
  obtain ⟨k, l, hkl, hC'⟩ := hC
  by_cases hk : x = k
  · subst hk
    rcases hC' with h | h
    · rw [h]; exact hmax _ ⟨⟨l, Ne.symm hkl, Or.inl rfl⟩, h ▸ hCd⟩
    · rw [h]
      by_cases hfa : Disjoint (U.a x l) (allocated Y)
      · exact le_trans (le_aij U x l).2.2 (hmax _ ⟨⟨l, Ne.symm hkl, Or.inl rfl⟩, hfa⟩)
      · obtain ⟨hYl, _⟩ := notfree l (Ne.symm hkl) hfa
        have hbfree : Disjoint (U.b l x) (allocated Y) := by
          rw [Finset.disjoint_left]
          intro g hgb hgal
          simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hgal
          obtain ⟨w, hw⟩ := hgal
          have hgE := b_sub U l x hgb
          rcases holder _ _ w g hgE hw with h' | h'
          · rw [h'] at hw
            have hgin : g ∈ Y l ∩ I.graph.Eij l x := Finset.mem_inter.2 ⟨hw, hgE⟩
            rw [hYl] at hgin
            exact Finset.disjoint_left.1 (U.disjoint l x) hgin hgb
          · rw [h', hx] at hw; simp at hw
        exact le_trans (bij_le U x l).2 (hmax _ ⟨⟨l, Ne.symm hkl, Or.inr rfl⟩, hbfree⟩)
  by_cases hl : x = l
  · subst hl
    rcases hC' with h | h
    · rw [h]
      by_cases hfa : Disjoint (U.a x k) (allocated Y)
      · exact le_trans (le_aij U x k).1 (hmax _ ⟨⟨k, hkl, Or.inl rfl⟩, hfa⟩)
      · obtain ⟨_, g, hg1, hg2⟩ := notfree k hkl hfa
        exact absurd (mem_allocated hg2) (Finset.disjoint_left.1 hCd (h ▸ hg1))
    · rw [h]; exact hmax _ ⟨⟨k, hkl, Or.inr rfl⟩, h ▸ hCd⟩
  · have hCE : C ⊆ I.graph.Eij k l := by
      rcases hC' with h | h <;> rw [h]
      · exact a_sub U k l
      · exact b_sub U k l
    exact v_of_disj I x _ (Finset.disjoint_of_subset_left hCE (Eij_inter_E_of_ne I.graph hk hl))

end EFXMultigraph.HS2

namespace EFXMultigraph.HS7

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

end EFXMultigraph.HS7
namespace EFXMultigraph.HS7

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

end EFXMultigraph.HS7





namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-- an agent `w ≠ x` maximizing `f` (`x` itself if there is none) -/
noncomputable def amax (f : Fin n → ℝ) (x : Fin n) : Fin n :=
  if h : (Finset.univ.erase x).Nonempty then
    Classical.choose (Finset.exists_max_image (Finset.univ.erase x) f h)
  else x

lemma amax_spec (f : Fin n → ℝ) (x w : Fin n) (hw : w ≠ x) :
    amax f x ≠ x ∧ ∀ w', w' ≠ x → f w' ≤ f (amax f x) := by
  have h : (Finset.univ.erase x).Nonempty := ⟨w, Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩⟩
  have hs := Classical.choose_spec (Finset.exists_max_image (Finset.univ.erase x) f h)
  unfold amax; rw [dif_pos h]
  exact ⟨(Finset.mem_erase.1 hs.1).1,
    fun w' hw' => hs.2 w' (Finset.mem_erase.2 ⟨hw', Finset.mem_univ _⟩)⟩

lemma amax_congr (f g : Fin n → ℝ) (x : Fin n) (h : ∀ w, f w = g w) : amax f x = amax g x := by
  have : f = g := funext h
  rw [this]

/-- fill every empty agent `y ∉ {c, e}` with `a_{y,c}` -/
noncomputable def fillA (a : Fin n → Fin n → Finset (Fin m)) (Z : Alloc n m) (c e : Fin n) :
    Alloc n m :=
  fun y => if Z y = ∅ ∧ y ≠ c ∧ y ≠ e then a y c else Z y

section Fill

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma fill_ge (Z : Alloc n m) (c e y : Fin n) : Z y ⊆ fillA U.a Z c e y := by
  unfold fillA; split_ifs with h
  · rw [h.1]; exact Finset.empty_subset _
  · exact subset_refl _

lemma fill_of_ne (Z : Alloc n m) (c e y : Fin n) (h : (Z y).Nonempty) :
    fillA U.a Z c e y = Z y := by
  unfold fillA; rw [if_neg]; rintro ⟨h1, -⟩; rw [h1] at h; simp at h

lemma fill_e (Z : Alloc n m) (c e : Fin n) : fillA U.a Z c e e = Z e := by
  unfold fillA; rw [if_neg]; rintro ⟨-, -, h⟩; exact h rfl

lemma fill_c (Z : Alloc n m) (c e : Fin n) : fillA U.a Z c e c = Z c := by
  unfold fillA; rw [if_neg]; rintro ⟨-, h, -⟩; exact h rfl

lemma fill_empty (Z : Alloc n m) (c e y : Fin n) (h : Z y = ∅) (hc : y ≠ c) (he : y ≠ e) :
    fillA U.a Z c e y = U.a y c := by
  unfold fillA; rw [if_pos ⟨h, hc, he⟩]

lemma fill_cases (Z : Alloc n m) (c e y : Fin n) :
    fillA U.a Z c e y = Z y ∨ (Z y = ∅ ∧ y ≠ c ∧ y ≠ e ∧ fillA U.a Z c e y = U.a y c) := by
  unfold fillA; split_ifs with h
  · exact Or.inr ⟨h.1, h.2.1, h.2.2, rfl⟩
  · exact Or.inl rfl

lemma fill_orient (Z : Alloc n m) (hZ : IsOrientation I.graph Z) (c d e : Fin n)
    (hcd : Z c ⊆ I.graph.Eij c d) (hdc : d ≠ c) (hd : (Z d).Nonempty) :
    IsOrientation I.graph (fillA U.a Z c e) := by
  have hdy : ∀ y, Z y = ∅ → d ≠ y := by
    rintro y hy rfl; rw [hy] at hd; simp at hd
  -- a filled bundle is disjoint from every unchanged bundle of another agent
  have key : ∀ y z, y ≠ z → Z y = ∅ → y ≠ c → Disjoint (U.a y c) (Z z) := by
    intro y z hyz hy hyc
    by_cases hzc : z = c
    · subst hzc
      refine Finset.disjoint_of_subset_left (a_sub' U y z) (Finset.disjoint_of_subset_right hcd ?_)
      exact Eij_disj I.graph (fun h => hdy y hy h.symm)
    · exact Finset.disjoint_of_subset_left (a_sub U y c)
        ((HS2.Eij_inter_E_of_ne I.graph (Ne.symm hyz) hzc).mono_right (hZ.2 z))
  refine ⟨?_, ?_⟩
  · intro y z hyz
    show Disjoint (fillA U.a Z c e y) (fillA U.a Z c e z)
    rcases fill_cases U Z c e y with hy | ⟨hy0, hyc, -, hy⟩ <;>
      rcases fill_cases U Z c e z with hz | ⟨hz0, hzc, -, hz⟩ <;> rw [hy, hz]
    · exact hZ.1 hyz
    · exact (key z y (Ne.symm hyz) hz0 hzc).symm
    · exact key y z hyz hy0 hyc
    · exact Finset.disjoint_of_subset_left (a_sub' U y c)
        (Finset.disjoint_of_subset_right (a_sub' U z c) (Eij_disj I.graph hyz))
  · intro y
    rcases fill_cases U Z c e y with hy | ⟨-, -, -, hy⟩ <;> rw [hy]
    · exact hZ.2 y
    · exact (a_sub U y c).trans (Eij_sub_E I.graph y c)

lemma update_orient (Z : Alloc n m) (hZ : IsOrientation I.graph Z) (y : Fin n)
    (S : Finset (Fin m)) (hS : S ⊆ I.graph.E y) (hd : ∀ z, z ≠ y → Disjoint S (Z z)) :
    IsOrientation I.graph (Function.update Z y S) := by
  refine ⟨?_, ?_⟩
  · intro u w huw
    show Disjoint (Function.update Z y S u) (Function.update Z y S w)
    by_cases hu : u = y
    · subst hu
      rw [Function.update_self, Function.update_of_ne (Ne.symm huw)]
      exact hd w (Ne.symm huw)
    · by_cases hw : w = y
      · subst hw; rw [Function.update_self, Function.update_of_ne hu]; exact (hd u hu).symm
      · rw [Function.update_of_ne hu, Function.update_of_ne hw]; exact hZ.1 huw
  · intro u
    by_cases hu : u = y
    · subst hu; rw [Function.update_self]; exact hS
    · rw [Function.update_of_ne hu]; exact hZ.2 u

lemma free_of_ends {Z : Alloc n m} (hO : IsOrientation I.graph Z) {p q : Fin n}
    {S : Finset (Fin m)} (hS : S ⊆ I.graph.Eij p q) (hp : Disjoint S (Z p))
    (hq : Disjoint S (Z q)) : Disjoint S (allocated Z) := by
  rw [Finset.disjoint_left]; intro g hg hgA
  rw [HS7.mem_allocated] at hgA; obtain ⟨z, hz⟩ := hgA
  rcases HS7.holder hO (hS hg) hz with rfl | rfl
  · exact Finset.disjoint_left.1 hp hg hz
  · exact Finset.disjoint_left.1 hq hg hz

lemma alloc_mono {Z Y : Alloc n m} (h : ∀ z, Z z ⊆ Y z) : allocated Z ⊆ allocated Y := by
  intro g hg; rw [HS7.mem_allocated] at hg ⊢; obtain ⟨z, hz⟩ := hg; exact ⟨z, h z hz⟩

end Fill

section Gen

variable {I : MultigraphInstance n m} (U : UnitBundles I)

/-- Basicness of an updated allocation: all new resentment comes from `h0`, pointing to agents
holding `a_{w,h0}`, and `h0` is non-resented. -/
theorem basic_of (hI : I.Cancelable) {X Y : Alloc n m} (hX : IsHeightOne U X) (h0 : Fin n)
    (hO : IsOrientation I.graph Y) (hU : IsUnitary U Y)
    (hR : ∀ u w, u ≠ h0 → Resents U Y u w → Resents U X u w)
    (hT : ∀ u w, u ≠ h0 → Resents U Y u w → Y w = X w)
    (hH : ∀ w, Resents U Y h0 w → Y w = U.a w h0)
    (hN : ∀ u, ¬ Resents U Y u h0) :
    IsBasic U Y ∧ ∀ x y z, Resents U Y x y → Resents U Y y z → x = h0 := by
  have hXb : IsBasic U X := hX.1
  have hf : ∀ u w, Resents U Y u w →
      (fun u => if u = h0 then 3 else if IsResented U X u then 1 else 2) w <
        (fun u => if u = h0 then (3 : ℕ) else if IsResented U X u then 1 else 2) u := by
    intro u w h
    have hw0 : w ≠ h0 := by rintro rfl; exact hN u h
    dsimp only
    by_cases hu : u = h0
    · rw [if_pos hu, if_neg hw0]; split_ifs <;> omega
    · have hX' := hR u w hu h
      have hun : ¬ IsResented U X u := by
        rintro ⟨z, hz⟩; exact hX.2 z u w hz hX'
      have hwr : IsResented U X w := ⟨u, hX'⟩
      rw [if_neg hu, if_neg hw0, if_neg hun, if_pos hwr]
      omega
  have hin : ∀ w u u', Resents U Y u w → Resents U Y u' w → u = u' := by
    intro w u u' h h'
    have key : ∀ u u', u = h0 → u' ≠ h0 → Resents U Y u w → Resents U Y u' w → False := by
      intro u u' hu hu' h h'
      subst hu
      have hYw := hH w h
      have hX' := hR u' w hu' h'
      have hXw : X w = U.a w u' := hXb.2.2.2 u' w hX'
      have hTw := hT u' w hu' h'
      have hae : U.a w u = U.a w u' := by rw [← hYw, hTw, hXw]
      have hemp : U.a w u = ∅ := HS7.a_eq_empty U (Ne.symm hu') hae
      exact HS7.no_resent_empty U hO hU hYw hemp h
    by_cases hu : u = h0
    · by_cases hu' : u' = h0
      · rw [hu, hu']
      · exact (key u u' hu hu' h h').elim
    · by_cases hu' : u' = h0
      · exact (key u' u hu' hu h' h).elim
      · exact observation_2_12 I hI U X hXb w u u' (hR u w hu h) (hR u' w hu' h')
  refine ⟨⟨hO, hU, ⟨HS7.acyc_of_rank _ hf hin, fun u w h h' => ?_⟩, fun i j h => ?_⟩, ?_⟩
  · have h1 := hf u w h; have h2 := hf w u h'; omega
  · by_cases hi : i = h0
    · subst hi; exact hH j h
    · rw [hT i j hi h]; exact hXb.2.2.2 i j (hR i j hi h)
  · intro x y z hxy hyz
    by_contra hx
    have hy : y ≠ h0 := by rintro rfl; exact hN x hxy
    exact hX.2 x y z (hR x y hx hxy) (hR y z hy hyz)

/-- second half of unitarity for an agent whose bundle did not get worse -/
lemma unitB {X : Alloc n m} (hOX : IsOrientation I.graph X) (hUX : IsUnitary U X)
    {Z Y : Alloc n m} (hZY : ∀ z, Z z ⊆ Y z) (u : Fin n) (hu : I.v u (X u) ≤ I.v u (Y u))
    (hk : ∀ k, k ≠ u → (X u ∩ I.graph.Eij u k ⊆ Z u ∧ X k ∩ I.graph.Eij u k ⊆ Z k) ∨
      I.v u (U.a u k) ≤ I.v u (Y u)) :
    ∀ C, U.IsUnit C → Disjoint C (allocated Y) → I.v u C ≤ I.v u (Y u) := by
  apply HS7.unitary2_of U
  intro k hku
  rcases hk k hku with ⟨h1, h2⟩ | h
  · right
    intro C hC hd hCk
    have hdZ : Disjoint C (allocated Z) := Finset.disjoint_of_subset_right (alloc_mono hZY) hd
    have hdX := HS7.free_transfer hOX hC h1 h2 hdZ
    have hunit : U.IsUnit C := by
      rcases hCk with h | h | h | h
      · exact ⟨u, k, hku.symm, Or.inl h⟩
      · exact ⟨u, k, hku.symm, Or.inr h⟩
      · exact ⟨k, u, hku, Or.inl h⟩
      · exact ⟨k, u, hku, Or.inr h⟩
    exact ((hUX u).2 C hunit hdX).trans hu
  · left; exact h

lemma topB {Y : Alloc n m} (u : Fin n) (h : ∀ w, w ≠ u → I.v u (U.a u w) ≤ I.v u (Y u)) :
    ∀ C, U.IsUnit C → Disjoint C (allocated Y) → I.v u C ≤ I.v u (Y u) :=
  HS7.unitary2_of U (fun k hk => Or.inl (h k hk))

lemma a_ne_empty_of_resents {X : Alloc n m} {u w : Fin n} (h : Resents U X u w) :
    (U.a u w).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro he
  have := h.2; rw [he] at this
  exact absurd this (not_lt.2 (v_empty_le _ _))

/-- the bundle of a resented agent of a basic allocation is nonempty -/
lemma resented_nonempty {X : Alloc n m} (hX : IsBasic U X) {u w : Fin n} (h : Resents U X u w) :
    (X w).Nonempty := by
  have hXw := hX.2.2.2 u w h
  rw [Finset.nonempty_iff_ne_empty]; intro he
  exact HS7.no_resent_empty U hX.1 hX.2.1 hXw (hXw ▸ he) h

end Gen

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-- `x ← a_{x,r}`, `r ← ∅` (before `r ← Choose(r)`) -/
noncomputable def takeA (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (x r : Fin n) :
    Alloc n m :=
  Function.update (Function.update X x (a x r)) r ∅

/-- the allocation after `r ← B` and filling empty agents with `a_{y,c}` -/
noncomputable def takeF (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (x r c : Fin n)
    (B : Finset (Fin m)) : Alloc n m :=
  fillA a (Function.update (takeA a X x r) r B) c r

lemma sub_alloc (Z : Alloc n m) (z : Fin n) : Z z ⊆ allocated Z :=
  Finset.subset_biUnion_of_mem _ (Finset.mem_univ z)

section Take

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

theorem take_main (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (x r c d : Fin n)
    (hxr : Resents U X x r) (hmax : ∀ w, w ≠ x → I.v x (U.a x w) ≤ I.v x (U.a x r))
    (hcr : c ≠ r) (hcx : c ≠ x) (hc : (X c).Nonempty) (hcd : X c ⊆ I.graph.Eij c d)
    (hdc : d ≠ c) (hdr : d ≠ r) (hdx : d ≠ x) (hd : (X d).Nonempty)
    (he : ∀ u, u ≠ x → u ≠ r → (X x ∩ I.graph.Eij x u).Nonempty →
      I.v u (U.a u x) ≤ I.v u (X u))
    (B : Finset (Fin m)) (hB : IsChoose U (takeA U.a X x r) r B) :
    IsBasic U (takeF U.a X x r c B) ∧
    (∀ a' b' c', Resents U (takeF U.a X x r c B) a' b' →
      Resents U (takeF U.a X x r c B) b' c' → a' = r) ∧
    (∀ u, ¬ Resents U (takeF U.a X x r c B) u r) ∧
    takeF U.a X x r c B x = U.a x r ∧
    (∀ y, ¬ Resents U (takeF U.a X x r c B) x y) ∧
    (∀ z, z ≠ x → z ≠ r → (X z).Nonempty → takeF U.a X x r c B z = X z) ∧
    (∀ z, z ≠ x → HoldsExactlyOneUnit U (takeF U.a X x r c B) z) ∧
    (∀ u w, u ≠ r → Resents U (takeF U.a X x r c B) u w → Resents U X u w) ∧
    (∀ w, Resents U (takeF U.a X x r c B) r w → takeF U.a X x r c B w = U.a w r) ∧
    (∀ w, w ≠ r → w ≠ x → Disjoint (X w) (U.a r w) →
      I.v r (U.a r w) ≤ I.v r (takeF U.a X x r c B r)) := by
  have hXs : IsSimple U X := hX.1
  have hXb0 : IsBasic U X := hX.1.1
  have hH1 : IsHeightOne U X := hX.2
  have hO : IsOrientation I.graph X := hXb0.1
  have hUX : IsUnitary U X := hXb0.2.1
  have hxr' : x ≠ r := hxr.1
  have hXr : X r = U.a r x := hXb0.2.2.2 x r hxr
  have hxnr : ¬ IsResented U X x := fun ⟨z, hz⟩ => hH1.2 z x r hz hxr
  have hane : (U.a x r).Nonempty := a_ne_empty_of_resents U hxr
  set Xa := takeA U.a X x r with hXa
  set Xb := Function.update Xa r B with hXbdef
  set Xf := takeF U.a X x r c B with hXf
  have hXfb : Xf = fillA U.a Xb c r := rfl
  have hXa_x : Xa x = U.a x r := by
    rw [hXa, takeA, Function.update_of_ne hxr', Function.update_self]
  have hXa_r : Xa r = ∅ := by rw [hXa, takeA, Function.update_self]
  have hXa_z : ∀ z, z ≠ x → z ≠ r → Xa z = X z := by
    intro z hzx hzr
    rw [hXa, takeA, Function.update_of_ne hzr, Function.update_of_ne hzx]
  -- orientation of `Xa`
  have hOa : IsOrientation I.graph Xa := by
    have h1 : IsOrientation I.graph (Function.update X r ∅) :=
      update_orient X hO r ∅ (Finset.empty_subset _) (fun _ _ => Finset.disjoint_empty_left _)
    have h2 := update_orient _ h1 x (U.a x r) ((a_sub U x r).trans (Eij_sub_E _ x r))
      (fun z hz => by
        by_cases hzr : z = r
        · subst hzr; rw [Function.update_self]; exact Finset.disjoint_empty_right _
        · rw [Function.update_of_ne hzr]
          exact Finset.disjoint_of_subset_left (a_sub U x r)
            ((HS2.Eij_inter_E_of_ne I.graph hz hzr).mono_right (hO.2 z)))
    have : Xa = Function.update (Function.update X r ∅) x (U.a x r) := by
      rw [hXa, takeA, Function.update_comm hxr']
    rw [this]; exact h2
  -- unit condition of `Xa` towards `r`
  have hHa : ∀ j, j ≠ r → Xa j ∩ I.graph.Eij j r = U.a j r ∨ Xa j ∩ I.graph.Eij j r = U.b r j ∨
      Xa j ∩ I.graph.Eij j r = ∅ := by
    intro j hj
    by_cases hjx : j = x
    · subst hjx; left; rw [hXa_x]; exact Finset.inter_eq_left.2 (a_sub U j r)
    · rw [hXa_z j hjx hj]; exact (hUX j).1 r (Ne.symm hj)
  -- a candidate exists, so `B` is a free candidate
  have hcand : FreeCandidate U Xa r (U.b x r) :=
    ⟨⟨x, hxr', Or.inr rfl⟩, free_of_ends hOa (b_sub U x r)
      (by rw [hXa_x]; exact (U.disjoint x r).symm)
      (by rw [hXa_r]; exact Finset.disjoint_empty_right _)⟩
  have hBc : FreeCandidate U Xa r B := (hB.1 ⟨_, hcand⟩).1
  have hBmax : ∀ C, FreeCandidate U Xa r C → I.v r C ≤ I.v r B :=
    fun C hC => (hB.1 ⟨_, hcand⟩).2 C hC
  obtain ⟨⟨jB, hjB, hBform⟩, hBfree⟩ := hBc
  have hBE : B ⊆ I.graph.E r := by
    rcases hBform with h | h <;> rw [h]
    · exact (a_sub U r jB).trans (Eij_sub_E _ r jB)
    · exact (b_sub' U jB r).trans (Eij_sub_E _ r jB)
  have hOb : IsOrientation I.graph Xb :=
    update_orient Xa hOa r B hBE
      (fun z _ => Finset.disjoint_of_subset_right (sub_alloc Xa z) hBfree)
  have hXb_r : Xb r = B := Function.update_self _ _ _
  have hXb_z : ∀ z, z ≠ r → Xb z = Xa z := fun z hz => Function.update_of_ne hz _ _
  have hOf : IsOrientation I.graph Xf := by
    rw [hXfb]
    refine fill_orient U Xb hOb c d r ?_ hdc ?_
    · rw [hXb_z c hcr, hXa_z c hcx hcr]; exact hcd
    · rw [hXb_z d hdr, hXa_z d hdx hdr]; exact hd
  have hXf_x : Xf x = U.a x r := by
    rw [hXfb, fill_of_ne U Xb c r x (by rw [hXb_z x hxr', hXa_x]; exact hane),
      hXb_z x hxr', hXa_x]
  have hXf_r : Xf r = B := by rw [hXfb, fill_e, hXb_r]
  have hXf_cases : ∀ z, z ≠ x → z ≠ r → Xf z = X z ∨ (X z = ∅ ∧ z ≠ c ∧ Xf z = U.a z c) := by
    intro z hzx hzr
    rcases fill_cases U Xb c r z with h | ⟨h0, hzc, -, h⟩
    · left; rw [hXfb, h, hXb_z z hzr, hXa_z z hzx hzr]
    · right; rw [hXb_z z hzr, hXa_z z hzx hzr] at h0
      exact ⟨h0, hzc, by rw [hXfb, h]⟩
  have hXf_ne : ∀ z, z ≠ x → z ≠ r → (X z).Nonempty → Xf z = X z := by
    intro z hzx hzr hz
    rcases hXf_cases z hzx hzr with h | ⟨h0, -, -⟩
    · exact h
    · rw [h0] at hz; simp at hz
  have hXaXf : ∀ z, Xa z ⊆ Xf z := by
    intro z
    by_cases hzr : z = r
    · subst hzr; rw [hXa_r]; exact Finset.empty_subset _
    · rw [hXfb, ← hXb_z z hzr]; exact fill_ge U Xb c r z
  have hXXf : ∀ z, z ≠ x → z ≠ r → X z ⊆ Xf z := by
    intro z hzx hzr; rw [← hXa_z z hzx hzr]; exact hXaXf z
  -- (R) resentment of agents other than `r` only shrinks
  have hv : ∀ u, u ≠ r → I.v u (X u) ≤ I.v u (Xf u) := by
    intro u hur
    by_cases hux : u = x
    · subst hux; rw [hXf_x]; exact le_of_lt hxr.2
    · exact v_mono u (hXXf u hux hur)
  have hR : ∀ u w, u ≠ r → Resents U Xf u w → Resents U X u w :=
    fun u w hur h => ⟨h.1, lt_of_le_of_lt (hv u hur) h.2⟩
  have hxno : ∀ y, ¬ Resents U Xf x y := by
    intro y h
    have h2 := h.2; rw [hXf_x] at h2
    exact absurd h2 (not_lt.2 (hmax y (Ne.symm h.1)))
  have hN : ∀ u, ¬ Resents U Xf u r := by
    intro u h
    have hur : u ≠ r := h.1
    have hu := observation_2_12 I hI U X hXb0 r u x (hR u r hur h) hxr
    subst hu; exact hxno r h
  have hT : ∀ u w, u ≠ r → Resents U Xf u w → Xf w = X w := by
    intro u w hur h
    have hX' := hR u w hur h
    have hwx : w ≠ x := fun hw => hxnr ⟨u, hw ▸ hX'⟩
    have hwr : w ≠ r := by rintro rfl; exact hN u h
    exact hXf_ne w hwx hwr (resented_nonempty U hXb0 hX')
  have hH0 : ∀ w, Resents U Xf r w → Xf w = U.a w r := by
    intro w h
    have hwr : w ≠ r := (h.1).symm
    have hnf : ¬ Disjoint (U.a r w) (allocated Xa) := by
      intro hfree
      have h2 := h.2; rw [hXf_r] at h2
      exact absurd h2 (not_lt.2 (hBmax _ ⟨⟨w, hwr, Or.inl rfl⟩, hfree⟩))
    obtain ⟨g, hga, hgA⟩ := Finset.not_disjoint_iff.1 hnf
    rw [HS7.mem_allocated] at hgA
    obtain ⟨z, hz⟩ := hgA
    have hgE : g ∈ I.graph.Eij r w := a_sub U r w hga
    rcases HS7.holder hOa hgE hz with rfl | rfl
    · rw [hXa_r] at hz; simp at hz
    · have hgin : g ∈ Xa z ∩ I.graph.Eij z r :=
        Finset.mem_inter.2 ⟨hz, by rw [Eij_comm]; exact hgE⟩
      have hcap : Xa z ∩ I.graph.Eij z r = U.a z r := by
        rcases hHa z hwr with h' | h' | h'
        · exact h'
        · rw [h'] at hgin; exact absurd hgin (Finset.disjoint_left.1 (U.disjoint r z) hga)
        · rw [h'] at hgin; simp at hgin
      by_cases hzx : z = x
      · subst hzx; exact hXf_x
      · rw [hXa_z z hzx hwr] at hcap hgin
        have hsub := (bundle_in_block U X hXs ⟨g, hgin⟩).1
        rw [hXf_ne z hzx hwr ⟨g, (Finset.mem_inter.1 hgin).1⟩, ← hcap]
        exact (Finset.inter_eq_left.2 hsub).symm
  -- unitarity of `Xf`
  have hUf : IsUnitary U Xf := by
    intro u
    by_cases hux : u = x
    · subst hux
      exact ⟨HS7.holds_single U (Ne.symm hxr') (Or.inl hXf_x),
        topB U u (fun w hw => by rw [hXf_x]; exact hmax w hw)⟩
    by_cases hur : u = r
    · subst hur
      refine ⟨HS7.holds_single U hjB (by rw [hXf_r]; exact hBform), ?_⟩
      intro C hC hd
      rw [hXf_r]
      exact HS2.choose_dom U (fun k => hOa.2 k) hXa_r hHa hB C hC
        (Finset.disjoint_of_subset_right (alloc_mono hXaXf) hd)
    refine ⟨?_, unitB U hO hUX hXaXf u (v_mono u (hXXf u hux hur)) ?_⟩
    · rcases hXf_cases u hux hur with h | ⟨-, huc, h⟩
      · intro k hk
        have := (hUX u).1 k hk
        unfold Holds at this ⊢; rw [h]; exact this
      · exact HS7.holds_single U (Ne.symm huc) (Or.inl h)
    · intro k hk
      by_cases hkx : k = x ∧ (X x ∩ I.graph.Eij x u).Nonempty
      · right
        obtain ⟨rfl, hne⟩ := hkx
        exact (he u hux hur hne).trans (v_mono u (hXXf u hux hur))
      · left
        refine ⟨by rw [hXa_z u hux hur]; exact Finset.inter_subset_left, ?_⟩
        by_cases hkr : k = r
        · subst hkr
          intro g hg
          exfalso
          obtain ⟨hg1, hg2⟩ := Finset.mem_inter.1 hg
          rw [hXr] at hg1
          have h1 : g ∈ I.graph.Eij k x := a_sub U k x hg1
          have h2 : g ∈ I.graph.Eij k u := by rw [Eij_comm]; exact hg2
          exact Finset.disjoint_left.1 (Eij_disj I.graph (fun h => hux h.symm)) h1 h2
        by_cases hkx' : k = x
        · subst hkx'
          intro g hg
          exfalso
          apply hkx
          refine ⟨rfl, g, ?_⟩
          obtain ⟨hg1, hg2⟩ := Finset.mem_inter.1 hg
          exact Finset.mem_inter.2 ⟨hg1, by rw [Eij_comm]; exact hg2⟩
        · rw [hXa_z k hkx' hkr]; exact Finset.inter_subset_left
  obtain ⟨hBas, hpath⟩ := basic_of U hI hH1 r hOf hUf hR hT hH0 hN
  refine ⟨hBas, hpath, hN, hXf_x, hxno, hXf_ne, ?_, hR, hH0, ?_⟩
  · intro z hzx
    by_cases hzr : z = r
    · subst hzr; exact ⟨jB, hjB, by rw [hXf_r]; exact hBform⟩
    by_cases hz : (X z).Nonempty
    · unfold HoldsExactlyOneUnit; rw [hXf_ne z hzx hzr hz]
      rcases hXs.2 z with h' | h'
      · rw [h'] at hz; simp at hz
      · exact h'
    · have h0 : X z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hz
      have hzc : z ≠ c := by rintro rfl; exact hz hc
      have hfe := fill_empty U Xb c r z (by rw [hXb_z z hzr, hXa_z z hzx hzr]; exact h0) hzc hzr
      rw [← hXfb] at hfe
      exact ⟨c, Ne.symm hzc, Or.inl hfe⟩
  · intro w hwr hwx hdisj
    rw [hXf_r]
    exact hBmax _ ⟨⟨w, hwr, Or.inl rfl⟩, free_of_ends hOa (a_sub U r w)
      (by rw [hXa_r]; exact Finset.disjoint_empty_right _)
      (by rw [hXa_z w hwx hwr]; exact hdisj.symm)⟩

end Take

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-- Reduce Trees from `(Xf, h0)` cannot get stuck, terminates within `n` rounds, and every output
satisfies `Pf`. -/
def GoodRT {I : MultigraphInstance n m} (U : UnitBundles I) (Xf : Alloc n m) (h0 : Fin n)
    (Pf : Alloc n m → Prop) : Prop :=
  (∀ len Xs roots, ReduceTreesPrefix U Xf h0 len Xs roots → len ≤ n) ∧
  (∀ len Xs roots, ReduceTreesPrefix U Xf h0 len Xs roots →
    TreeHeightGtOne U (Xs len) (roots len) → ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) ∧
  (∀ Y len, ReduceTreesRun U Xf h0 Y len → Pf Y)

/-- The generic route: ask some values, update to `XA`, let `h0` choose, post-process to `XF`, run
Reduce Trees from `h0`, then finish with a polynomial-time construction. -/
theorem route_poly
    (Lq : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → Fin n → Fin n → Fin n →
        List (Fin n × Finset (Fin m)))
    (pL : Polynomial ℕ)
    (hL : ∀ n m (Γ : Multigraph n m) a b X i j k l,
      (Lq n m Γ a b X i j k l).length ≤ pL.eval (n + m))
    (XA : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → Fin n → Fin n → Fin n →
        (Fin n → Finset (Fin m) → ℝ) → Alloc n m)
    (R0 : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → Fin n → Fin n → Fin n →
        (Fin n → Finset (Fin m) → ℝ) → Fin n)
    (XF : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → Fin n → Fin n → Fin n →
        (Fin n → Finset (Fin m) → ℝ) → Finset (Fin m) → Alloc n m)
    {Pf : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m → Prop}
    (hF : PolyTimeEFXFrom Pf)
    {P : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m →
      Fin n → Fin n → Fin n → Fin n → Prop}
    (hspec : ∀ n m (I : MultigraphInstance n m) (U : UnitBundles I) X i j k l, I.Cancelable →
      P n m I U X i j k l →
      ∀ B, IsChoose U (XA n m I.graph U.a U.b X i j k l
          (OracleProg.restrictTo (Lq n m I.graph U.a U.b X i j k l) I.v))
          (R0 n m I.graph U.a U.b X i j k l
            (OracleProg.restrictTo (Lq n m I.graph U.a U.b X i j k l) I.v)) B →
        GoodRT U (XF n m I.graph U.a U.b X i j k l
            (OracleProg.restrictTo (Lq n m I.graph U.a U.b X i j k l) I.v) B)
          (R0 n m I.graph U.a U.b X i j k l
            (OracleProg.restrictTo (Lq n m I.graph U.a U.b X i j k l) I.v))
          (Pf n m I U)) :
    PolyTimeEFXFrom4 P := by
  obtain ⟨C, pC, hC⟩ := choose_poly
  obtain ⟨RT, pR, hRT⟩ := reduceTrees_poly
  obtain ⟨AF, pF, hAF⟩ := hF
  refine ⟨fun n m Γ a b X i j k l => OracleProg.bind (OracleProg.ask (Lq n m Γ a b X i j k l))
    (fun w => OracleProg.bind (C n m Γ a b (XA n m Γ a b X i j k l w) (R0 n m Γ a b X i j k l w))
      (fun B => OracleProg.bind (RT n m Γ a b (XF n m Γ a b X i j k l w B)
        (R0 n m Γ a b X i j k l w)) (fun Y => AF n m Γ a b Y))),
    pL + pC + pR + pF, ?_⟩
  intro n m I U X i j k l hI hP
  obtain ⟨hCh, hCq⟩ := hC n m I U (XA n m I.graph U.a U.b X i j k l
      (OracleProg.restrictTo (Lq n m I.graph U.a U.b X i j k l) I.v))
    (R0 n m I.graph U.a U.b X i j k l
      (OracleProg.restrictTo (Lq n m I.graph U.a U.b X i j k l) I.v))
  obtain ⟨hpre, hprog, hfin⟩ := hspec n m I U X i j k l hI hP _ hCh
  obtain ⟨⟨len, hrun⟩, hRq⟩ := hRT n m I U _ _ hpre hprog
  obtain ⟨hF1, hF2⟩ := hAF n m I U _ hI (hfin _ len hrun)
  have hLl := hL n m I.graph U.a U.b X i j k l
  constructor
  · simp only [OracleProg.eval_bind, OracleProg.eval_ask]; exact hF1
  · simp only [OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.eval_bind,
      OracleProg.eval_ask, Polynomial.eval_add]
    omega

/-- Try and verify, with four agent parameters. -/
lemma or4 {P P' : ∀ (n m : ℕ) (I : MultigraphInstance n m), UnitBundles I → Alloc n m →
      Fin n → Fin n → Fin n → Fin n → Prop}
    (h1 : PolyTimeEFXFrom4 P) (h2 : PolyTimeEFXFrom4 P') :
    PolyTimeEFXFrom4 (fun n m I U X i j k l => P n m I U X i j k l ∨ P' n m I U X i j k l) := by
  obtain ⟨A1, p1, hA1⟩ := h1
  obtain ⟨A2, p2, hA2⟩ := h2
  let second : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
      (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → Fin n → Fin n → Fin n →
        OracleProg n m (Alloc n m) :=
    fun n m Γ a b X i j k l => OracleProg.bind
      (OracleProg.limit (p2.eval (n + m)) (A2 n m Γ a b X i j k l))
      (fun r => OracleProg.ret (r.getD (fun _ => ∅)))
  refine ⟨fun n m Γ a b X i j k l =>
      OracleProg.bind (OracleProg.limit (p1.eval (n + m)) (A1 n m Γ a b X i j k l)) (fun r =>
        match r with
        | none => second n m Γ a b X i j k l
        | some Y => OracleProg.bind (verifyEFX Y) (fun ok =>
            if ok then OracleProg.ret Y else second n m Γ a b X i j k l)),
    p1 + (Polynomial.X + Polynomial.X ^ 3) + p2, fun n m I U X i j k l hI hP => ?_⟩
  have hsec_q : (second n m I.graph U.a U.b X i j k l).queries I.v ≤ p2.eval (n + m) := by
    simp only [second, OracleProg.queries_bind, OracleProg.queries_ret, add_zero]
    exact OracleProg.queries_limit_le _ _ _
  have hver : (n + n * (n * m)) ≤
      (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℕ).eval (n + m) := by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
    have : n * (n * m) ≤ (n + m) ^ 3 := by
      calc n * (n * m) ≤ (n + m) * ((n + m) * (n + m)) := by
            gcongr <;> omega
        _ = (n + m) ^ 3 := by ring
    omega
  have hl1 := OracleProg.queries_limit_le I.v (p1.eval (n + m)) (A1 n m I.graph U.a U.b X i j k l)
  constructor
  · simp only [OracleProg.eval_bind]
    cases hr : (OracleProg.limit (p1.eval (n + m)) (A1 n m I.graph U.a U.b X i j k l)).eval I.v with
    | none =>
      have hnP : ¬ P n m I U X i j k l := by
        intro hP1
        rw [OracleProg.eval_limit_of_le _ _ _ (hA1 n m I U X i j k l hI hP1).2] at hr
        cases hr
      have hP' : P' n m I U X i j k l := hP.resolve_left hnP
      simp only [second, OracleProg.eval_bind, OracleProg.eval_ret]
      rw [OracleProg.eval_limit_of_le _ _ _ (hA2 n m I U X i j k l hI hP').2]
      exact (hA2 n m I U X i j k l hI hP').1
    | some Y =>
      simp only [OracleProg.eval_bind, eval_verifyEFX]
      by_cases hY : IsCompleteEFX I.v Y
      · simp [hY]
      · have hnP : ¬ P n m I U X i j k l := by
          intro hP1
          have := OracleProg.eval_limit_some _ _ _ _ hr
          exact hY (this ▸ (hA1 n m I U X i j k l hI hP1).1)
        have hP' : P' n m I U X i j k l := hP.resolve_left hnP
        simp only [hY, decide_false, Bool.false_eq_true, if_false, second, OracleProg.eval_bind,
          OracleProg.eval_ret]
        rw [OracleProg.eval_limit_of_le _ _ _ (hA2 n m I U X i j k l hI hP').2]
        exact (hA2 n m I U X i j k l hI hP').1
  · have hver' := hver
    rw [Polynomial.eval_add] at hver'
    simp only [OracleProg.queries_bind, Polynomial.eval_add]
    cases hr : (OracleProg.limit (p1.eval (n + m)) (A1 n m I.graph U.a U.b X i j k l)).eval I.v with
    | none =>
      simp only
      omega
    | some Y =>
      simp only [OracleProg.queries_bind, queries_verifyEFX]
      split_ifs <;> (try simp only [OracleProg.queries_ret]) <;> omega

section RT

variable {I : MultigraphInstance n m} (U : UnitBundles I)

/-- Lemmas 4.3g/4.6g packaged: their hypotheses give a good Reduce Trees phase. -/
theorem goodRT_of (hI : I.Cancelable) (Xf : Alloc n m) (hXf : IsBasic U Xf) (H : Finset (Fin n))
    (h0 : Fin n) (hh0 : h0 ∉ H) (p : Fin n) (hp : p ∈ H)
    (h1 : ∀ j, j ∉ H → (H.erase p).Nonempty → ∃ i ∈ H.erase p,
      (∀ l ∈ H.erase p, I.v j (U.a j l) ≤ I.v j (U.a j i)) ∧
        (Disjoint (Xf i) (U.a i j) ∨ Disjoint (Xf i) (U.a j i)))
    (h2 : Xf p = U.a p h0 ∧ ∀ y, ¬ Resents U Xf p y)
    (h3 : ¬ IsResented U Xf h0)
    (h3' : ∀ x y z, Resents U Xf x y → Resents U Xf y z → x = h0 ∨ y = h0 ∨ z = h0)
    (h4 : ∀ x, x ∉ H → HoldsExactlyOneUnit U Xf x)
    (Pf : Alloc n m → Prop)
    (hfin : ∀ Y, IsHeightOne U Y → (∀ h ∈ H, Y h = Xf h) →
      (∀ h ∈ H, h ≠ p → ¬ IsResented U Xf h → ¬ IsResented U Y h) →
      (∀ x, x ∉ H → HoldsExactlyOneUnit U Y x) → ¬ IsResented U Y h0 → Pf Y) :
    GoodRT U Xf h0 Pf := by
  have h2' : (Xf p = U.a p h0 ∨ Xf p = U.b h0 p) ∧ ∀ y, ¬ Resents U Xf p y :=
    ⟨Or.inl h2.1, h2.2⟩
  have L43 := lemma_4_3g I hI U Xf hXf H h0 hh0 p hp h1 h2' h3 h4
  refine ⟨L43.2.1, fun len Xs roots hpre hH =>
    reduceTrees_progress_43g I hI U Xf hXf H h0 hh0 p hp h1 h2' h3 h4 len Xs roots hpre hH,
    fun Y len hrun => ?_⟩
  have L46 := lemma_4_6g I hI U Xf hXf H h0 hh0 p hp h1 h2 ⟨h3, h3'⟩ h4 Y len hrun
  exact hfin Y L46.1 L46.2.1 L46.2.2.1 (L43.2.2 Y len hrun).2.1 L46.2.2.2.2

end RT

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-- the agent `x` resents the most (`argmax_{w ≠ x} v_x(a_{x,w})`) -/
noncomputable def rOf {I : MultigraphInstance n m} (U : UnitBundles I) (x : Fin n) : Fin n :=
  amax (fun w => I.v x (U.a x w)) x

/-- precondition of the route `x ← a_{x,r}`, `r ← Choose(r)`, fill with `a_{·,c}`,
`Reduce Trees(r)`, Lemma H.1 -/
def TakeOK {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (x c : Fin n) : Prop :=
  ∀ B, IsChoose U (takeA U.a X x (rOf U x)) (rOf U x) B →
    GoodRT U (takeF U.a X x (rOf U x) c B) (rOf U x)
      (fun Y => IsSimpleHeightOne U Y ∧ ∃ s t, IsSupportPair U Y s t)

theorem takeR (sx sc : ∀ n : ℕ, Fin n → Fin n → Fin n → Fin n → Fin n) :
    PolyTimeEFXFrom4 (fun n m I U X i j k l => TakeOK U X (sx n i j k l) (sc n i j k l)) := by
  refine route_poly
    (fun n m Γ a b X i j k l => (List.finRange n).map (fun w => (sx n i j k l, a (sx n i j k l) w)))
    Polynomial.X (fun n m Γ a b X i j k l => by simp)
    (fun n m Γ a b X i j k l w =>
      takeA a X (sx n i j k l) (amax (fun w' => w (sx n i j k l) (a (sx n i j k l) w')) (sx n i j k l)))
    (fun n m Γ a b X i j k l w => amax (fun w' => w (sx n i j k l) (a (sx n i j k l) w')) (sx n i j k l))
    (fun n m Γ a b X i j k l w B =>
      takeF a X (sx n i j k l) (amax (fun w' => w (sx n i j k l) (a (sx n i j k l) w')) (sx n i j k l))
        (sc n i j k l) B)
    lemma_H_1_poly ?_
  intro n m I U X i j k l hI hP B hB
  have hr : amax (fun w' => OracleProg.restrictTo ((List.finRange n).map
      (fun w => (sx n i j k l, U.a (sx n i j k l) w))) I.v (sx n i j k l) (U.a (sx n i j k l) w'))
      (sx n i j k l) = rOf U (sx n i j k l) := by
    unfold rOf
    apply amax_congr
    intro w'
    apply OracleProg.restrictTo_of_mem
    simp
  rw [hr] at hB ⊢
  exact hP B hB

lemma pick2 (f : Fin n → ℝ) (a b : Fin n) (P : Fin n → Prop) (ha : P a) (hb : P b) :
    ∃ i, (i = a ∨ i = b) ∧ f a ≤ f i ∧ f b ≤ f i ∧ P i := by
  by_cases h : f a ≤ f b
  · exact ⟨b, Or.inr rfl, h, le_rfl, hb⟩
  · exact ⟨a, Or.inl rfl, le_rfl, le_of_lt (not_le.1 h), ha⟩

section Anal

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma rOf_spec (x w : Fin n) (hw : w ≠ x) :
    rOf U x ≠ x ∧ ∀ w', w' ≠ x → I.v x (U.a x w') ≤ I.v x (U.a x (rOf U x)) :=
  amax_spec _ x w hw

/-- Lemma H.2 for the route `Take(x)`: `x → j'`, `k'` non-resented holding `a_{k',j'}`, and the
most resented agent `r` of `x` differs from `j'`. -/
theorem h2_good (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (x j' k' c d : Fin n)
    (hxj : Resents U X x j') (hk : X k' = U.a k' j') (hkn : ¬ IsResented U X k')
    (hkne : (U.a k' j').Nonempty) (hxk : x ≠ k') (hjk : j' ≠ k')
    (hrj : rOf U x ≠ j') (hrk : rOf U x ≠ k')
    (hcr : c ≠ rOf U x) (hcx : c ≠ x) (hc : (X c).Nonempty) (hcd : X c ⊆ I.graph.Eij c d)
    (hdc : d ≠ c) (hdr : d ≠ rOf U x) (hdx : d ≠ x) (hd : (X d).Nonempty)
    (he : ∀ u, u ≠ x → u ≠ rOf U x → (X x ∩ I.graph.Eij x u).Nonempty →
      I.v u (U.a u x) ≤ I.v u (X u)) :
    TakeOK U X x c := by
  intro B hB
  have hXb0 : IsBasic U X := hX.1.1
  have hxj' : x ≠ j' := hxj.1
  obtain ⟨hrx, hmax⟩ := rOf_spec U x j' (Ne.symm hxj')
  set r := rOf U x with hrdef
  have hxr : Resents U X x r := ⟨Ne.symm hrx, lt_of_lt_of_le hxj.2 (hmax j' (Ne.symm hxj'))⟩
  obtain ⟨hBas, hpath, hN, hXf_x, hxno, hXf_ne, hEx, hR, hH0, -⟩ :=
    take_main U X hI hX x r c d hxr hmax hcr hcx hc hcd hdc hdr hdx hd he B hB
  set Xf := takeF U.a X x r c B with hXf
  have hXj : X j' = U.a j' x := hXb0.2.2.2 x j' hxj
  have hjne : (X j').Nonempty := resented_nonempty U hXb0 hxj
  have hXfj : Xf j' = U.a j' x := by rw [hXf_ne j' (Ne.symm hxj') (Ne.symm hrj) hjne, hXj]
  have hXfk : Xf k' = U.a k' j' := by
    rw [hXf_ne k' (Ne.symm hxk) (Ne.symm hrk) (by rw [hk]; exact hkne), hk]
  -- `k'` and `j'` are non-resented in `Xf`
  have hkn' : ¬ IsResented U Xf k' := by
    rintro ⟨u, hu⟩
    by_cases hur : u = r
    · subst hur
      have h1 := hH0 k' hu
      rw [hXfk] at h1
      have := HS7.a_eq_empty U (Ne.symm hrj) h1
      rw [this] at hkne; simp at hkne
    · exact hkn ⟨u, hR u k' hur hu⟩
  have hjn' : ¬ IsResented U Xf j' := by
    rintro ⟨u, hu⟩
    by_cases hur : u = r
    · subst hur
      have h1 := hH0 j' hu
      rw [hXfj] at h1
      have := HS7.a_eq_empty U hrx.symm h1
      rw [hXj, this] at hjne; simp at hjne
    · have := observation_2_12 I hI U X hXb0 j' u x (hR u j' hur hu) hxj
      subst this; exact hxno j' hu
  refine goodRT_of U hI Xf hBas {x, j', k'} r ?_ x (by simp) ?_ ⟨hXf_x, hxno⟩
    (fun ⟨u, hu⟩ => hN u hu) (fun a b c h h' => Or.inl (hpath a b c h h')) ?_ _ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hrx, hrj, hrk⟩
  · intro j hj _
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    obtain ⟨hjx, hjj, hjk'⟩ := hj
    obtain ⟨i, hi, h1, h2, hP⟩ := pick2 (fun l => I.v j (U.a j l)) j' k'
      (fun i => Disjoint (Xf i) (U.a i j) ∨ Disjoint (Xf i) (U.a j i))
      (Or.inl (by
        rw [hXfj]
        exact Finset.disjoint_of_subset_left (a_sub U j' x)
          (Finset.disjoint_of_subset_right (a_sub U j' j) (Eij_disj I.graph (Ne.symm hjx)))))
      (Or.inl (by
        rw [hXfk]
        exact Finset.disjoint_of_subset_left (a_sub U k' j')
          (Finset.disjoint_of_subset_right (a_sub U k' j) (Eij_disj I.graph (Ne.symm hjj)))))
    refine ⟨i, ?_, ?_, hP⟩
    · rcases hi with rfl | rfl <;> simp [Ne.symm hxj', hxk, Ne.symm hxk, hxj']
    · intro l hl
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl.2 with h | h | h
      · exact absurd h hl.1
      · subst h; exact h1
      · subst h; exact h2
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact hEx z hz.1
  · intro Y hY hYH hYn hYo hY0
    have hYx : Y x = U.a x r := by rw [hYH x (by simp), hXf_x]
    have hYj : Y j' = U.a j' x := by rw [hYH j' (by simp), hXfj]
    have hYk : Y k' = U.a k' j' := by rw [hYH k' (by simp), hXfk]
    refine ⟨⟨⟨hY.1, fun z => ?_⟩, hY⟩, k', j', Ne.symm hjk,
      hYn k' (by simp) (Ne.symm hxk) hkn', hYn j' (by simp) (Ne.symm hxj') hjn', Or.inl hYk⟩
    by_cases hzx : z = x
    · subst hzx; exact Or.inr ⟨r, hrx, Or.inl hYx⟩
    by_cases hzj : z = j'
    · subst hzj; exact Or.inr ⟨x, hxj', Or.inl hYj⟩
    by_cases hzk : z = k'
    · subst hzk; exact Or.inr ⟨j', hjk, Or.inl hYk⟩
    exact Or.inr (hYo z (by simp [hzx, hzj, hzk]))

/-- Case 1 of Lemma H.3: `ℓ → j` the most, `a_{j,i} ⪰_j a_{j,k}`. -/
theorem case1_good (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (i j k l : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hlj : Resents U X l j) (hki : Resents U X k i) (hXk : X k = U.a k j)
    (hkne : (U.a k j).Nonempty) (hkn : ¬ IsResented U X k) (hrj : rOf U l = j)
    (hineq : I.v j (U.a j k) ≤ I.v j (U.a j i))
    (he : ∀ u, u ≠ l → u ≠ j → (X l ∩ I.graph.Eij l u).Nonempty →
      I.v u (U.a u l) ≤ I.v u (X u)) :
    TakeOK U X l i := by
  intro B hB
  rw [hrj] at hB ⊢
  have hXb0 : IsBasic U X := hX.1.1
  obtain ⟨-, hmax⟩ := rOf_spec U l j hjl
  rw [hrj] at hmax
  have hXi : X i = U.a i k := hXb0.2.2.2 k i hki
  have hine : (X i).Nonempty := resented_nonempty U hXb0 hki
  obtain ⟨hBas, hpath, hN, hXf_x, hxno, hXf_ne, hEx, hR, hH0, hCh⟩ :=
    take_main U X hI hX l j i k hlj hmax hij hil hine (by rw [hXi]; exact a_sub U i k)
      (Ne.symm hik) (Ne.symm hjk) hkl (by rw [hXk]; exact hkne) he B hB
  set Xf := takeF U.a X l j i B with hXf
  have hXfi : Xf i = U.a i k := by rw [hXf_ne i hil hij hine, hXi]
  have hXfk : Xf k = U.a k j := by
    rw [hXf_ne k hkl (Ne.symm hjk) (by rw [hXk]; exact hkne), hXk]
  have hkn' : ¬ IsResented U Xf k := by
    rintro ⟨u, hu⟩
    by_cases hur : u = j
    · subst hur
      have h1 := hCh i hij hil (by
        rw [hXi]
        exact Finset.disjoint_of_subset_left (a_sub U i k)
          (Finset.disjoint_of_subset_right (a_sub' U u i) (Eij_disj I.graph (Ne.symm hjk))))
      exact absurd hu.2 (not_lt.2 (hineq.trans h1))
    · exact hkn ⟨u, hR u k hur hu⟩
  refine goodRT_of U hI Xf hBas {l, k, i} j ?_ l (by simp) ?_ ⟨hXf_x, hxno⟩
    (fun ⟨u, hu⟩ => hN u hu) (fun a b c h h' => Or.inl (hpath a b c h h')) ?_ _ ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hjl, hjk, Ne.symm hij⟩
  · intro r' hr' _
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    obtain ⟨hrl, hrk, hri⟩ := hr'
    have hmem : ∀ l', l' ∈ ({l, k, i} : Finset (Fin n)).erase l → l' = k ∨ l' = i := by
      intro l' hl'
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hl'
      rcases hl'.2 with h | h | h
      · exact absurd h hl'.1
      · exact Or.inl h
      · exact Or.inr h
    have hin : ∀ l', l' = k ∨ l' = i → l' ∈ ({l, k, i} : Finset (Fin n)).erase l := by
      rintro l' (rfl | rfl) <;> simp [hkl, hil]
    by_cases hrj' : r' = j
    · subst hrj'
      refine ⟨i, hin i (Or.inr rfl), fun l' hl' => ?_, Or.inl ?_⟩
      · rcases hmem l' hl' with rfl | rfl
        · exact hineq
        · exact le_rfl
      · rw [hXfi]
        exact Finset.disjoint_of_subset_left (a_sub U i k)
          (Finset.disjoint_of_subset_right (a_sub U i r') (Eij_disj I.graph (Ne.symm hjk)))
    · obtain ⟨q, hq, h1, h2, hP⟩ := pick2 (fun l' => I.v r' (U.a r' l')) k i
        (fun q => Disjoint (Xf q) (U.a q r') ∨ Disjoint (Xf q) (U.a r' q))
        (Or.inl (by
          rw [hXfk]
          exact Finset.disjoint_of_subset_left (a_sub U k j)
            (Finset.disjoint_of_subset_right (a_sub U k r') (Eij_disj I.graph (Ne.symm hrj')))))
        (Or.inl (by
          rw [hXfi]
          exact Finset.disjoint_of_subset_left (a_sub U i k)
            (Finset.disjoint_of_subset_right (a_sub U i r') (Eij_disj I.graph (Ne.symm hrk)))))
      refine ⟨q, hin q hq, fun l' hl' => ?_, hP⟩
      rcases hmem l' hl' with rfl | rfl
      · exact h1
      · exact h2
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    exact hEx z hz.1
  · intro Y hY hYH hYn hYo hY0
    have hYl : Y l = U.a l j := by rw [hYH l (by simp), hXf_x]
    have hYi : Y i = U.a i k := by rw [hYH i (by simp), hXfi]
    have hYk : Y k = U.a k j := by rw [hYH k (by simp), hXfk]
    refine ⟨⟨⟨hY.1, fun z => ?_⟩, hY⟩, k, j, Ne.symm hjk,
      hYn k (by simp) hkl hkn', hY0, Or.inl hYk⟩
    by_cases hzl : z = l
    · subst hzl; exact Or.inr ⟨j, hjl, Or.inl hYl⟩
    by_cases hzi : z = i
    · subst hzi; exact Or.inr ⟨k, Ne.symm hik, Or.inl hYi⟩
    by_cases hzk : z = k
    · subst hzk; exact Or.inr ⟨j, hjk, Or.inl hYk⟩
    exact Or.inr (hYo z (by simp [hzl, hzi, hzk]))

end Anal

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-- `Y_i = [C_i ∩ E_{i,R_ℓ}] ∪ [D_i \ E_{i,R_ℓ}] ∪ a_{i,ℓ}` for the resented set `R` and `R_ℓ` -/
noncomputable def Yset (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (R Rl : Finset (Fin n)) (i l : Fin n) : Finset (Fin m) :=
  ((R.biUnion fun q => a i q) ∩ Γ.EiA i Rl) ∪ ((R.biUnion fun q => b q i) \ Γ.EiA i Rl) ∪ a i l

/-- Case 2 update before `j ← Choose(j)`: `j ← ∅`, `ℓ ← a_{ℓ,j}`, `i ← Y_i`, `k ← a_{k,i}` -/
noncomputable def c2A (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (Y : Finset (Fin m))
    (i j k l : Fin n) : Alloc n m :=
  Function.update (Function.update (Function.update (Function.update X j ∅) l (a l j)) i Y) k
    (a k i)

/-- after `j ← B` and filling empty agents with `a_{·,k}` -/
noncomputable def c2F (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (Y : Finset (Fin m))
    (i j k l : Fin n) (B : Finset (Fin m)) : Alloc n m :=
  fillA a (Function.update (c2A a X Y i j k l) j B) k j

lemma mem_biU {Γ : Multigraph n m} {i w : Fin n} {g : Fin m} (S : Finset (Fin n))
    (T : Fin n → Finset (Fin m)) (hT : ∀ q, T q ⊆ Γ.Eij i q) (hg : g ∈ Γ.Eij i w) :
    g ∈ S.biUnion T ↔ w ∈ S ∧ g ∈ T w := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hgq⟩
    have := Eij_right_eq hg (hT q hgq); subst this; exact ⟨hq, hgq⟩
  · rintro ⟨hw, h⟩; exact ⟨w, hw, h⟩

lemma inter_block_empty {Γ : Multigraph n m} {S : Finset (Fin m)} {z p u : Fin n}
    (h : S ⊆ Γ.Eij z p) (hu : u ≠ p) : S ∩ Γ.Eij u z = ∅ := by
  rw [Eij_comm]
  exact Finset.disjoint_iff_inter_eq_empty.1
    (Finset.disjoint_of_subset_left h (Eij_disj Γ (Ne.symm hu)))

section Y

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma Yblock (R Rl : Finset (Fin n)) (i l w : Fin n) (hRl : Rl ⊆ R) (hl : l ∉ R) :
    Yset I.graph U.a U.b R Rl i l ∩ I.graph.Eij i w =
      if w ∈ Rl then U.a i w else if w = l then U.a i l else if w ∈ R then U.b w i else ∅ := by
  have hA : ∀ q, U.a i q ⊆ I.graph.Eij i q := fun q => a_sub U i q
  have hB : ∀ q, U.b q i ⊆ I.graph.Eij i q := fun q => b_sub' U q i
  have hE : ∀ q, I.graph.Eij i q ⊆ I.graph.Eij i q := fun q => subset_refl _
  ext g
  by_cases hg : g ∈ I.graph.Eij i w
  · have h1 := mem_biU R (fun q => U.a i q) hA hg
    have h2 := mem_biU R (fun q => U.b q i) hB hg
    have h3 : g ∈ I.graph.EiA i Rl ↔ w ∈ Rl ∧ g ∈ I.graph.Eij i w :=
      mem_biU Rl (I.graph.Eij i) hE hg
    have h4 : g ∈ U.a i l → w = l := fun h => Eij_right_eq hg (a_sub U i l h)
    simp only [Yset, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, h1, h2, h3]
    split_ifs with hw hwl hwR
    · have hwR : w ∈ R := hRl hw
      have hwl : w ≠ l := fun h => hl (h ▸ hwR)
      constructor
      · rintro ⟨(⟨⟨-, h⟩, -⟩ | ⟨-, h⟩) | h, -⟩
        · exact h
        · exact absurd ⟨hw, hg⟩ h
        · exact absurd (h4 h) hwl
      · intro h; exact ⟨Or.inl (Or.inl ⟨⟨hwR, h⟩, hw, hg⟩), hg⟩
    · subst hwl
      constructor
      · rintro ⟨(⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩) | h, -⟩
        · exact absurd h hl
        · exact absurd h hl
        · exact h
      · intro h; exact ⟨Or.inr h, hg⟩
    · constructor
      · rintro ⟨(⟨-, ⟨h, -⟩⟩ | ⟨⟨-, h⟩, -⟩) | h, -⟩
        · exact absurd h hw
        · exact h
        · exact absurd (h4 h) hwl
      · intro h; exact ⟨Or.inl (Or.inr ⟨⟨hwR, h⟩, fun h' => hw h'.1⟩), hg⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨(⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩) | h, -⟩
      · exact hwR h
      · exact hwR h
      · exact hwl (h4 h)
  · have hn : g ∉ Yset I.graph U.a U.b R Rl i l ∩ I.graph.Eij i w :=
      fun h => hg (Finset.mem_inter.1 h).2
    simp only [hn, false_iff]
    split_ifs with hw hwl hwR
    · exact fun h => hg (a_sub U i w h)
    · subst hwl; exact fun h => hg (a_sub U i w h)
    · exact fun h => hg (b_sub' U w i h)
    · exact Finset.notMem_empty g

lemma Yset_sub (R Rl : Finset (Fin n)) (i l : Fin n) :
    Yset I.graph U.a U.b R Rl i l ⊆ I.graph.E i := by
  unfold Yset
  refine Finset.union_subset (Finset.union_subset ?_ ?_) ((a_sub U i l).trans (Eij_sub_E _ i l))
  · refine Finset.inter_subset_left.trans (Finset.biUnion_subset.2 fun q _ => ?_)
    exact (a_sub U i q).trans (Eij_sub_E _ i q)
  · refine Finset.sdiff_subset.trans (Finset.biUnion_subset.2 fun q _ => ?_)
    exact (b_sub' U q i).trans (Eij_sub_E _ i q)

lemma a_sub_Yset (R Rl : Finset (Fin n)) (i l : Fin n) :
    U.a i l ⊆ Yset I.graph U.a U.b R Rl i l := Finset.subset_union_right

end Y

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-- the precondition of Lemma 7.5 -/
def Pre75 {I : MultigraphInstance n m} (U : UnitBundles I) (Z : Alloc n m) : Prop :=
  IsHeightOne U Z ∧ ∃ s t : Fin n, IsSupportPair U Z s t ∧
    (∀ x, x ≠ t → HoldsExactlyOneUnit U Z x) ∧ ∀ y, ¬ Resents U Z s y

section C2

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma mem_resentedSet {w : Fin n} : w ∈ resentedSet U X ↔ IsResented U X w := by
  simp [resentedSet]

lemma mem_resentedBy {l w : Fin n} : w ∈ resentedBy U X l ↔ Resents U X l w := by
  simp [resentedBy]

theorem case2_main (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (i j k l : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hki : Resents U X k i) (hlj : Resents U X l j) (hXk : X k = U.a k j) (hXl : X l = U.a l i)
    (hmaxl : ∀ w, w ≠ l → I.v l (U.a l w) ≤ I.v l (U.a l j))
    (hmaxk : ∀ w, w ≠ k → I.v k (U.a k w) ≤ I.v k (U.a k i))
    (hineq : I.v j (U.a j i) < I.v j (U.a j k))
    (hYv : I.v i (X i) < I.v i (Yset I.graph U.a U.b (resentedSet U X) (resentedBy U X l) i l))
    (B : Finset (Fin m))
    (hB : IsChoose U (c2A U.a X (Yset I.graph U.a U.b (resentedSet U X) (resentedBy U X l) i l)
      i j k l) j B) :
    GoodRT U (c2F U.a X (Yset I.graph U.a U.b (resentedSet U X) (resentedBy U X l) i l)
      i j k l B) j (Pre75 U) := by
  have hXs : IsSimple U X := hX.1
  have hXb0 : IsBasic U X := hX.1.1
  have hH1 : IsHeightOne U X := hX.2
  have hO : IsOrientation I.graph X := hXb0.1
  have hUX : IsUnitary U X := hXb0.2.1
  have hXi : X i = U.a i k := hXb0.2.2.2 k i hki
  have hXj : X j = U.a j l := hXb0.2.2.2 l j hlj
  have hknr : ¬ IsResented U X k := fun ⟨z, hz⟩ => hH1.2 z k i hz hki
  have hlnr : ¬ IsResented U X l := fun ⟨z, hz⟩ => hH1.2 z l j hz hlj
  have hino : ∀ y, ¬ Resents U X i y := fun y h => hH1.2 k i y hki h
  set R := resentedSet U X with hRdef
  set Rl := resentedBy U X l with hRldef
  have hRlR : Rl ⊆ R := by
    intro q hq; rw [hRdef, mem_resentedSet]; rw [hRldef, mem_resentedBy] at hq; exact ⟨l, hq⟩
  have hlR : l ∉ R := by rw [hRdef, mem_resentedSet]; exact hlnr
  have hkR : k ∉ R := by rw [hRdef, mem_resentedSet]; exact hknr
  have hiR : i ∈ R := by rw [hRdef, mem_resentedSet]; exact ⟨k, hki⟩
  have hjRl : j ∈ Rl := by rw [hRldef, mem_resentedBy]; exact hlj
  have hiRl : i ∉ Rl := by
    rw [hRldef, mem_resentedBy]; intro h
    exact hkl (observation_2_12 I hI U X hXb0 i k l hki h)
  have hkRl : k ∉ Rl := fun h => hkR (hRlR h)
  have hlRl : l ∉ Rl := fun h => hlR (hRlR h)
  set Y := Yset I.graph U.a U.b R Rl i l with hYdef
  have hYblk : ∀ w, Y ∩ I.graph.Eij i w =
      if w ∈ Rl then U.a i w else if w = l then U.a i l else if w ∈ R then U.b w i else ∅ :=
    fun w => Yblock U R Rl i l w hRlR hlR
  have hYE : Y ⊆ I.graph.E i := Yset_sub U R Rl i l
  have hYne : Y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    rw [h] at hYv; exact absurd hYv (not_lt.2 (v_empty_le _ _))
  have hYk : Y ∩ I.graph.Eij i k = ∅ := by
    rw [hYblk k, if_neg hkRl, if_neg hkl, if_neg hkR]
  have hYj : Y ∩ I.graph.Eij i j = U.a i j := by rw [hYblk j, if_pos hjRl]
  have hYl : Y ∩ I.graph.Eij i l = U.a i l := by rw [hYblk l, if_neg hlRl, if_pos rfl]
  -- the bundles of `Y` avoid every unchanged agent
  have hYX : ∀ z, z ≠ i → z ≠ l → z ≠ j → Disjoint Y (X z) := by
    intro z hzi hzl hzj
    rw [Finset.disjoint_left]; intro g hgY hgX
    have hgE : g ∈ I.graph.Eij i z := HS2.mem_Eij_of_mem_E I.graph (Ne.symm hzi) (hYE hgY) (hO.2 z hgX)
    have hgB : g ∈ Y ∩ I.graph.Eij i z := Finset.mem_inter.2 ⟨hgY, hgE⟩
    rw [hYblk z] at hgB
    have hgZ : g ∈ X z ∩ I.graph.Eij i z := Finset.mem_inter.2 ⟨hgX, hgE⟩
    split_ifs at hgB with h1 h2
    · rw [hRldef, mem_resentedBy] at h1
      rw [hXb0.2.2.2 l z h1, inter_block_empty (a_sub U z l) hil] at hgZ; simp at hgZ
    · rw [hRdef, mem_resentedSet] at h2
      obtain ⟨u, hu⟩ := h2
      have hui : i ≠ u := fun h => hino z (h ▸ hu)
      rw [hXb0.2.2.2 u z hu, inter_block_empty (a_sub U z u) hui] at hgZ; simp at hgZ
    · simp at hgB
  set Xa := c2A U.a X Y i j k l with hXa
  -- orientation of `Xa`, built update by update
  have hOa : IsOrientation I.graph Xa := by
    have h0 : IsOrientation I.graph (Function.update X j ∅) :=
      update_orient X hO j ∅ (Finset.empty_subset _) (fun _ _ => Finset.disjoint_empty_left _)
    have h1 := update_orient _ h0 l (U.a l j) ((a_sub U l j).trans (Eij_sub_E _ l j))
      (fun z hz => by
        by_cases hzj : z = j
        · subst hzj; rw [Function.update_self]; exact Finset.disjoint_empty_right _
        · rw [Function.update_of_ne hzj]
          exact Finset.disjoint_of_subset_left (a_sub U l j)
            ((HS2.Eij_inter_E_of_ne I.graph hz hzj).mono_right (hO.2 z)))
    have h2 := update_orient _ h1 i Y hYE (fun z hz => by
      by_cases hzl : z = l
      · subst hzl; rw [Function.update_self]
        exact Finset.disjoint_of_subset_left hYE (Finset.disjoint_of_subset_right (a_sub U z j)
          (HS2.Eij_inter_E_of_ne I.graph hil hij).symm)
      · rw [Function.update_of_ne hzl]
        by_cases hzj : z = j
        · subst hzj; rw [Function.update_self]; exact Finset.disjoint_empty_right _
        · rw [Function.update_of_ne hzj]; exact hYX z hz hzl hzj)
    have h3 := update_orient _ h2 k (U.a k i) ((a_sub U k i).trans (Eij_sub_E _ k i))
      (fun z hz => by
        by_cases hzi : z = i
        · subst hzi; rw [Function.update_self]
          rw [Finset.disjoint_left]; intro g hg hgY
          have : g ∈ Y ∩ I.graph.Eij z k := Finset.mem_inter.2 ⟨hgY, a_sub' U k z hg⟩
          rw [hYk] at this; simp at this
        · rw [Function.update_of_ne hzi]
          by_cases hzl : z = l
          · subst hzl; rw [Function.update_self]
            exact Finset.disjoint_of_subset_left (a_sub U k i) (Finset.disjoint_of_subset_right
              (a_sub U z j) ((HS2.Eij_inter_E_of_ne I.graph (Ne.symm hkl) hil.symm).mono_right
                (Eij_sub_E _ z j)))
          · rw [Function.update_of_ne hzl]
            by_cases hzj : z = j
            · subst hzj; rw [Function.update_self]; exact Finset.disjoint_empty_right _
            · rw [Function.update_of_ne hzj]
              exact Finset.disjoint_of_subset_left (a_sub U k i)
                ((HS2.Eij_inter_E_of_ne I.graph hz hzi).mono_right (hO.2 z)))
    exact h3
  have hXa_k : Xa k = U.a k i := Function.update_self _ _ _
  have hXa_i : Xa i = Y := by
    rw [hXa, c2A, Function.update_of_ne hik, Function.update_self]
  have hXa_l : Xa l = U.a l j := by
    rw [hXa, c2A, Function.update_of_ne (Ne.symm hkl), Function.update_of_ne (Ne.symm hil),
      Function.update_self]
  have hXa_j : Xa j = ∅ := by
    rw [hXa, c2A, Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hij),
      Function.update_of_ne hjl, Function.update_self]
  have hXa_z : ∀ z, z ≠ i → z ≠ j → z ≠ k → z ≠ l → Xa z = X z := by
    intro z hzi hzj hzk hzl
    rw [hXa, c2A, Function.update_of_ne hzk, Function.update_of_ne hzi,
      Function.update_of_ne hzl, Function.update_of_ne hzj]
  -- unit condition of `Xa` towards `j`
  have hHa : ∀ z, z ≠ j → Xa z ∩ I.graph.Eij z j = U.a z j ∨ Xa z ∩ I.graph.Eij z j = U.b j z ∨
      Xa z ∩ I.graph.Eij z j = ∅ := by
    intro z hzj
    by_cases hzk : z = k
    · subst hzk; right; right; rw [hXa_k, Eij_comm]
      exact inter_block_empty (a_sub U z i) (Ne.symm hij)
    by_cases hzi : z = i
    · subst hzi; left; rw [hXa_i]; exact hYj
    by_cases hzl : z = l
    · subst hzl; left; rw [hXa_l]; exact Finset.inter_eq_left.2 (a_sub U z j)
    rw [hXa_z z hzi hzj hzk hzl]; exact (hUX z).1 j (Ne.symm hzj)
  have hcand : FreeCandidate U Xa j (U.a j k) :=
    ⟨⟨k, Ne.symm hjk, Or.inl rfl⟩, free_of_ends hOa (a_sub U j k)
      (by rw [hXa_j]; exact Finset.disjoint_empty_right _)
      (by rw [hXa_k]; exact Finset.disjoint_of_subset_left (a_sub' U j k)
            (Finset.disjoint_of_subset_right (a_sub U k i) (Eij_disj I.graph (Ne.symm hij))))⟩
  have hBc : FreeCandidate U Xa j B := (hB.1 ⟨_, hcand⟩).1
  have hBmax : ∀ C, FreeCandidate U Xa j C → I.v j C ≤ I.v j B :=
    fun C hC => (hB.1 ⟨_, hcand⟩).2 C hC
  obtain ⟨⟨jB, hjB, hBform⟩, hBfree⟩ := hBc
  have hBE : B ⊆ I.graph.E j := by
    rcases hBform with h | h <;> rw [h]
    · exact (a_sub U j jB).trans (Eij_sub_E _ j jB)
    · exact (b_sub' U jB j).trans (Eij_sub_E _ j jB)
  set Xb := Function.update Xa j B with hXbdef
  have hOb : IsOrientation I.graph Xb :=
    update_orient Xa hOa j B hBE
      (fun z _ => Finset.disjoint_of_subset_right (sub_alloc Xa z) hBfree)
  have hXb_j : Xb j = B := Function.update_self _ _ _
  have hXb_z : ∀ z, z ≠ j → Xb z = Xa z := fun z hz => Function.update_of_ne hz _ _
  set Xf := c2F U.a X Y i j k l B with hXf
  have hXfb : Xf = fillA U.a Xb k j := rfl
  have hOf : IsOrientation I.graph Xf := by
    rw [hXfb]
    refine fill_orient U Xb hOb k i j ?_ hik ?_
    · rw [hXb_z k (Ne.symm hjk), hXa_k]; exact a_sub U k i
    · rw [hXb_z i hij, hXa_i]; exact hYne
  have hlne : (U.a l j).Nonempty := a_ne_empty_of_resents U hlj
  have hkne : (U.a k i).Nonempty := a_ne_empty_of_resents U hki
  have hXf_k : Xf k = U.a k i := by rw [hXfb, fill_c, hXb_z k (Ne.symm hjk), hXa_k]
  have hXf_i : Xf i = Y := by
    rw [hXfb, fill_of_ne U Xb k j i (by rw [hXb_z i hij, hXa_i]; exact hYne), hXb_z i hij, hXa_i]
  have hXf_l : Xf l = U.a l j := by
    rw [hXfb, fill_of_ne U Xb k j l (by rw [hXb_z l (Ne.symm hjl), hXa_l]; exact hlne),
      hXb_z l (Ne.symm hjl), hXa_l]
  have hXf_j : Xf j = B := by rw [hXfb, fill_e, hXb_j]
  have hXf_cases : ∀ z, z ≠ i → z ≠ j → z ≠ k → z ≠ l →
      Xf z = X z ∨ (X z = ∅ ∧ Xf z = U.a z k) := by
    intro z hzi hzj hzk hzl
    rcases fill_cases U Xb k j z with h | ⟨h0, -, -, h⟩
    · left; rw [hXfb, h, hXb_z z hzj, hXa_z z hzi hzj hzk hzl]
    · right; rw [hXb_z z hzj, hXa_z z hzi hzj hzk hzl] at h0
      exact ⟨h0, by rw [hXfb, h]⟩
  have hXf_ne : ∀ z, z ≠ i → z ≠ j → z ≠ k → z ≠ l → (X z).Nonempty → Xf z = X z := by
    intro z hzi hzj hzk hzl hz
    rcases hXf_cases z hzi hzj hzk hzl with h | ⟨h0, -⟩
    · exact h
    · rw [h0] at hz; simp at hz
  have hXaXf : ∀ z, Xa z ⊆ Xf z := by
    intro z
    by_cases hzj : z = j
    · subst hzj; rw [hXa_j]; exact Finset.empty_subset _
    · rw [hXfb, ← hXb_z z hzj]; exact fill_ge U Xb k j z
  have hXXf : ∀ z, z ≠ i → z ≠ j → z ≠ k → z ≠ l → X z ⊆ Xf z := by
    intro z hzi hzj hzk hzl; rw [← hXa_z z hzi hzj hzk hzl]; exact hXaXf z
  have hBk : I.v j (U.a j k) ≤ I.v j (Xf j) := by rw [hXf_j]; exact hBmax _ hcand
  -- resentment
  have hv : ∀ u, u ≠ j → I.v u (X u) ≤ I.v u (Xf u) := by
    intro u hu
    by_cases huk : u = k
    · subst huk; rw [hXf_k, hXk]; exact hmaxk j hjk
    by_cases hul : u = l
    · subst hul; rw [hXf_l, hXl]; exact hmaxl i hil
    by_cases hui : u = i
    · subst hui; rw [hXf_i]; exact le_of_lt hYv
    exact v_mono u (hXXf u hui hu huk hul)
  have hR : ∀ u w, u ≠ j → Resents U Xf u w → Resents U X u w :=
    fun u w hu h => ⟨h.1, lt_of_le_of_lt (hv u hu) h.2⟩
  have hkno : ∀ y, ¬ Resents U Xf k y := by
    intro y h; have h2 := h.2; rw [hXf_k] at h2
    exact absurd h2 (not_lt.2 (hmaxk y (Ne.symm h.1)))
  have hlno : ∀ y, ¬ Resents U Xf l y := by
    intro y h; have h2 := h.2; rw [hXf_l] at h2
    exact absurd h2 (not_lt.2 (hmaxl y (Ne.symm h.1)))
  have hN : ∀ u, ¬ Resents U Xf u j := by
    intro u h
    have hu := observation_2_12 I hI U X hXb0 j u l (hR u j h.1 h) hlj
    subst hu; exact hlno j h
  have hjnoi : ¬ Resents U Xf j i := by
    intro h; have h2 := h.2; rw [hXf_j] at h2; rw [hXf_j] at hBk
    exact absurd (h2.trans (hineq.trans_le hBk)) (lt_irrefl _)
  have hT : ∀ u w, u ≠ j → Resents U Xf u w → Xf w = X w := by
    intro u w hu h
    have hX' := hR u w hu h
    have hwk : w ≠ k := fun hw => hknr ⟨u, hw ▸ hX'⟩
    have hwl : w ≠ l := fun hw => hlnr ⟨u, hw ▸ hX'⟩
    have hwj : w ≠ j := by rintro rfl; exact hN u h
    have hwi : w ≠ i := by
      rintro rfl
      have := observation_2_12 I hI U X hXb0 w u k hX' hki
      subst this; exact hkno w h
    exact hXf_ne w hwi hwj hwk hwl (resented_nonempty U hXb0 hX')
  have hH0 : ∀ w, Resents U Xf j w → Xf w = U.a w j := by
    intro w h
    have hwj : w ≠ j := (h.1).symm
    have hwi : w ≠ i := by rintro rfl; exact hjnoi h
    have hnf : ¬ Disjoint (U.a j w) (allocated Xa) := by
      intro hfree
      have h2 := h.2; rw [hXf_j] at h2
      exact absurd h2 (not_lt.2 (hBmax _ ⟨⟨w, hwj, Or.inl rfl⟩, hfree⟩))
    obtain ⟨g, hga, hgA⟩ := Finset.not_disjoint_iff.1 hnf
    rw [HS7.mem_allocated] at hgA
    obtain ⟨z, hz⟩ := hgA
    have hgE : g ∈ I.graph.Eij j w := a_sub U j w hga
    rcases HS7.holder hOa hgE hz with rfl | rfl
    · rw [hXa_j] at hz; simp at hz
    · have hgin : g ∈ Xa z ∩ I.graph.Eij z j :=
        Finset.mem_inter.2 ⟨hz, by rw [Eij_comm]; exact hgE⟩
      have hcap : Xa z ∩ I.graph.Eij z j = U.a z j := by
        rcases hHa z hwj with h' | h' | h'
        · exact h'
        · rw [h'] at hgin; exact absurd hgin (Finset.disjoint_left.1 (U.disjoint j z) hga)
        · rw [h'] at hgin; simp at hgin
      by_cases hzl : z = l
      · subst hzl; exact hXf_l
      by_cases hzk : z = k
      · subst hzk
        have : Xa z ∩ I.graph.Eij z j = ∅ := by
          rw [hXa_k, Eij_comm]; exact inter_block_empty (a_sub U z i) (Ne.symm hij)
        rw [this] at hgin; simp at hgin
      rw [hXa_z z hwi hwj hzk hzl] at hcap hgin
      have hsub := (bundle_in_block U X hXs ⟨g, hgin⟩).1
      rw [hXf_ne z hwi hwj hzk hzl ⟨g, (Finset.mem_inter.1 hgin).1⟩, ← hcap]
      exact (Finset.inter_eq_left.2 hsub).symm
  have emp : ∀ (S : Finset (Fin m)) (z p u : Fin n) (T : Finset (Fin m)),
      S ⊆ I.graph.Eij z p → u ≠ p → S ∩ I.graph.Eij u z ⊆ T := by
    intro S z p u T h hu; rw [inter_block_empty h hu]; exact Finset.empty_subset _
  have hUf : IsUnitary U Xf := by
    intro u
    by_cases hul : u = l
    · subst hul
      exact ⟨HS7.holds_single U hjl (Or.inl hXf_l),
        topB U u (fun w hw => by rw [hXf_l]; exact hmaxl w hw)⟩
    by_cases huk : u = k
    · subst huk
      exact ⟨HS7.holds_single U hik (Or.inl hXf_k),
        topB U u (fun w hw => by rw [hXf_k]; exact hmaxk w hw)⟩
    by_cases huj : u = j
    · subst huj
      refine ⟨HS7.holds_single U hjB (by rw [hXf_j]; exact hBform), ?_⟩
      intro C hC hd
      rw [hXf_j]
      exact HS2.choose_dom U (fun z => hOa.2 z) hXa_j hHa hB C hC
        (Finset.disjoint_of_subset_right (alloc_mono hXaXf) hd)
    by_cases hui : u = i
    · subst hui
      refine ⟨?_, unitB U hO hUX hXaXf u (by rw [hXf_i]; exact le_of_lt hYv) ?_⟩
      · intro w hw
        unfold Holds; rw [hXf_i, hYblk w]
        split_ifs with h1 h2 h3
        · exact Or.inl rfl
        · subst h2; exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · intro k' hk'
        by_cases hk'l : k' = l
        · subst hk'l; right; rw [hXf_i]; exact v_mono u (a_sub_Yset U R Rl u k')
        by_cases hk'k : k' = k
        · subst hk'k; right; rw [hXf_i, ← hXi]; exact le_of_lt hYv
        left
        refine ⟨?_, ?_⟩
        · rw [hXi, Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left
            (a_sub U u k) (Eij_disj I.graph (Ne.symm hk'k)))]
          exact Finset.empty_subset _
        · by_cases hk'j : k' = j
          · subst hk'j; rw [hXj]; exact emp _ k' l u _ (a_sub U k' l) hil
          · rw [hXa_z k' hk' hk'j hk'k hk'l]; exact Finset.inter_subset_left
    refine ⟨?_, unitB U hO hUX hXaXf u (v_mono u (hXXf u hui huj huk hul)) ?_⟩
    · rcases hXf_cases u hui huj huk hul with h | ⟨-, h⟩
      · intro k' hk'
        have := (hUX u).1 k' hk'
        unfold Holds at this ⊢; rw [h]; exact this
      · exact HS7.holds_single U (Ne.symm huk) (Or.inl h)
    · intro k' hk'
      left
      refine ⟨by rw [hXa_z u hui huj huk hul]; exact Finset.inter_subset_left, ?_⟩
      by_cases hk'i : k' = i
      · subst hk'i; rw [hXi]; exact emp _ k' k u _ (a_sub U k' k) huk
      by_cases hk'j : k' = j
      · subst hk'j; rw [hXj]; exact emp _ k' l u _ (a_sub U k' l) hul
      by_cases hk'k : k' = k
      · subst hk'k; rw [hXk]; exact emp _ k' j u _ (a_sub U k' j) huj
      by_cases hk'l : k' = l
      · subst hk'l; rw [hXl]; exact emp _ k' i u _ (a_sub U k' i) hui
      rw [hXa_z k' hk'i hk'j hk'k hk'l]; exact Finset.inter_subset_left
  obtain ⟨hBas, hpath⟩ := basic_of U hI hH1 j hOf hUf hR hT hH0 hN
  -- members of `R_ℓ \ {j}`
  have hRlq : ∀ q, q ∈ Rl → q ≠ j → q ≠ i ∧ q ≠ k ∧ q ≠ l ∧ Xf q = U.a q l := by
    intro q hq hqj
    have hqi : q ≠ i := fun h => hiRl (h ▸ hq)
    have hqk : q ≠ k := fun h => hkRl (h ▸ hq)
    have hql : q ≠ l := fun h => hlRl (h ▸ hq)
    have hlq : Resents U X l q := by rw [hRldef, mem_resentedBy] at hq; exact hq
    refine ⟨hqi, hqk, hql, ?_⟩
    rw [hXf_ne q hqi hqj hqk hql (resented_nonempty U hXb0 hlq)]
    exact hXb0.2.2.2 l q hlq
  have hkn' : ¬ IsResented U Xf k := by
    rintro ⟨u, hu⟩
    by_cases huj : u = j
    · subst huj
      have h1 := hH0 k hu
      rw [hXf_k] at h1
      have := HS7.a_eq_empty U hij h1
      rw [this] at hkne; simp at hkne
    · exact hknr ⟨u, hR u k huj hu⟩
  have hin' : ¬ IsResented U Xf i := by
    rintro ⟨u, hu⟩
    by_cases huj : u = j
    · subst huj; exact hjnoi hu
    · have := observation_2_12 I hI U X hXb0 i u k (hR u i huj hu) hki
      subst this; exact hkno i hu
  set H : Finset (Fin n) := insert k (insert i (insert l (Rl.erase j))) with hHdef
  have hmemH : ∀ z, z ∈ H ↔ z = k ∨ z = i ∨ z = l ∨ (z ≠ j ∧ z ∈ Rl) := by
    intro z; simp [hHdef, Finset.mem_insert, Finset.mem_erase]
  have hjH : j ∉ H := by
    rw [hmemH]; rintro (h | h | h | ⟨h, -⟩)
    · exact hjk h
    · exact hij h.symm
    · exact hjl h
    · exact h rfl
  refine goodRT_of U hI Xf hBas H j hjH l ((hmemH l).2 (Or.inr (Or.inr (Or.inl rfl)))) ?_
    ⟨hXf_l, hlno⟩ (fun ⟨u, hu⟩ => hN u hu) (fun a b c h h' => Or.inl (hpath a b c h h')) ?_ _ ?_
  · intro r' hr' hne
    rw [hmemH] at hr'
    have hr'k : r' ≠ k := fun h => hr' (Or.inl h)
    have hr'i : r' ≠ i := fun h => hr' (Or.inr (Or.inl h))
    have hr'l : r' ≠ l := fun h => hr' (Or.inr (Or.inr (Or.inl h)))
    have hr'Rl : r' ∈ Rl → r' = j := fun h => by
      by_contra h'; exact hr' (Or.inr (Or.inr (Or.inr ⟨h', h⟩)))
    have hPk : Disjoint (Xf k) (U.a k r') ∨ Disjoint (Xf k) (U.a r' k) := by
      left; rw [hXf_k]
      exact Finset.disjoint_of_subset_left (a_sub U k i)
        (Finset.disjoint_of_subset_right (a_sub U k r') (Eij_disj I.graph (Ne.symm hr'i)))
    have hPq : ∀ q, q ∈ Rl → q ≠ j →
        Disjoint (Xf q) (U.a q r') ∨ Disjoint (Xf q) (U.a r' q) := by
      intro q hq hqj
      left; rw [(hRlq q hq hqj).2.2.2]
      exact Finset.disjoint_of_subset_left (a_sub U q l)
        (Finset.disjoint_of_subset_right (a_sub U q r') (Eij_disj I.graph (Ne.symm hr'l)))
    have hmemE : ∀ q, q ∈ H.erase l → q = k ∨ q = i ∨ (q ≠ j ∧ q ∈ Rl) := by
      intro q hq
      rw [Finset.mem_erase, hmemH] at hq
      rcases hq.2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd h hq.1
      · exact Or.inr (Or.inr h)
    by_cases hr'j : r' = j
    · subst hr'j
      obtain ⟨q, hqS, hqmax⟩ := (insert k (Rl.erase r')).exists_max_image
        (fun q => I.v r' (U.a r' q)) ⟨k, Finset.mem_insert_self _ _⟩
      rw [Finset.mem_insert, Finset.mem_erase] at hqS
      refine ⟨q, ?_, ?_, ?_⟩
      · rw [Finset.mem_erase, hmemH]
        rcases hqS with h | ⟨h1, h2⟩
        · exact ⟨h ▸ hkl, Or.inl h⟩
        · exact ⟨(hRlq q h2 h1).2.2.1, Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩
      · intro l' hl'
        rcases hmemE l' hl' with h | h | ⟨h1, h2⟩
        · exact hqmax l' (by rw [h]; exact Finset.mem_insert_self _ _)
        · rw [h]
          exact le_of_lt (hineq.trans_le (hqmax k (Finset.mem_insert_self _ _)))
        · exact hqmax l' (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h1, h2⟩))
      · rcases hqS with h | ⟨h1, h2⟩
        · rw [h]; exact hPk
        · exact hPq q h2 h1
    · obtain ⟨q, hq, hqmax⟩ := (H.erase l).exists_max_image (fun q => I.v r' (U.a r' q)) hne
      refine ⟨q, hq, hqmax, ?_⟩
      rcases hmemE q hq with h | h | ⟨h1, h2⟩
      · rw [h]; exact hPk
      · rw [h]; right; rw [hXf_i]
        rw [Finset.disjoint_left]; intro g hgY hga
        have hgE : g ∈ I.graph.Eij i r' := a_sub' U r' i hga
        have hgB : g ∈ Y ∩ I.graph.Eij i r' := Finset.mem_inter.2 ⟨hgY, hgE⟩
        rw [hYblk r', if_neg (fun h => hr'j (hr'Rl h)), if_neg hr'l] at hgB
        split_ifs at hgB
        · exact Finset.disjoint_left.1 (U.disjoint r' i) hga hgB
        · simp at hgB
      · exact hPq q h2 h1
  · intro z hz
    rw [hmemH] at hz
    have hzk : z ≠ k := fun h => hz (Or.inl h)
    have hzi : z ≠ i := fun h => hz (Or.inr (Or.inl h))
    have hzl : z ≠ l := fun h => hz (Or.inr (Or.inr (Or.inl h)))
    by_cases hzj : z = j
    · subst hzj; exact ⟨jB, hjB, by rw [hXf_j]; exact hBform⟩
    by_cases hzn : (X z).Nonempty
    · unfold HoldsExactlyOneUnit; rw [hXf_ne z hzi hzj hzk hzl hzn]
      rcases hXs.2 z with h' | h'
      · rw [h'] at hzn; simp at hzn
      · exact h'
    · have h0 : X z = ∅ := Finset.not_nonempty_iff_eq_empty.1 hzn
      have hfe := fill_empty U Xb k j z (by rw [hXb_z z hzj, hXa_z z hzi hzj hzk hzl]; exact h0)
        hzk hzj
      rw [← hXfb] at hfe
      exact ⟨k, Ne.symm hzk, Or.inl hfe⟩
  · intro Z hZ hZH hZn hZo hZ0
    have hkH : k ∈ H := (hmemH k).2 (Or.inl rfl)
    have hiH : i ∈ H := (hmemH i).2 (Or.inr (Or.inl rfl))
    have hlH : l ∈ H := (hmemH l).2 (Or.inr (Or.inr (Or.inl rfl)))
    have hZk : Z k = U.a k i := (hZH k hkH).trans hXf_k
    refine ⟨hZ, k, i, ⟨Ne.symm hik, hZn k hkH hkl hkn', hZn i hiH hil hin', Or.inl hZk⟩, ?_, ?_⟩
    · intro x hx
      by_cases hxH : x ∈ H
      · rcases (hmemH x).1 hxH with h | h | h | ⟨h1, h2⟩
        · subst h; exact ⟨i, hik, Or.inl hZk⟩
        · exact absurd h hx
        · subst h; exact ⟨j, hjl, Or.inl ((hZH x hlH).trans hXf_l)⟩
        · exact ⟨l, Ne.symm (hRlq x h2 h1).2.2.1, Or.inl ((hZH x hxH).trans (hRlq x h2 h1).2.2.2)⟩
      · exact hZo x hxH
    · intro y h
      have h2 := h.2; rw [hZk] at h2
      exact absurd h2 (not_lt.2 (hmaxk y (Ne.symm h.1)))

end C2

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

variable {n m : ℕ}

/-- the value queries needed to know the resent relation -/
noncomputable def rq {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun u => (u, X u)) ++
    (List.finRange n).flatMap (fun u => (List.finRange n).map (fun w => (u, a u w)))

lemma rq_length {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (rq a X).length = n + n * n := by
  simp [rq, List.length_flatMap, List.sum_replicate]

/-- the resent relation computed from a table of values -/
def rtab {n m : ℕ} (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (w : Fin n → Finset (Fin m) → ℝ) (u v : Fin n) : Prop :=
  u ≠ v ∧ w u (X u) < w u (a u v)

lemma rtab_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) :
    rtab U.a X (OracleProg.restrictTo (rq U.a X) I.v) = Resents U X := by
  funext u v
  have h1 : (u, X u) ∈ rq U.a X := by simp [rq]
  have h2 : (u, U.a u v) ∈ rq U.a X := by simp [rq]
  simp only [rtab, Resents, OracleProg.restrictTo_of_mem h1, OracleProg.restrictTo_of_mem h2]

/-- precondition of the Case 2 route of Lemma H.3 -/
def Case2OK {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i j k l : Fin n) :
    Prop :=
  ∀ B, IsChoose U (c2A U.a X (Yset I.graph U.a U.b (resentedSet U X) (resentedBy U X l) i l)
      i j k l) j B →
    GoodRT U (c2F U.a X (Yset I.graph U.a U.b (resentedSet U X) (resentedBy U X l) i l)
      i j k l B) j (Pre75 U)

theorem c2R : PolyTimeEFXFrom4 (fun n m I U X i j k l => Case2OK U X i j k l) := by
  refine route_poly (fun n m Γ a b X i j k l => rq a X) (Polynomial.X + Polynomial.X ^ 2)
    (fun n m Γ a b X i j k l => by
      rw [rq_length]
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      nlinarith)
    (fun n m Γ a b X i j k l w => c2A a X (Yset Γ a b
      (Finset.univ.filter fun q => ∃ u, rtab a X w u q) (Finset.univ.filter (rtab a X w l)) i l)
      i j k l)
    (fun n m Γ a b X i j k l w => j)
    (fun n m Γ a b X i j k l w B => c2F a X (Yset Γ a b
      (Finset.univ.filter fun q => ∃ u, rtab a X w u q) (Finset.univ.filter (rtab a X w l)) i l)
      i j k l B)
    lemma_7_5 ?_
  intro n m I U X i j k l hI hP B hB
  rw [rtab_eq U X] at hB ⊢
  have hRs : (Finset.univ.filter fun q => ∃ u, Resents U X u q) = resentedSet U X := by
    ext q; rw [mem_resentedSet, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hRl : (Finset.univ.filter (Resents U X l)) = resentedBy U X l := by
    ext q; rw [mem_resentedBy, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [hRs, hRl] at hB ⊢
  exact hP B hB

section Facts

variable {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)

lemma Aset_a' {x j : Fin n} (hne : j ≠ x) (hxj : X x ∩ I.graph.Eij x j = ∅)
    (hjx : X j ∩ I.graph.Eij x j = ∅) : U.a x j ⊆ Aset U X x := by
  intro g hg; unfold Aset
  refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j, ?_, hg⟩)
  simp [hne, hxj, hjx]

lemma Aset_b' {x j : Fin n} (hne : j ≠ x) (hxj : X x ∩ I.graph.Eij x j = ∅)
    (hjx : (X j ∩ I.graph.Eij x j).Nonempty) : I.graph.Eij x j \ X j ⊆ Aset U X x := by
  intro g hg; unfold Aset
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, ?_, hg⟩)
  simp [hne, hxj, hjx]

/-- Not main case E forces `X_k = a_{k,j}` (nonempty) for a case-G witness. -/
theorem fact_Xk (hI : I.Cancelable) (hX : IsSimpleHeightOne U X) (hE : ¬ CondE U X)
    (i j k l : Fin n) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hki : Resents U X k i) (hlj : Resents U X l j)
    (hYj : I.v j (X j) <
      I.v j (Yset I.graph U.a U.b (resentedSet U X) (resentedBy U X k) j k)) :
    X k = U.a k j ∧ (U.a k j).Nonempty := by
  have hXs : IsSimple U X := hX.1
  have hXb0 : IsBasic U X := hX.1.1
  have hH1 : IsHeightOne U X := hX.2
  have hXj : X j = U.a j l := hXb0.2.2.2 l j hlj
  have hknr : ¬ IsResented U X k := fun ⟨z, hz⟩ => hH1.2 z k i hz hki
  have hlnr : ¬ IsResented U X l := fun ⟨z, hz⟩ => hH1.2 z l j hz hlj
  have hjno : ∀ y, ¬ Resents U X j y := fun y h => hH1.2 l j y hlj h
  set R := resentedSet U X with hRdef
  set Rk := resentedBy U X k with hRkdef
  have hRkR : Rk ⊆ R := by
    intro q hq; rw [hRdef, mem_resentedSet]; rw [hRkdef, mem_resentedBy] at hq; exact ⟨k, hq⟩
  have hkR : k ∉ R := by rw [hRdef, mem_resentedSet]; exact hknr
  have hlR : l ∉ R := by rw [hRdef, mem_resentedSet]; exact hlnr
  -- `X_j` misses every block `E_{j,q}` with `q ≠ l`
  have hXjq : ∀ q, q ≠ l → X j ∩ I.graph.Eij j q = ∅ := by
    intro q hq; rw [hXj]
    exact Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left (a_sub U j l) (Eij_disj I.graph (Ne.symm hq)))
  by_contra hcon
  apply hE
  refine ⟨j, l, hlj, lt_of_lt_of_le hYj ?_⟩
  refine le_of_blocks hI j _ (fun q => Aset U X j ∩ I.graph.Eij j q)
    (fun q _ => Finset.inter_subset_right) ?_ _ ?_
  · intro q hqj
    rw [Yblock U R Rk j k q hRkR hkR]
    split_ifs with h1 h2 h3
    · -- `q ∈ R_k`
      have hkq : Resents U X k q := by rw [hRkdef, mem_resentedBy] at h1; exact h1
      have hql : q ≠ l := fun h => hlR (h ▸ hRkR h1)
      refine v_mono j (Finset.subset_inter (Aset_a' U X hqj (hXjq q hql) ?_) (a_sub U j q))
      rw [hXb0.2.2.2 k q hkq]; exact inter_block_empty (a_sub U q k) hjk
    · -- `q = k`
      subst h2
      by_cases hk0 : (X q ∩ I.graph.Eij j q).Nonempty
      · have hk0' : (X q ∩ I.graph.Eij q j).Nonempty := by rw [Eij_comm]; exact hk0
        rcases hXs.2 q with h | ⟨w, hw, h | h⟩
        · rw [h] at hk0; simp at hk0
        · have hwj : w = j := by
            obtain ⟨g, hg⟩ := hk0'
            rw [h] at hg
            exact Eij_right_eq (a_sub U q w (Finset.mem_inter.1 hg).1) (Finset.mem_inter.1 hg).2
          subst hwj
          exact absurd ⟨h, by rw [← h]; obtain ⟨g, hg⟩ := hk0; exact ⟨g, (Finset.mem_inter.1 hg).1⟩⟩
            hcon
        · have hwj : w = j := by
            obtain ⟨g, hg⟩ := hk0'
            rw [h] at hg
            exact Eij_right_eq (b_sub' U w q (Finset.mem_inter.1 hg).1) (Finset.mem_inter.1 hg).2
          subst hwj
          refine v_mono w (Finset.subset_inter ?_ (a_sub U w q))
          refine subset_trans ?_ (Aset_b' U X hqj (hXjq q hkl) hk0)
          rw [h, ← a_eq]
      · have hk0e : X q ∩ I.graph.Eij j q = ∅ := Finset.not_nonempty_iff_eq_empty.1 hk0
        exact v_mono j (Finset.subset_inter (Aset_a' U X hqj (hXjq q hkl) hk0e) (a_sub U j q))
    · -- `q ∈ R \ R_k`
      have hqr : IsResented U X q := by rw [hRdef, mem_resentedSet] at h3; exact h3
      obtain ⟨u, hu⟩ := hqr
      have hql : q ≠ l := fun h => hlR (h ▸ h3)
      have huj : j ≠ u := fun h => hjno q (h ▸ hu)
      have hXq : X q ∩ I.graph.Eij j q = ∅ := by
        rw [hXb0.2.2.2 u q hu]; exact inter_block_empty (a_sub U q u) huj
      exact (v_bji_le U j q).trans
        (v_mono j (Finset.subset_inter (Aset_a' U X hqj (hXjq q hql) hXq) (a_sub U j q)))
    · exact v_empty_le _ _
  · apply v_mono
    exact (Finset.biUnion_subset.2 fun q _ => Finset.inter_subset_left).trans
      Finset.subset_union_left

end Facts

end PKG_H
end EFXMultigraph




namespace EFXMultigraph
namespace PKG_H

theorem H3_main : PolyTimeEFXFrom fun n m I U X => InMainCaseG U X := by
  have h := PolyTimeEFXFrom4.exists (or4 (takeR (fun _ _ _ _ l => l) (fun _ i _ _ _ => i))
    (or4 (takeR (fun _ _ _ k _ => k) (fun _ _ j _ _ => j)) c2R))
  refine h.mono ?_
  intro n m I U X hI hG
  obtain ⟨hX, hA, hB, hC, hD, hE, hF, i, j, k, l, hnd, hki, hlj, hYj, hYi⟩ := hG
  refine ⟨i, j, k, l, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  obtain ⟨⟨hij, hik, hil⟩, ⟨hjk, hjl⟩, hkl⟩ := hnd
  have hXb0 : IsBasic U X := hX.1.1
  have hH1 : IsHeightOne U X := hX.2
  have hXi : X i = U.a i k := hXb0.2.2.2 k i hki
  have hXj : X j = U.a j l := hXb0.2.2.2 l j hlj
  have hknr : ¬ IsResented U X k := fun ⟨z, hz⟩ => hH1.2 z k i hz hki
  have hlnr : ¬ IsResented U X l := fun ⟨z, hz⟩ => hH1.2 z l j hz hlj
  obtain ⟨hXk, hakj⟩ := fact_Xk U X hI hX hE i j k l hjk hjl hkl hki hlj hYj
  obtain ⟨hXl, hali⟩ := fact_Xk U X hI hX hE j i l k hil hik (Ne.symm hkl) hlj hki hYi
  have F3 : I.v i (U.a i l) ≤ I.v i (X i) := by
    by_contra h
    apply hC
    refine ⟨j, i, l, k, ?_, hlj, hki, lt_of_lt_of_le (not_le.1 h)
      (v_mono i Finset.subset_union_right)⟩
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      and_true, not_false_eq_true]
    exact ⟨⟨Ne.symm hij, hjl, hjk⟩, ⟨hil, hik⟩, Ne.symm hkl⟩
  have F4 : I.v j (U.a j k) ≤ I.v j (X j) := by
    by_contra h
    apply hC
    refine ⟨i, j, k, l, ?_, hki, hlj, lt_of_lt_of_le (not_le.1 h)
      (v_mono j Finset.subset_union_right)⟩
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, List.nodup_nil,
      and_true, not_false_eq_true]
    exact ⟨⟨hij, hik, hil⟩, ⟨hjk, hjl⟩, hkl⟩
  have he_l : ∀ r u, u ≠ l → u ≠ r → (X l ∩ I.graph.Eij l u).Nonempty →
      I.v u (U.a u l) ≤ I.v u (X u) := by
    intro r u hul hur ⟨g, hg⟩
    rw [hXl] at hg
    have := Eij_right_eq (a_sub U l i (Finset.mem_inter.1 hg).1) (Finset.mem_inter.1 hg).2
    subst this; exact F3
  have he_k : ∀ r u, u ≠ k → u ≠ r → (X k ∩ I.graph.Eij k u).Nonempty →
      I.v u (U.a u k) ≤ I.v u (X u) := by
    intro r u huk hur ⟨g, hg⟩
    rw [hXk] at hg
    have := Eij_right_eq (a_sub U k j (Finset.mem_inter.1 hg).1) (Finset.mem_inter.1 hg).2
    subst this; exact F4
  obtain ⟨hrl, hmaxl⟩ := rOf_spec U l j hjl
  obtain ⟨hrk, hmaxk⟩ := rOf_spec U k i hik
  have hlr : Resents U X l (rOf U l) := ⟨Ne.symm hrl, lt_of_lt_of_le hlj.2 (hmaxl j hjl)⟩
  have hkr : Resents U X k (rOf U k) := ⟨Ne.symm hrk, lt_of_lt_of_le hki.2 (hmaxk i hik)⟩
  have hrli : rOf U l ≠ i := by
    intro h; have h2 := hlr.2; rw [h, hXl] at h2; exact lt_irrefl _ h2
  have hrlk : rOf U l ≠ k := fun h => hknr ⟨l, h ▸ hlr⟩
  have hrkj : rOf U k ≠ j := by
    intro h; have h2 := hkr.2; rw [h, hXk] at h2; exact lt_irrefl _ h2
  have hrkl : rOf U k ≠ l := fun h => hlnr ⟨k, h ▸ hkr⟩
  have hine : (X i).Nonempty := resented_nonempty U hXb0 hki
  have hjne : (X j).Nonempty := resented_nonempty U hXb0 hlj
  by_cases hA1 : rOf U l ≠ j
  · left
    exact h2_good U X hI hX l j k i k hlj hXk hknr hakj (Ne.symm hkl) hjk hA1 hrlk
      (Ne.symm hrli) hil hine (by rw [hXi]; exact a_sub U i k) (Ne.symm hik) (Ne.symm hrlk) hkl
      (by rw [hXk]; exact hakj) (he_l _)
  rw [not_ne_iff] at hA1
  by_cases hB1 : I.v j (U.a j k) ≤ I.v j (U.a j i)
  · left
    exact case1_good U X hI hX i j k l hij hik hil hjk hjl hkl hlj hki hXk hakj hknr hA1 hB1
      (he_l j)
  by_cases hC1 : rOf U k ≠ i
  · right; left
    exact h2_good U X hI hX k i l j l hki hXl hlnr hali hkl hil hC1 hrkl (Ne.symm hrkj) hjk hjne
      (by rw [hXj]; exact a_sub U j l) (Ne.symm hjl) (Ne.symm hrkl) (Ne.symm hkl)
      (by rw [hXl]; exact hali) (he_k _)
  rw [not_ne_iff] at hC1
  right; right
  rw [hA1] at hmaxl
  rw [hC1] at hmaxk
  exact fun B hB => case2_main U X hI hX i j k l hij hik hil hjk hjl hkl hki hlj hXk hXl hmaxl
    hmaxk (not_le.1 hB1) hYi B hB

end PKG_H
end EFXMultigraph

open EFXMultigraph in
theorem solution : PolyTimeEFXFrom fun n m I U X => InMainCaseG U X :=
  EFXMultigraph.PKG_H.H3_main
