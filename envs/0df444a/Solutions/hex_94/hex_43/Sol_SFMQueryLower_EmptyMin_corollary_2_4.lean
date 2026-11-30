-- Prove2me | solution 1 for SFMQueryLower.EmptyMin.corollary_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:10:30.041268+00:00
-- url     : https://prove2.me/submissions/b247516d-cb92-44a6-8e24-1b4bf7b5179c

import Definitions.hex_45.hex_cf.Def_SFMQueryLower_EmptyMin_EmptyMinProblem
import Definitions.hex_a3.hex_5c.Def_SFMQueryLower_EmptyMin_HardFamily
set_option autoImplicit false
open scoped ENNReal
open MeasureTheory
namespace SFMQueryLower.EmptyMin
namespace SQ

noncomputable def A_nestCore {n : ℕ} (V P R : Finset (Fin n)) (w : ℕ) (g : Finset (Fin n) → ℝ)
    (A : Finset (Fin n)) : ℝ :=
  if ¬ Disjoint A R then (w : ℝ) * V.card * (V \ A).card
  else if ¬ P ⊆ A then (w : ℝ) * A.card
  else g (A \ P)

lemma A_card_sdiff_union {n : ℕ} {V A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    ((V \ A).card : ℝ) = (V \ (A ∪ B)).card + (B \ A).card := by
  have h1 : V \ A = (V \ (A ∪ B)) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hv, ha⟩; by_cases hb : x ∈ B
      · right; exact ⟨hb, ha⟩
      · left; exact ⟨hv, by tauto⟩
    · rintro (⟨hv, h⟩ | ⟨hb, ha⟩)
      · exact ⟨hv, by tauto⟩
      · exact ⟨hB hb, ha⟩
  have h2 : Disjoint (V \ (A ∪ B)) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_sdiff, Finset.mem_union] at hx hx'; tauto
  rw [h1, Finset.card_union_of_disjoint h2]; push_cast; ring

lemma A_card_sdiff_inter {n : ℕ} {V A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    ((V \ (A ∩ B)).card : ℝ) = (V \ B).card + (B \ A).card := by
  have h1 : V \ (A ∩ B) = (V \ B) ∪ (B \ A) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hv, h⟩; by_cases hb : x ∈ B
      · right; exact ⟨hb, fun ha => h ⟨ha, hb⟩⟩
      · left; exact ⟨hv, hb⟩
    · rintro (⟨hv, h⟩ | ⟨hb, ha⟩)
      · exact ⟨hv, fun h' => h h'.2⟩
      · exact ⟨hB hb, fun h' => ha h'.1⟩
  have h2 : Disjoint (V \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_sdiff] at hx hx'; tauto
  rw [h1, Finset.card_union_of_disjoint h2]; push_cast; ring

lemma A_card_union_inter {n : ℕ} (A B : Finset (Fin n)) :
    ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by
  have := Finset.card_union_add_card_inter A B
  exact_mod_cast this

/-- bound (3) -/
lemma A_core_disj_bound {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A : Finset (Fin n)} (hA : Disjoint A R) :
    -1 ≤ A_nestCore V P R w g A ∧ A_nestCore V P R w g A ≤ (w : ℝ) * A.card := by
  unfold A_nestCore
  rw [if_neg (not_not.mpr hA)]
  by_cases h : P ⊆ A
  · rw [if_neg (not_not.mpr h)]
    have hc : 1 ≤ A.card := by
      obtain ⟨x, hx⟩ := hP
      exact Finset.card_pos.mpr ⟨x, h hx⟩
    have hc' : (1:ℝ) ≤ A.card := by exact_mod_cast hc
    have hw : (0:ℝ) ≤ w := by positivity
    refine ⟨(hg _).1, ?_⟩
    have := (hg (A \ P)).2
    nlinarith
  · rw [if_pos h]
    constructor
    · have : (0:ℝ) ≤ (w : ℝ) * A.card := by positivity
      linarith
    · exact le_rfl

lemma A_core_ge {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    (A : Finset (Fin n)) : -1 ≤ A_nestCore V P R w g A := by
  by_cases hA : Disjoint A R
  · exact (A_core_disj_bound hP hg hA).1
  · unfold A_nestCore; rw [if_pos hA]
    have : (0:ℝ) ≤ (w : ℝ) * V.card * (V \ A).card := by positivity
    linarith

lemma A_core_submod {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) {w : ℕ} (hw : 0 < w)
    {g : Finset (Fin n) → ℝ} (hgs : NonmonotoneSubmod.Shared.Submodular g)
    (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A B : Finset (Fin n)} (hA : A ⊆ V) (hB : B ⊆ V) :
    A_nestCore V P R w g (A ∪ B) + A_nestCore V P R w g (A ∩ B) ≤
      A_nestCore V P R w g A + A_nestCore V P R w g B := by
  -- trivial nested cases
  by_cases hAB : A ⊆ B
  · rw [Finset.union_eq_right.mpr hAB, Finset.inter_eq_left.mpr hAB, add_comm]
  by_cases hBA : B ⊆ A
  · rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
  have hBA1 : (1:ℝ) ≤ (B \ A).card := by
    have : (B \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hBA (Finset.sdiff_eq_empty_iff_subset.mp h)
    exact_mod_cast Finset.card_pos.mpr this
  have hAB1 : (1:ℝ) ≤ (A \ B).card := by
    have : (A \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h; exact hAB (Finset.sdiff_eq_empty_iff_subset.mp h)
    exact_mod_cast Finset.card_pos.mpr this
  have hwr : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hV : ((A ∩ B).card : ℝ) + 1 ≤ V.card := by
    have h1 : (A ∩ B).card < B.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.inter_subset_right, ?_⟩
      intro h; exact hBA (fun x hx => (Finset.mem_inter.mp (h hx)).1)
    have h2 : B.card ≤ V.card := Finset.card_le_card hB
    have : (A ∩ B).card + 1 ≤ V.card := by omega
    exact_mod_cast this
  have hV' : ((A ∩ B).card : ℝ) + 1 ≤ V.card := hV
  -- general case analysis
  by_cases hAR : Disjoint A R
  · by_cases hBR : Disjoint B R
    · -- Case 2
      have hUR : Disjoint (A ∪ B) R := Finset.disjoint_union_left.mpr ⟨hAR, hBR⟩
      have hIR : Disjoint (A ∩ B) R := Finset.disjoint_of_subset_left Finset.inter_subset_left hAR
      have hU := A_core_disj_bound (V := V) hP hg hUR
      have hcu := A_card_union_inter A B
      by_cases hPA : P ⊆ A
      · by_cases hPB : P ⊆ B
        · -- 2a
          have hPI : P ⊆ A ∩ B := Finset.subset_inter hPA hPB
          have hPU : P ⊆ A ∪ B := hPA.trans Finset.subset_union_left
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_neg (not_not.mpr hPI),
            if_neg (not_not.mpr hPA), if_neg (not_not.mpr hPB)]
          have := hgs (A \ P) (B \ P)
          have eu : (A \ P) ∪ (B \ P) = (A ∪ B) \ P := by
            ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          have ei : (A \ P) ∩ (B \ P) = (A ∩ B) \ P := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [eu, ei] at this
          linarith
        · -- 2c
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPB (h.trans Finset.inter_subset_right)
          have hPU : P ⊆ A ∪ B := hPA.trans Finset.subset_union_left
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_pos hPI,
            if_neg (not_not.mpr hPA), if_pos hPB]
          have h1 := (hg (A \ P)).1
          have h2 := (hg ((A ∪ B) \ P)).2
          have hb : (B.card : ℝ) = (A ∩ B).card + (B \ A).card := by
            have := Finset.card_inter_add_card_sdiff B A
            rw [Finset.inter_comm] at this; exact_mod_cast this.symm
          nlinarith
      · by_cases hPB : P ⊆ B
        · -- 2c symmetric
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPA (h.trans Finset.inter_subset_left)
          have hPU : P ⊆ A ∪ B := hPB.trans Finset.subset_union_right
          unfold A_nestCore
          rw [if_neg (not_not.mpr hUR), if_neg (not_not.mpr hIR), if_neg (not_not.mpr hAR),
            if_neg (not_not.mpr hBR), if_neg (not_not.mpr hPU), if_pos hPI,
            if_pos hPA, if_neg (not_not.mpr hPB)]
          have h1 := (hg (B \ P)).1
          have h2 := (hg ((A ∪ B) \ P)).2
          have ha : (A.card : ℝ) = (A ∩ B).card + (A \ B).card := by
            have := Finset.card_inter_add_card_sdiff A B
            exact_mod_cast this.symm
          nlinarith
        · -- 2b
          have hPI : ¬ P ⊆ A ∩ B := fun h => hPA (h.trans Finset.inter_subset_left)
          have e1 : A_nestCore V P R w g (A ∩ B) = (w : ℝ) * (A ∩ B).card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hIR), if_pos hPI]
          have e2 : A_nestCore V P R w g A = (w : ℝ) * A.card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hAR), if_pos hPA]
          have e3 : A_nestCore V P R w g B = (w : ℝ) * B.card := by
            unfold A_nestCore; rw [if_neg (not_not.mpr hBR), if_pos hPB]
          rw [e1, e2, e3]
          nlinarith [hU.2]
    · -- Case 1 with B meeting R
      have hUR : ¬ Disjoint (A ∪ B) R := fun h => hBR (Finset.disjoint_of_subset_left
        Finset.subset_union_right h)
      have hIR : Disjoint (A ∩ B) R := Finset.disjoint_of_subset_left Finset.inter_subset_left hAR
      have hI := A_core_disj_bound (V := V) hP hg hIR
      have hAge := A_core_ge (V := V) (R := R) hP hg A
      have e1 : A_nestCore V P R w g (A ∪ B) = (w : ℝ) * V.card * (V \ (A ∪ B)).card := by
        unfold A_nestCore; rw [if_pos hUR]
      have e2 : A_nestCore V P R w g B = (w : ℝ) * V.card * (V \ B).card := by
        unfold A_nestCore; rw [if_pos hBR]
      have hcB := A_card_sdiff_union hB hA
      rw [Finset.union_comm B A] at hcB
      rw [e1, e2, hcB]
      have hVc : (0:ℝ) ≤ V.card := by positivity
      have hwV : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
      have k1 : (w : ℝ) * V.card ≤ (w : ℝ) * V.card * (A \ B).card := by nlinarith
      have k2 : (w : ℝ) * (A ∩ B).card ≤ (w : ℝ) * (V.card - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith [hI.2]
  · -- Case 1 with A meeting R
    have hUR : ¬ Disjoint (A ∪ B) R := fun h => hAR (Finset.disjoint_of_subset_left
      Finset.subset_union_left h)
    have e1 : A_nestCore V P R w g (A ∪ B) = (w : ℝ) * V.card * (V \ (A ∪ B)).card := by
      unfold A_nestCore; rw [if_pos hUR]
    have e2 : A_nestCore V P R w g A = (w : ℝ) * V.card * (V \ A).card := by
      unfold A_nestCore; rw [if_pos hAR]
    have hcA := A_card_sdiff_union hA hB
    by_cases hIR : Disjoint (A ∩ B) R
    · have hI := A_core_disj_bound (V := V) hP hg hIR
      have hBge := A_core_ge (V := V) (R := R) hP hg B
      rw [e1, e2, hcA]
      have hVc : (0:ℝ) ≤ V.card := by positivity
      have hwV : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
      have k1 : (w : ℝ) * V.card ≤ (w : ℝ) * V.card * (B \ A).card := by nlinarith
      have k2 : (w : ℝ) * (A ∩ B).card ≤ (w : ℝ) * (V.card - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith [hI.2]
    · have hBR : ¬ Disjoint B R := fun h => hIR (Finset.disjoint_of_subset_left
        Finset.inter_subset_right h)
      have e3 : A_nestCore V P R w g (A ∩ B) = (w : ℝ) * V.card * (V \ (A ∩ B)).card := by
        unfold A_nestCore; rw [if_pos hIR]
      have e4 : A_nestCore V P R w g B = (w : ℝ) * V.card * (V \ B).card := by
        unfold A_nestCore; rw [if_pos hBR]
      rw [e1, e2, e3, e4, hcA, A_card_sdiff_inter hA hB]
      ring_nf; exact le_refl _

/-- range bound of the core on subsets of `V`. -/
lemma A_core_range {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) (hR : R.Nonempty)
    (hRV : R ⊆ V) {w : ℕ}
    {g : Finset (Fin n) → ℝ} (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1)
    {A : Finset (Fin n)} (hA : A ⊆ V) :
    -1 ≤ A_nestCore V P R w g A ∧
      A_nestCore V P R w g A ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
  refine ⟨A_core_ge hP hg A, ?_⟩
  have hw : (0:ℝ) ≤ w := by positivity
  have hV1 : 1 ≤ V.card := by
    obtain ⟨x, hx⟩ := hR; exact Finset.card_pos.mpr ⟨x, hRV hx⟩
  have hV1' : (1:ℝ) ≤ V.card := by exact_mod_cast hV1
  by_cases hAR : Disjoint A R
  · have h := (A_core_disj_bound (V := V) hP hg hAR).2
    have hc : A.card + 1 ≤ V.card := by
      have : A ∪ R ⊆ V := Finset.union_subset hA hRV
      have h2 := Finset.card_le_card this
      rw [Finset.card_union_of_disjoint hAR] at h2
      have : 1 ≤ R.card := Finset.card_pos.mpr hR
      omega
    have hc' : (A.card : ℝ) + 1 ≤ V.card := by exact_mod_cast hc
    have : (w : ℝ) * A.card ≤ (w : ℝ) * ((V.card : ℝ) - 1) := by
      apply mul_le_mul_of_nonneg_left _ hw; linarith
    have : (w : ℝ) * ((V.card : ℝ) - 1) ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
      have h0 : (0:ℝ) ≤ (w : ℝ) * ((V.card : ℝ) - 1) := by
        apply mul_nonneg hw; linarith
      nlinarith
    linarith
  · unfold A_nestCore; rw [if_pos hAR]
    have hA1 : 1 ≤ A.card := by
      rw [Finset.not_disjoint_iff] at hAR
      obtain ⟨x, hx, -⟩ := hAR; exact Finset.card_pos.mpr ⟨x, hx⟩
    have hc : ((V \ A).card : ℝ) ≤ (V.card : ℝ) - 1 := by
      rw [Finset.card_sdiff_of_subset hA]
      have : A.card ≤ V.card := Finset.card_le_card hA
      push_cast [this]; have : (1:ℝ) ≤ A.card := by exact_mod_cast hA1
      linarith
    have h0 : (0:ℝ) ≤ (w : ℝ) * V.card := by positivity
    exact mul_le_mul_of_nonneg_left hc h0

/-- General nesting lemma: `h S = core (S ∩ V)`. -/
theorem A_nest_general {n : ℕ} {V P R : Finset (Fin n)} (hP : P.Nonempty) (hR : R.Nonempty)
    (hRV : R ⊆ V) {w : ℕ} (hw : 0 < w)
    {g : Finset (Fin n) → ℝ} (hgs : NonmonotoneSubmod.Shared.Submodular g)
    (hg : ∀ S, -1 ≤ g S ∧ g S ≤ (w : ℝ) - 1) :
    NonmonotoneSubmod.Shared.Submodular (fun S => A_nestCore V P R w g (S ∩ V)) ∧
    ∀ S, -1 ≤ A_nestCore V P R w g (S ∩ V) ∧
      A_nestCore V P R w g (S ∩ V) ≤ (w : ℝ) * V.card * ((V.card : ℝ) - 1) := by
  refine ⟨fun S T => ?_, fun S => A_core_range hP hR hRV hg Finset.inter_subset_right⟩
  simp only
  rw [Finset.union_inter_distrib_right, Finset.inter_inter_distrib_right]
  exact A_core_submod hP hw hgs hg Finset.inter_subset_right Finset.inter_subset_right

end SQ
end SFMQueryLower.EmptyMin
namespace SFMQueryLower.EmptyMin
namespace SQ

lemma A_mem_rg {n k : ℕ} (π : OrderedPartition n k) (i : ℕ) (x : Fin n) :
    x ∈ remainingGround π i ↔ ∀ j : Fin k, i ≤ j.val → x ∉ goodBlock π j ∧ x ∉ badBlock π j := by
  unfold remainingGround
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists, not_and]
  constructor
  · intro h j hj
    have := h j
    rw [if_pos hj] at this
    simpa [Finset.mem_union, not_or] using this
  · intro h j
    split_ifs with hj
    · simpa [Finset.mem_union, not_or] using h j hj
    · simp

lemma A_block_disj {n k : ℕ} (π : OrderedPartition n k) {j l : Fin k} {b c : Bool}
    (h : (j, b) ≠ (l, c)) {x : Fin n} (hx : x ∈ π.val j b) : x ∉ π.val l c := by
  have := π.prop.2.1 (j, b) (l, c) h
  exact Finset.disjoint_left.mp this hx

lemma A_block_sub_rg {n k : ℕ} (π : OrderedPartition n k) {J : Fin k} (b : Bool) {i : ℕ}
    (hJ : J.val < i) : π.val J b ⊆ remainingGround π i := by
  intro x hx
  rw [A_mem_rg]
  intro j hj
  have hne : j ≠ J := by intro h; subst h; omega
  constructor
  · exact A_block_disj π (by intro h; exact hne (Prod.mk.inj h).1.symm) hx
  · exact A_block_disj π (by intro h; exact hne (Prod.mk.inj h).1.symm) hx

lemma A_rg_step {n k : ℕ} (π : OrderedPartition n k) (j : ℕ) (hj : j < k) :
    remainingGround π j =
      remainingGround π (j + 1) \ (goodBlock π ⟨j, hj⟩ ∪ badBlock π ⟨j, hj⟩) := by
  ext x
  rw [Finset.mem_sdiff, A_mem_rg, A_mem_rg]
  simp only [Finset.mem_union, not_or]
  constructor
  · intro h
    exact ⟨fun l hl => h l (by omega), h ⟨j, hj⟩ le_rfl⟩
  · rintro ⟨h1, h2⟩ l hl
    by_cases hl' : l.val = j
    · have : l = ⟨j, hj⟩ := Fin.ext hl'
      subst this; exact h2
    · exact h1 l (by omega)

lemma A_rg_zero {n k : ℕ} (π : OrderedPartition n k) : remainingGround π 0 = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  rw [A_mem_rg]
  intro h
  obtain ⟨j, b, hx⟩ := π.prop.2.2 x
  have := h j (Nat.zero_le _)
  cases b
  · exact this.1 hx
  · exact this.2 hx

lemma A_rg_top {n k : ℕ} (π : OrderedPartition n k) : remainingGround π k = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  rw [A_mem_rg]
  intro j hj
  exact absurd j.2 (by omega)

lemma A_hardAux_succ {n k : ℕ} (π : OrderedPartition n k) (b : Bool) (j : ℕ) (hj : j < k)
    (S : Finset (Fin n)) :
    ((hardAux π b (j + 1) S : ℤ) : ℝ) =
      A_nestCore (remainingGround π (j + 1)) (goodBlock π ⟨j, hj⟩) (badBlock π ⟨j, hj⟩)
        (layerWeight π j) (fun X => ((hardAux π b j X : ℤ) : ℝ)) (S ∩ remainingGround π (j + 1)) := by
  simp only [hardAux, dif_pos hj]
  unfold A_nestCore
  split_ifs <;> push_cast <;> rfl

theorem A_hard_aux_submod {n k : ℕ} (π : OrderedPartition n k) (b : Bool) :
    ∀ j, j ≤ k →
      NonmonotoneSubmod.Shared.Submodular (fun S => ((hardAux π b j S : ℤ) : ℝ)) ∧
      (∀ S, -1 ≤ ((hardAux π b j S : ℤ) : ℝ) ∧
        ((hardAux π b j S : ℤ) : ℝ) ≤ (layerWeight π j : ℝ) - 1) ∧
      1 ≤ layerWeight π j := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun S T => ?_, fun S => ?_, by simp [layerWeight]⟩
    · simp [hardAux]
    · cases b <;> simp [hardAux, layerWeight]
  | succ j ih =>
    intro hj1
    have hj : j < k := hj1
    obtain ⟨hs, hr, hw⟩ := ih (by omega)
    set V := remainingGround π (j + 1) with hV
    have hP : (goodBlock π ⟨j, hj⟩).Nonempty := π.prop.1 _ _
    have hR : (badBlock π ⟨j, hj⟩).Nonempty := π.prop.1 _ _
    have hRV : badBlock π ⟨j, hj⟩ ⊆ V := A_block_sub_rg π true (by simp)
    have hgen := A_nest_general (V := V) hP hR hRV (by omega : 0 < layerWeight π j) hs hr
    have hVc : 1 ≤ V.card := by
      obtain ⟨x, hx⟩ := hR; exact Finset.card_pos.mpr ⟨x, hRV hx⟩
    have hLW : layerWeight π (j + 1) = layerWeight π j * V.card ^ 2 := rfl
    refine ⟨fun S T => ?_, fun S => ?_, ?_⟩
    · simp only
      rw [A_hardAux_succ π b j hj, A_hardAux_succ π b j hj, A_hardAux_succ π b j hj,
        A_hardAux_succ π b j hj]
      exact hgen.1 S T
    · rw [A_hardAux_succ π b j hj]
      refine ⟨(hgen.2 S).1, (hgen.2 S).2.trans ?_⟩
      rw [hLW]
      push_cast
      have h1 : (1:ℝ) ≤ (layerWeight π j : ℝ) := by exact_mod_cast hw
      have h2 : (1:ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hVc
      nlinarith
    · rw [hLW]
      have : 1 ≤ V.card ^ 2 := Nat.one_le_pow _ _ hVc
      nlinarith

/-- partial distinguished set: good blocks with `Fin` index `< j`. -/
def A_Pstar {n k : ℕ} (π : OrderedPartition n k) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.biUnion (fun l : Fin k => if l.val < j then goodBlock π l else ∅)

lemma A_mem_Pstar {n k : ℕ} (π : OrderedPartition n k) (j : ℕ) (x : Fin n) :
    x ∈ A_Pstar π j ↔ ∃ l : Fin k, l.val < j ∧ x ∈ goodBlock π l := by
  unfold A_Pstar
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩
    split_ifs at hl with h
    · exact ⟨l, h, hl⟩
    · simp at hl
  · rintro ⟨l, h, hl⟩
    exact ⟨l, by rw [if_pos h]; exact hl⟩

theorem A_hard_aux_vals {n k : ℕ} (π : OrderedPartition n k) :
    ∀ j, j ≤ k →
      (∀ b : Bool, hardAux π b j (A_Pstar π j) = (if b then (1 : ℤ) else 0) - 1) ∧
      (∀ S, S ∩ remainingGround π j ≠ A_Pstar π j →
        hardAux π false j S = hardAux π true j S ∧ 0 ≤ hardAux π true j S) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun b => by simp [hardAux], fun S hS => ?_⟩
    exfalso; apply hS
    rw [A_rg_zero]
    ext x; simp only [Finset.inter_empty, Finset.notMem_empty, false_iff]
    rw [A_mem_Pstar]; rintro ⟨l, hl, -⟩; omega
  | succ j ih =>
    intro hj1
    have hj : j < k := hj1
    obtain ⟨ihv, iho⟩ := ih (by omega)
    set J : Fin k := ⟨j, hj⟩ with hJ
    set V := remainingGround π (j + 1) with hV
    have hPsV : A_Pstar π (j + 1) ⊆ V := by
      intro x hx
      rw [A_mem_Pstar] at hx
      obtain ⟨l, hl, hxl⟩ := hx
      exact A_block_sub_rg π false hl hxl
    have hPsR : Disjoint (A_Pstar π (j + 1)) (badBlock π J) := by
      rw [Finset.disjoint_left]
      intro x hx hxR
      rw [A_mem_Pstar] at hx
      obtain ⟨l, -, hxl⟩ := hx
      exact A_block_disj π (by simp) hxl hxR
    have hPJ : goodBlock π J ⊆ A_Pstar π (j + 1) := by
      intro x hx; rw [A_mem_Pstar]; exact ⟨J, by simp [hJ], hx⟩
    have hdiff : A_Pstar π (j + 1) \ goodBlock π J = A_Pstar π j := by
      ext x
      rw [Finset.mem_sdiff, A_mem_Pstar, A_mem_Pstar]
      constructor
      · rintro ⟨⟨l, hl, hxl⟩, hxJ⟩
        refine ⟨l, ?_, hxl⟩
        by_contra hc
        have : l = J := Fin.ext (by simp [hJ]; omega)
        subst this; exact hxJ hxl
      · rintro ⟨l, hl, hxl⟩
        refine ⟨⟨l, by omega, hxl⟩, ?_⟩
        have hne : l ≠ J := by intro h; rw [h] at hl; simp [hJ] at hl
        exact A_block_disj π (by intro h; exact hne (Prod.mk.inj h).1) hxl
    have hrgj : remainingGround π j = V \ (goodBlock π J ∪ badBlock π J) := A_rg_step π j hj
    have unfoldA : ∀ b S, hardAux π b (j + 1) S =
        (if ¬ Disjoint (S ∩ V) (badBlock π J) then
          (layerWeight π j : ℤ) * V.card * (V \ (S ∩ V)).card
        else if ¬ goodBlock π J ⊆ S ∩ V then (layerWeight π j : ℤ) * (S ∩ V).card
        else hardAux π b j ((S ∩ V) \ goodBlock π J)) := by
      intro b S; simp only [hardAux, dif_pos hj]; rfl
    refine ⟨fun b => ?_, fun S hS => ?_⟩
    · rw [unfoldA, Finset.inter_eq_left.mpr hPsV, if_neg (not_not.mpr hPsR),
        if_neg (not_not.mpr hPJ), hdiff]
      exact ihv b
    · rw [unfoldA, unfoldA]
      by_cases h1 : Disjoint (S ∩ V) (badBlock π J)
      swap
      · rw [if_pos h1, if_pos h1]; exact ⟨rfl, by positivity⟩
      rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h1)]
      by_cases h2 : goodBlock π J ⊆ S ∩ V
      swap
      · rw [if_pos h2, if_pos h2]; exact ⟨rfl, by positivity⟩
      · rw [if_neg (not_not.mpr h2), if_neg (not_not.mpr h2)]
        apply iho
        have hsub : (S ∩ V) \ goodBlock π J ⊆ remainingGround π j := by
          rw [hrgj]
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, not_or] at hx ⊢
          refine ⟨hx.1.2, hx.2, ?_⟩
          intro hxR
          exact Finset.disjoint_left.mp h1 (Finset.mem_inter.mpr hx.1) hxR
        rw [Finset.inter_eq_left.mpr hsub]
        intro heq
        apply hS
        rw [← hdiff] at heq
        rw [← Finset.sdiff_union_of_subset h2, ← Finset.sdiff_union_of_subset hPJ, heq]

lemma A_dist_eq {n k : ℕ} (π : OrderedPartition n k) : distinguishedSet π = A_Pstar π k := by
  ext x; rw [A_mem_Pstar]
  simp [distinguishedSet]

lemma A_k_pos {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) : 0 < k := by
  obtain ⟨j, -, -⟩ := π.prop.2.2 ⟨0, by omega⟩
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.2

theorem A_hard_submodular {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    NonmonotoneSubmod.Shared.Submodular (hardFunction π b) :=
  (A_hard_aux_submod π b k le_rfl).1

theorem A_hard_dist {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    hardFunction π b (distinguishedSet π) = (if b then (1 : ℝ) else 0) - 1 := by
  unfold hardFunction
  rw [A_dist_eq, (A_hard_aux_vals π k le_rfl).1 b]
  cases b <;> simp

theorem A_hard_off {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (S : Finset (Fin n))
    (hS : S ≠ distinguishedSet π) :
    hardFunction π false S = hardFunction π true S ∧ 0 ≤ hardFunction π true S := by
  have := (A_hard_aux_vals π k le_rfl).2 S (by rw [A_rg_top, Finset.inter_univ, ← A_dist_eq]; exact hS)
  unfold hardFunction
  exact ⟨by rw [this.1], by exact_mod_cast this.2⟩

theorem A_hard_eq_off {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (S : Finset (Fin n))
    (hS : S ≠ distinguishedSet π) : hardFunction π false S = hardFunction π true S :=
  (A_hard_off hn π S hS).1

theorem A_hard_empty {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    hardFunction π b ∅ = 0 := by
  have hk := A_k_pos hn π
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold hardFunction
  have hj : j < j + 1 := by omega
  rw [A_hardAux_succ π b j hj]
  unfold A_nestCore
  rw [Finset.empty_inter, if_neg (not_not.mpr (Finset.disjoint_empty_left _))]
  have hne : ¬ goodBlock π ⟨j, hj⟩ ⊆ ∅ := by
    intro h
    obtain ⟨x, hx⟩ := π.prop.1 ⟨j, hj⟩ false
    exact Finset.notMem_empty x (h hx)
  rw [if_pos hne]; simp

theorem A_hard_least {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    IsLeast (Set.range (hardFunction π b)) ((if b then (1 : ℝ) else 0) - 1) := by
  refine ⟨⟨distinguishedSet π, A_hard_dist hn π b⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  by_cases hS : S = distinguishedSet π
  · rw [hS, A_hard_dist hn π b]
  · obtain ⟨h1, h2⟩ := A_hard_off hn π S hS
    have : hardFunction π b S = hardFunction π true S := by cases b <;> simp [h1]
    rw [this]
    cases b <;> simp <;> linarith

theorem A_hard_emptymin {n k : ℕ} (hn : 2 ≤ n) (π : OrderedPartition n k) (b : Bool) :
    EmptyMinimizes (hardFunction π b) ↔ b = true := by
  constructor
  · intro h
    by_contra hb
    have h1 := h (distinguishedSet π)
    rw [A_hard_empty hn π b, A_hard_dist hn π b] at h1
    cases b <;> simp at hb h1 <;> linarith
  · rintro rfl S
    rw [A_hard_empty hn π true]
    have := (A_hard_least hn π true).2 ⟨S, rfl⟩
    simpa using this

end SQ
end SFMQueryLower.EmptyMin
namespace SFMQueryLower.EmptyMin
namespace SQ

lemma A_exec_agree {Q R O : Type} (B : OracleStrategy Q R O) (f g : Q → R) :
    ∀ t, (∀ t' < t, ∀ S, issuedQuery B f t' = some S → f S = g S) →
      execution B f t = execution B g t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := A_exec_agree B f g t (fun t' ht' => h t' (by omega))
    rw [execution, execution, ← ih]
    rcases hE : execution B f t with _ | (a | hh)
    · rfl
    · rfl
    · simp only
      rcases hB : B hh with S | a | _
      · simp only
        rw [h t (by omega) S (by simp [issuedQuery, hE, hB])]
      · rfl
      · rfl

lemma A_exec_absorb {Q R O : Type} (B : OracleStrategy Q R O) (f : Q → R) (t : ℕ) (a : O)
    (h : execution B f t = some (.inl a)) : ∀ d, execution B f (t + d) = some (.inl a)
  | 0 => h
  | d + 1 => by
    rw [← add_assoc, execution, A_exec_absorb B f t a h d]

lemma A_returns_unique {Q R O : Type} {B : OracleStrategy Q R O} {f : Q → R} {a a' : O}
    (h : Returns B f a) (h' : Returns B f a') : a = a' := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', ht'⟩ := h'
  have e1 := A_exec_absorb B f t a ht (max t t' - t)
  have e2 := A_exec_absorb B f t' a' ht' (max t t' - t')
  rw [Nat.add_sub_cancel' (le_max_left _ _)] at e1
  rw [Nat.add_sub_cancel' (le_max_right _ _)] at e2
  rw [e1] at e2
  simpa using e2

theorem cor24g {n : ℕ} (A : EmptyMinAlgorithm n) (f0 f1 : Finset (Fin n) → ℝ)
    (D : Finset (Fin n) → Prop)
    (hD : ∀ S, ¬ D S → f0 S = f1 S) (h1 : EmptyMinimizes f1) (h0 : ¬ EmptyMinimizes f0)
    (c0 : CorrectOn A (1 / 3) f0) (c1 : CorrectOn A (1 / 3) f1) :
    (1 / 3 : ℝ≥0∞) ≤ A.law {ω | ∃ t S, issuedQuery (A.choose ω) f1 t = some S ∧ D S} := by
  letI := A.seedMeasurable
  haveI := A.probability
  set E := {ω | ∃ t S, issuedQuery (A.choose ω) f1 t = some S ∧ D S} with hEdef
  have hE : MeasurableSet E := by
    have : E = ⋃ t : ℕ, ⋃ S : Finset (Fin n),
        {ω | issuedQuery (A.choose ω) f1 t = some S ∧ D S} := by
      ext ω; simp [hEdef]
    rw [this]
    refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun S => ?_
    by_cases hDS : D S
    · simpa [hDS] using A.measurable_issue f1 t S
    · simp [hDS]
  have hsub : Eᶜ ⊆
      {ω | ¬ ∃ b : Bool, Returns (A.choose ω) f0 b ∧ (b = true ↔ EmptyMinimizes f0)} ∪
      {ω | ¬ ∃ b : Bool, Returns (A.choose ω) f1 b ∧ (b = true ↔ EmptyMinimizes f1)} := by
    intro ω hω
    simp only [hEdef, Set.mem_compl_iff, Set.mem_setOf_eq, not_exists, not_and] at hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    obtain ⟨⟨b0, hr0, hb0⟩, ⟨b1, hr1, hb1⟩⟩ := hc
    have hagree : ∀ t, execution (A.choose ω) f1 t = execution (A.choose ω) f0 t := fun t =>
      A_exec_agree _ _ _ t (fun t' _ S hS => (hD S (hω t' S hS)).symm)
    have hr0' : Returns (A.choose ω) f1 b0 := by
      obtain ⟨t, ht⟩ := hr0; exact ⟨t, by rw [hagree]; exact ht⟩
    have := A_returns_unique hr0' hr1
    subst this
    exact h0 (hb0.mp (hb1.mpr h1))
  have h2 : A.law Eᶜ ≤ 1 / 3 + 1 / 3 :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add c0 c1))
  have h3 := measure_add_measure_compl (μ := A.law) hE
  rw [measure_univ] at h3
  have h4 : (1 / 3 : ℝ≥0∞) + (1 / 3 + 1 / 3) ≤ A.law E + (1 / 3 + 1 / 3) :=
    calc (1 / 3 : ℝ≥0∞) + (1 / 3 + 1 / 3) = 1 := by
          rw [← add_assoc]; exact ENNReal.add_thirds 1
      _ = A.law E + A.law Eᶜ := h3.symm
      _ ≤ A.law E + (1 / 3 + 1 / 3) := by gcongr
  exact ENNReal.le_of_add_le_add_right (by simp) h4

end SQ
end SFMQueryLower.EmptyMin

open SFMQueryLower.EmptyMin SFMQueryLower.EmptyMin.SQ in
theorem solution (n k : ℕ) (hn : 2 ≤ n) (π : OrderedPartition n k)
    (A : EmptyMinAlgorithm n)
    (h0 : CorrectOn A (1 / 3) (hardFunction π false))
    (h1 : CorrectOn A (1 / 3) (hardFunction π true)) :
    (1 / 3 : ℝ≥0∞) ≤ queryProbability A (hardFunction π true) (distinguishedSet π) := by
  have := cor24g A (hardFunction π false) (hardFunction π true) (fun S => S = distinguishedSet π)
    (fun S hS => A_hard_eq_off hn π S hS) ((A_hard_emptymin hn π true).mpr rfl)
    (by rw [A_hard_emptymin hn π false]; simp) h0 h1
  refine this.trans (le_of_eq ?_)
  unfold queryProbability Queries
  congr 1
  ext ω
  simp
