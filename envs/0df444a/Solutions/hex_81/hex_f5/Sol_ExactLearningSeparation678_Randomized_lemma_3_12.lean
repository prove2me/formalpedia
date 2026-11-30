-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.lemma_3_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:02:17.589876+00:00
-- url     : https://prove2.me/submissions/0f243c18-bfd3-4b9c-8e6c-4103d18f98f2

import Definitions.hex_50.hex_ba.Def_ExactLearningSeparation678_Randomized_Experiments

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.L312

open ExactLearningSeparation678.Randomized

theorem prob_map {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (f : α → β) (E : β → Prop) :
    probability (p.map f) E = probability p (fun x => E (f x)) := by
  unfold probability
  have key : ∀ y, ((p.map f) y).toReal = ∑ x, if y = f x then (p x).toReal else 0 := by
    intro y
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    · intro x _; split_ifs
      · exact PMF.apply_ne_top p x
      · simp
  simp_rw [key]
  have : ∀ y, (if E y then ∑ x, (if y = f x then (p x).toReal else 0) else 0) =
      ∑ x, (if y = f x then (if E (f x) then (p x).toReal else 0) else 0) := by
    intro y
    by_cases hE : E y
    · simp only [hE, if_true]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hy : y = f x
      · subst hy; simp [hE]
      · simp [hy]
    · simp only [hE, if_false]
      symm; apply Finset.sum_eq_zero; intro x _
      by_cases hy : y = f x
      · subst hy; simp [hE]
      · simp [hy]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

theorem prob_uniform {α : Type} [Fintype α] [Nonempty α] (E : α → Prop) :
    probability (PMF.uniformOfFintype α) E =
      ((Finset.univ.filter E).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold probability
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

theorem card_F (m : Size) : Fintype.card (F m) = (t m) ^ 6 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (6 * m.val) (by have := m.property; omega)]
  simp only [t]; rw [← pow_mul]; ring_nf

/-- The sheet address read off an observation (junk `0` otherwise). -/
noncomputable def sheetAddr (m : Size) : Option (Domain m × Bool) → F m
  | some (Sum.inr (u, _, _), _) => u
  | _ => 0

theorem slopes_card (m : Size) (D : ℕ) (τ : LearningTranscript m D) :
    (Finset.univ.filter (fun s : F m => eventA m D (s, τ))).card ≤ D + 1 := by
  have hsub : Finset.univ.filter (fun s : F m => eventA m D (s, τ)) ⊆
      Finset.univ.image (fun i : Fin D => sheetAddr m (τ.1 i)) ∪ {(outputParameters m τ.2).2} := by
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    simp only [eventA] at hs'
    rcases hs' with ⟨i, j, b, ans, h⟩ | h
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      try simp only at h
      rw [h]; rfl
    · apply Finset.mem_union_right
      try simp only at h
      rw [Finset.mem_singleton, h]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (fun i : Fin D => sheetAddr m (τ.1 i))).card + 1 :=
        (Finset.card_union_le _ _).trans (by simp)
    _ ≤ D + 1 := by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin D)))
          (f := fun i : Fin D => sheetAddr m (τ.1 i))
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega

end ExactLearningSeparation678.Randomized.L312

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.L312

theorem solution (m : ExactLearningSeparation678.Randomized.Size) (D : ℕ)
    (A : ExactLearningSeparation678.Randomized.Learner m) (hA : A.MakesAtMost D) :
    ExactLearningSeparation678.Randomized.probability
        (ExactLearningSeparation678.Randomized.lawH3 m D A)
        (ExactLearningSeparation678.Randomized.eventA m D) ≤
      (D + 1 : ℕ) / (ExactLearningSeparation678.Randomized.t m : ℝ) ^ 6 := by
  unfold lawH3
  rw [prob_map, prob_uniform]
  set U := (F m × F m) → Label m
  have hcount : (Finset.univ.filter (fun x : F m × U =>
      eventA m D (x.1, record D A (oracleH3 m x.2)))).card ≤ Fintype.card U * (D + 1) := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    calc _ ≤ ∑ _u : U, (D + 1) := by
          apply Finset.sum_le_sum; intro u _
          rw [← Finset.card_filter]
          exact slopes_card m D (record D A (oracleH3 m u))
      _ = _ := by simp [Finset.card_univ]
  rw [Fintype.card_prod, card_F]
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have ht : (0 : ℝ) < (t m : ℝ) := by
    have : 0 < t m := by simp only [t]; positivity
    exact_mod_cast this
  rw [div_le_div_iff₀ (by push_cast; positivity) (by positivity)]
  have hc : ((Finset.univ.filter (fun x : F m × U =>
      eventA m D (x.1, record D A (oracleH3 m x.2)))).card : ℝ) ≤ Fintype.card U * (D + 1 : ℕ) := by
    exact_mod_cast hcount
  push_cast at hc ⊢
  nlinarith [pow_pos ht 6]
