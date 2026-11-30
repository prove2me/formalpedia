-- Prove2me | solution 1 for FoundationsML.MultiClass.impurity_strict_decrease_and_misclassification_flat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:06:38.69977+00:00
-- url     : https://prove2.me/submissions/f8d93824-68e2-480b-9443-81f1165ed7e4

import Mathlib

theorem solution {k : ℕ} (pm pp : Fin k → ℝ)
    (hm0 : ∀ l, 0 ≤ pm l) (hp0 : ∀ l, 0 ≤ pp l)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hne : pm ≠ pp) :
    η * ∑ l, pm l * (1 - pm l) + (1 - η) * ∑ l, pp l * (1 - pp l) <
      ∑ l, (η * pm l + (1 - η) * pp l) * (1 - (η * pm l + (1 - η) * pp l)) ∧
    η * (-∑ l, pm l * Real.logb 2 (pm l)) + (1 - η) * (-∑ l, pp l * Real.logb 2 (pp l)) <
      -∑ l, (η * pm l + (1 - η) * pp l) * Real.logb 2 (η * pm l + (1 - η) * pp l) ∧
    (∀ a b : ℝ, ((a ≤ 1 / 2 ∧ b ≤ 1 / 2) ∨ (1 / 2 ≤ a ∧ 1 / 2 ≤ b)) →
      (1 - max (η * a + (1 - η) * b) (1 - (η * a + (1 - η) * b))) -
        (η * (1 - max a (1 - a)) + (1 - η) * (1 - max b (1 - b))) = 0) := by
  have hmis : ∀ a b : ℝ, ((a ≤ 1 / 2 ∧ b ≤ 1 / 2) ∨ (1 / 2 ≤ a ∧ 1 / 2 ≤ b)) →
      (1 - max (η * a + (1 - η) * b) (1 - (η * a + (1 - η) * b))) -
        (η * (1 - max a (1 - a)) + (1 - η) * (1 - max b (1 - b))) = 0 := by
    intro a b hab
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hc : η * a + (1 - η) * b ≤ 1 / 2 := by nlinarith
      rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have hc : 1 / 2 ≤ η * a + (1 - η) * b := by nlinarith
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
  obtain ⟨l0, hl0⟩ : ∃ l, pm l ≠ pp l := by
    by_contra h; push_neg at h; exact hne (funext h)
  refine ⟨?_, ?_, hmis⟩
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro l _
      have : 0 ≤ η * (1 - η) * (pm l - pp l) ^ 2 :=
        mul_nonneg (mul_nonneg hη0.le (sub_nonneg.2 hη1.le)) (sq_nonneg _)
      nlinarith
    · refine ⟨l0, Finset.mem_univ _, ?_⟩
      have : 0 < η * (1 - η) * (pm l0 - pp l0) ^ 2 :=
        mul_pos (mul_pos hη0 (sub_pos.2 hη1)) (by positivity [sub_ne_zero.2 hl0])
      nlinarith
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have key : ∀ x : ℝ, -(x * Real.logb 2 x) = Real.negMulLog x / Real.log 2 := by
      intro x; rw [Real.logb, Real.negMulLog]; ring
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro l _
      simp only [key]
      have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (hm0 l)) (Set.mem_Ici.2 (hp0 l))
        hη0.le (sub_nonneg.2 hη1.le) (by ring)
      simp only [smul_eq_mul] at hc
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hl2]
      exact hc
    · refine ⟨l0, Finset.mem_univ _, ?_⟩
      simp only [key]
      have hc := Real.strictConcaveOn_negMulLog.2 (Set.mem_Ici.2 (hm0 l0))
        (Set.mem_Ici.2 (hp0 l0)) hl0 hη0 (sub_pos.2 hη1) (by ring)
      simp only [smul_eq_mul] at hc
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_lt_div_iff_of_pos_right hl2]
      exact hc
