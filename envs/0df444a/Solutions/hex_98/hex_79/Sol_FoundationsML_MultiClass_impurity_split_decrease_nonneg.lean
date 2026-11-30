-- Prove2me | solution 1 for FoundationsML.MultiClass.impurity_split_decrease_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:06:33.862466+00:00
-- url     : https://prove2.me/submissions/65593cc2-d6f9-4b3e-a24a-be34deefbaa1

import Mathlib

theorem solution {k : ℕ} (hk : 0 < k) (pm pp : Fin k → ℝ)
    (hm0 : ∀ l, 0 ≤ pm l) (hm1 : ∑ l, pm l = 1) (hp0 : ∀ l, 0 ≤ pp l) (hp1 : ∑ l, pp l = 1)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    η * (1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) pm) +
        (1 - η) * (1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩) pp) ≤
      1 - Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩)
        (fun l => η * pm l + (1 - η) * pp l) ∧
    η * (-∑ l, pm l * Real.logb 2 (pm l)) + (1 - η) * (-∑ l, pp l * Real.logb 2 (pp l)) ≤
      -∑ l, (η * pm l + (1 - η) * pp l) * Real.logb 2 (η * pm l + (1 - η) * pp l) ∧
    η * ∑ l, pm l * (1 - pm l) + (1 - η) * ∑ l, pp l * (1 - pp l) ≤
      ∑ l, (η * pm l + (1 - η) * pp l) * (1 - (η * pm l + (1 - η) * pp l)) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hk⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have : Finset.univ.sup' hne (fun l => η * pm l + (1 - η) * pp l) ≤
        η * Finset.univ.sup' hne pm + (1 - η) * Finset.univ.sup' hne pp := by
      refine Finset.sup'_le _ _ fun l _ => ?_
      have h1 := Finset.le_sup' pm (Finset.mem_univ l)
      have h2 := Finset.le_sup' pp (Finset.mem_univ l)
      have := mul_le_mul_of_nonneg_left h1 hη0
      have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hη1)
      linarith
    nlinarith
  · have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have key : ∀ x : ℝ, -(x * Real.logb 2 x) = Real.negMulLog x / Real.log 2 := by
      intro x; rw [Real.logb, Real.negMulLog]; ring
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    simp only [key]
    have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (hm0 l)) (Set.mem_Ici.2 (hp0 l))
      hη0 (sub_nonneg.2 hη1) (by ring)
    simp only [smul_eq_mul] at hc
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hl2]
    exact hc
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have : 0 ≤ η * (1 - η) * (pm l - pp l) ^ 2 :=
      mul_nonneg (mul_nonneg hη0 (sub_nonneg.2 hη1)) (sq_nonneg _)
    nlinarith
