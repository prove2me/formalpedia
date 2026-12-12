-- Prove2me | solution 1 for CovariantQECGeometry.cauchy_schwarz_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:53:50.74584+00:00
-- url     : https://prove2.me/submissions/9bbf453a-1208-4872-a536-86f66168d5e2

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_30.hex_de.Thm_CovariantQECGeometry_int_mul_self_nonneg
import Theorems.hex_69.hex_ad.Thm_CovariantQECGeometry_sumSqFst_nonneg
import Theorems.hex_59.hex_ac.Thm_CovariantQECGeometry_sumSqSnd_nonneg

open CovariantQECGeometry

theorem solution :
    ∀ xs : List (Int × Int), (sumProd xs) ^ 2 ≤ sumSqFst xs * sumSqSnd xs
  | [] => by simp [sumProd, sumSqFst, sumSqSnd]
  | (a, b) :: xs => by
      have ih := solution xs
      have hA : 0 ≤ sumSqFst xs := sumSqFst_nonneg xs
      have hB : 0 ≤ sumSqSnd xs := sumSqSnd_nonneg xs
      have hdiff :
          (a * a + sumSqFst xs) * (b * b + sumSqSnd xs) - (a * b + sumProd xs) ^ 2
          = (sumSqFst xs * sumSqSnd xs - (sumProd xs) ^ 2)
            + (a * a * sumSqSnd xs + b * b * sumSqFst xs - 2 * a * b * sumProd xs) := by
        grind
      have hstep1 : 0 ≤ sumSqFst xs * sumSqSnd xs - (sumProd xs) ^ 2 := by omega
      have hstep2 : 0 ≤ a * a * sumSqSnd xs + b * b * sumSqFst xs - 2 * a * b * sumProd xs := by
        by_cases hA0 : sumSqFst xs = 0
        · rw [hA0] at ih ⊢
          have hP0 : sumProd xs = 0 := by
            have hsq : (sumProd xs) * (sumProd xs) ≤ 0 := by grind
            have hnn : 0 ≤ (sumProd xs) * (sumProd xs) := int_mul_self_nonneg (sumProd xs)
            have heq : (sumProd xs) * (sumProd xs) = 0 := by omega
            exact Int.mul_eq_zero.mp heq |>.elim id id
          rw [hP0]
          have ha2 : 0 ≤ a * a := int_mul_self_nonneg a
          have : 0 ≤ (a * a) * sumSqSnd xs := Int.mul_nonneg ha2 hB
          grind
        · have hApos : 0 < sumSqFst xs := by omega
          have hid :
              sumSqFst xs * (a * a * sumSqSnd xs + b * b * sumSqFst xs - 2 * a * b * sumProd xs)
              = (b * sumSqFst xs - a * sumProd xs) ^ 2
                + a * a * (sumSqFst xs * sumSqSnd xs - (sumProd xs) ^ 2) := by
            grind
          have h1 : 0 ≤ (b * sumSqFst xs - a * sumProd xs) ^ 2 := by
            have := int_mul_self_nonneg (b * sumSqFst xs - a * sumProd xs)
            grind
          have h2 : 0 ≤ a * a * (sumSqFst xs * sumSqSnd xs - (sumProd xs) ^ 2) :=
            Int.mul_nonneg (int_mul_self_nonneg a) hstep1
          have hprod : 0 ≤ sumSqFst xs * (a * a * sumSqSnd xs + b * b * sumSqFst xs - 2 * a * b * sumProd xs) := by
            omega
          by_cases hlt : a * a * sumSqSnd xs + b * b * sumSqFst xs - 2 * a * b * sumProd xs < 0
          · have hpos2 : 0 < -(a * a * sumSqSnd xs + b * b * sumSqFst xs - 2 * a * b * sumProd xs) := by omega
            have hmul : 0 < sumSqFst xs * (-(a * a * sumSqSnd xs + b * b * sumSqFst xs - 2 * a * b * sumProd xs)) :=
              Int.mul_pos hApos hpos2
            have : sumSqFst xs * (a * a * sumSqSnd xs + b * b * sumSqFst xs - 2 * a * b * sumProd xs) < 0 := by grind
            omega
          · omega
      simp [sumProd, sumSqFst, sumSqSnd]
      omega
