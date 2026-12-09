-- Prove2me | solution 1 for SignedHermitianBN.chromatic_cauchy_schwarz_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:35:58.217883+00:00
-- url     : https://prove2.me/submissions/3d09c296-d3c4-453c-8229-bf7bbf091dc8

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98
import Theorems.hex_72.hex_f0.Thm_SignedHermitianBN_chromatic_cauchy_schwarz_identity
import Theorems.hex_85.hex_4d.Thm_SignedHermitianBN_chromatic_sum_sq_dev_nonneg

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (xs : List Int) :
    (sumInt xs) * (sumInt xs) ≤ (xs.length : Int) * sumSqInt xs := by
  let r : Int := (xs.length : Int)
  let S : Int := sumInt xs
  have hid : sumSqDev r S xs = r * r * sumSqInt xs - 2 * r * S * S + r * (S * S) :=
    chromatic_cauchy_schwarz_identity r S xs
  have hnn : 0 ≤ sumSqDev r S xs := chromatic_sum_sq_dev_nonneg r S xs
  have hstep : 0 ≤ r * (r * sumSqInt xs - S * S) := by
    have hr1 : r * r * sumSqInt xs = r * (r * sumSqInt xs) := Int.mul_assoc r r (sumSqInt xs)
    have hr2 : 2 * r * S * S = r * (S * S) + r * (S * S) := by
      have d2 : (2 : Int) = 1 + 1 := rfl
      rw [d2, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_assoc r S S]
    rw [Int.mul_sub]
    omega
  by_cases hr0 : r = 0
  · cases xs with
    | nil => dsimp [sumInt, sumSqInt]; omega
    | cons _ _ =>
      have : (0 : Int) < r := by dsimp [r]; omega
      omega
  · have hrpos : 0 < r := by dsimp [r]; omega
    by_cases hok : S * S ≤ r * sumSqInt xs
    · exact hok
    · have hneg : r * (r * sumSqInt xs - S * S) < 0 := by
        have hpos : 0 < r * (S * S - r * sumSqInt xs) := Int.mul_pos hrpos (by omega)
        rw [Int.mul_sub] at hpos ⊢
        omega
      omega
