-- Prove2me | solution 1 for WignerMomentMagic.doubleSumXDiffSq_expand
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:53:23.254259+00:00
-- url     : https://prove2.me/submissions/6c33ddd4-a7a3-47ff-8dca-d81980d2a246

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_cd.hex_d8.Thm_WignerMomentMagic_pairwiseXDiffSq_expand

open WignerMomentMagic

theorem solution (ys xs : List Int) :
    doubleSumXDiffSq ys xs =
      sumPow 3 ys * sumPow 1 xs - 2 * (sumPow 2 ys * sumPow 2 xs) + sumPow 1 ys * sumPow 3 xs := by
  induction ys with
  | nil => simp only [doubleSumXDiffSq, sumPow]; omega
  | cons y ys ih =>
    simp only [doubleSumXDiffSq, sumPow, ipowInt, Int.mul_one]
    rw [pairwiseXDiffSq_expand y xs, ih]
    have h1 : y * (y * y) = y * y * y := (Int.mul_assoc y y y).symm
    have h2 : 2 * (y * y) * sumPow 2 xs = 2 * (y * y * sumPow 2 xs) := Int.mul_assoc _ _ _
    rw [h1, h2, Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add]
    omega
