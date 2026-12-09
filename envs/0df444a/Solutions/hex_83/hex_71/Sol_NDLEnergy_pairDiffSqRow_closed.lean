-- Prove2me | solution 1 for NDLEnergy.pairDiffSqRow_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:57:22.542244+00:00
-- url     : https://prove2.me/submissions/ad89132d-3157-4c34-bcee-55beeb7c89c9

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (a : Int) (ys : List Int) :
    pairDiffSqRow a ys = (ys.length : Int) * (a * a) - 2 * a * sumInt ys + sumSqInt ys := by
  induction ys with
  | nil =>
    dsimp [pairDiffSqRow, sumInt, sumSqInt, List.length]
    omega
  | cons y ys ih =>
    dsimp [pairDiffSqRow, sumInt, sumSqInt, List.length]
    rw [ih]
    have e1 : (a - y) * (a - y) = a * a - 2 * a * y + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y a, Int.mul_assoc 2 a y]
      omega
    have e2 : ((ys.length : Int) + 1) * (a * a) = (ys.length : Int) * (a * a) + a * a := by
      rw [Int.add_mul, Int.one_mul]
    have e3 : 2 * a * (y + sumInt ys) = 2 * a * y + 2 * a * sumInt ys := Int.mul_add _ _ _
    rw [e1, e2, e3]
    omega
