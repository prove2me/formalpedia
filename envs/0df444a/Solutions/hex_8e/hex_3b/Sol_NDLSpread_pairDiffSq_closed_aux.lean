-- Prove2me | solution 1 for NDLSpread.pairDiffSq_closed_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:17:58.204217+00:00
-- url     : https://prove2.me/submissions/1f08ef39-8573-4aa3-af19-5a820182bb1e

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_a3.hex_ce.Thm_NDLSpread_pairDiffSqRow_closed

open NDLSpread

theorem solution (xs ys : List Int) :
    pairDiffSq xs ys =
      (ys.length : Int) * sumSqInt xs - 2 * sumInt xs * sumInt ys + (xs.length : Int) * sumSqInt ys := by
  induction xs with
  | nil =>
    dsimp [pairDiffSq, sumInt, sumSqInt, List.length]; omega
  | cons x xs ih =>
    dsimp [pairDiffSq, sumInt, sumSqInt, List.length]
    rw [pairDiffSqRow_closed, ih]
    have e1 : (ys.length : Int) * (x * x + sumSqInt xs) =
        (ys.length : Int) * (x * x) + (ys.length : Int) * sumSqInt xs := Int.mul_add _ _ _
    have e2 : 2 * (x + sumInt xs) * sumInt ys =
        2 * x * sumInt ys + 2 * sumInt xs * sumInt ys := by
      rw [Int.mul_add, Int.add_mul]
    have e3 : ((xs.length : Int) + 1) * sumSqInt ys =
        (xs.length : Int) * sumSqInt ys + sumSqInt ys := by
      rw [Int.add_mul, Int.one_mul]
    omega
