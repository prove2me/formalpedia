-- Prove2me | solution 2 for SubtractionSolitonCore.phase1_arbitrary_slope_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:56:34.684018+00:00
-- url     : https://prove2.me/submissions/5b34535d-2f34-49e2-9c4c-f5d3e6fb2aec

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_7c.hex_eb.Thm_SubtractionSolitonCore_diff_sq_2k

open SubtractionSolitonCore

theorem solution (k q : Int) :
    let c := (q * (2 * k + 1) + k) * (2 * k - 1) - 1
    phase1PreperiodP k q k - (k - 1) * c = (k - 2) * (2 * k - 1) + 3 * k - 5 := by
  dsimp only [phase1PreperiodP]
  have h2 : (q * (2 * k + 1) + k) * (2 * k - 1) - 1 =
            q * (4 * k * k - 1) + k * (2 * k - 1) - 1 := by
    rw [Int.add_mul, Int.mul_assoc q (2 * k + 1) (2 * k - 1), diff_sq_2k k]
  rw [h2]
  have hk1 : (k - 1) * k = k * k - k := by rw [Int.sub_mul, Int.one_mul]
  have hdist : (k - 1) * (q * (4 * k * k - 1) + k * (2 * k - 1) - 1) =
               (k - 1) * q * (4 * k * k - 1) + (k * k - k) * (2 * k - 1) - (k - 1) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_one, ← Int.mul_assoc (k - 1) q (4 * k * k - 1),
        ← Int.mul_assoc (k - 1) k (2 * k - 1), hk1]
  rw [hdist]
  have h5 : (k * k - 2) * (2 * k - 1) - (k * k - k) * (2 * k - 1) = (k - 2) * (2 * k - 1) := by
    rw [← Int.sub_mul]; congr 1; omega
  omega
