-- Prove2me | solution 1 for NDLSpread.ky_fan_cauchy_schwarz_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:18:48.918709+00:00
-- url     : https://prove2.me/submissions/3963ba41-39b3-465b-8bdb-f05d8eb26409

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP
import Theorems.hex_8e.hex_3b.Thm_NDLSpread_pairDiffSq_closed_aux
import Theorems.hex_3f.hex_e7.Thm_NDLSpread_pairDiffSq_nonneg

open NDLSpread

theorem solution (xs : List Int) :
    sumInt xs * sumInt xs ≤ (xs.length : Int) * sumSqInt xs := by
  have hclosed := pairDiffSq_closed_aux xs xs
  have hnn := pairDiffSq_nonneg xs xs
  have e2 : 2 * (sumInt xs * sumInt xs) = 2 * sumInt xs * sumInt xs := (Int.mul_assoc 2 _ _).symm
  omega
