-- Prove2me | solution 1 for YM227.zeeman_offdiag_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:25:26.600742+00:00
-- url     : https://prove2.me/submissions/fcad42dc-d926-45d8-8400-85016ad7ef98

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_8e.hex_fe.Thm_YM227_cauchy_schwarz_list
import Theorems.hex_7c.hex_27.Thm_YM227_sq_sum_decomp_nat

open YM227

theorem solution (xs : List Nat) :
    sumSqNat xs + 2 * pairSumNat xs <= xs.length * sumSqNat xs := by
  rw [← sq_sum_decomp_nat xs]
  exact cauchy_schwarz_list xs
