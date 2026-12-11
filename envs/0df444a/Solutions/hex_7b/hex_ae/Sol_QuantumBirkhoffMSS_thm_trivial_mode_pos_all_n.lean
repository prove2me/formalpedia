-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_trivial_mode_pos_all_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:39:23.389899+00:00
-- url     : https://prove2.me/submissions/2ae931af-4db4-4fea-8115-9c6dfd2d1160

import Mathlib
import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
open QuantumBirkhoffMSS
theorem solution (n x : Int) (hn : 4 ≤ n) :
    0 < n * (n * (x * x) - 4 * (n - 1) * x + (n - 1) * (n - 1) + 1) := by
  have h1 : 0 < n := by omega
  apply Int.mul_pos h1
  nlinarith [sq_nonneg (n*x - 2*(n-1)), sq_nonneg (n-1), sq_nonneg x, mul_pos h1 h1]
