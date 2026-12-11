-- Prove2me | solution 1 for HypercubeStarConesSNF.pow2_ge_4d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:19:53.854256+00:00
-- url     : https://prove2.me/submissions/8f553801-1009-41e5-8284-00e1d162189e

import Mathlib
theorem solution (d : Nat) (hd : 4 ≤ d) : 4 * d ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega
