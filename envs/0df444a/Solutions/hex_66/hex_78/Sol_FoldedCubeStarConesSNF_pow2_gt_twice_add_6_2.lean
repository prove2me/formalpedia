-- Prove2me | solution 2 for FoldedCubeStarConesSNF.pow2_gt_twice_add_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:16:33.097229+00:00
-- url     : https://prove2.me/submissions/9d457309-736e-4c14-80f2-4e5a42b05cc5

import Mathlib.Tactic

theorem solution (d : Nat) (hd : 4 ≤ d) : 2 * d + 6 < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega
