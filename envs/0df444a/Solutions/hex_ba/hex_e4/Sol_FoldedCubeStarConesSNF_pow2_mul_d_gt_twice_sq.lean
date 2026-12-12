-- Prove2me | solution 1 for FoldedCubeStarConesSNF.pow2_mul_d_gt_twice_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:15:47.585768+00:00
-- url     : https://prove2.me/submissions/5718a0c4-ca47-43ec-9934-593d662176fb

import Mathlib.Tactic

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 1) * (d + 1)) < 2 ^ (d + 1) * d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
    rw [h]
    generalize 2 ^ (n + 1) = Q at ih ⊢
    nlinarith
