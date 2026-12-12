-- Prove2me | solution 1 for FoldedCubeStarConesSNF.pow2_gt_twice_add_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:15:58.387946+00:00
-- url     : https://prove2.me/submissions/a0685931-82a5-4f1a-a71c-d4eb9d0a6a2f

theorem solution (d : Nat) (hd : 4 ≤ d) : 2 * d + 6 < 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 4 ≤ k then
      have h1 : 2 * k + 6 < 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    else
      have hk3 : k = 3 := by omega
      subst hk3
      decide
