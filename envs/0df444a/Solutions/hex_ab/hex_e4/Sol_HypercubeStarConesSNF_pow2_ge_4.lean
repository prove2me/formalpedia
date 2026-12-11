-- Prove2me | solution 1 for HypercubeStarConesSNF.pow2_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:17:51.96617+00:00
-- url     : https://prove2.me/submissions/cee339ae-3aa3-4bb8-8032-6c38fee1e31d

theorem solution (d : Nat) (hd : 2 ≤ d) : 4 ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 2 ≤ k then
      have h1 : 4 ≤ 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    else
      have hk1 : k = 1 := by omega
      subst hk1
      decide
