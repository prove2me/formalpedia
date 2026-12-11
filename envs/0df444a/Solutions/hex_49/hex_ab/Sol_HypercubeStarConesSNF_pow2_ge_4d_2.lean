-- Prove2me | solution 2 for HypercubeStarConesSNF.pow2_ge_4d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:23:39.355574+00:00
-- url     : https://prove2.me/submissions/c4348ad3-6ba4-47e7-97c2-7a2555eb45da

theorem solution (d : Nat) (hd : 4 ≤ d) : 4 * d ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 4 ≤ k then
      have h1 : 4 * k ≤ 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    else
      have hk3 : k = 3 := by omega
      subst hk3
      decide
