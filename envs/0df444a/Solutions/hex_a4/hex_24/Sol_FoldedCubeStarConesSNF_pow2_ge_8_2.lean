-- Prove2me | solution 2 for FoldedCubeStarConesSNF.pow2_ge_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:15:30.134168+00:00
-- url     : https://prove2.me/submissions/57a9e5d1-89ad-46f6-ac81-6c838ff47505

theorem solution (d : Nat) (hd : 3 ≤ d) : 8 ≤ 2 ^ d := by
  induction d with
  | zero => omega
  | succ k ih =>
    if hk : 3 ≤ k then
      have h1 : 8 ≤ 2 ^ k := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    else
      have hk2 : k = 2 := by omega
      subst hk2
      decide
