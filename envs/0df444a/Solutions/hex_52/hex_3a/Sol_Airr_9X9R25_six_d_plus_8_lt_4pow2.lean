-- Prove2me | solution 1 for Airr_9X9R25.six_d_plus_8_lt_4pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:29:50.197829+00:00
-- url     : https://prove2.me/submissions/ec6dba4d-c151-4c9e-b1a6-1b4e2c8ff767

theorem solution (d : Nat) (hd : 3 ≤ d) : 6 * d + 8 < 2 ^ d * 4 := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 3 ≤ k
    · have h1 : 6 * k + 8 < 2 ^ k * 4 := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    · have hk2 : k = 2 := by omega
      subst hk2
      decide
