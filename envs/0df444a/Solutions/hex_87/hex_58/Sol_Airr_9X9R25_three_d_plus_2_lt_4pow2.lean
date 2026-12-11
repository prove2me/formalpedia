-- Prove2me | solution 1 for Airr_9X9R25.three_d_plus_2_lt_4pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:29:38.843107+00:00
-- url     : https://prove2.me/submissions/5b41db0d-93b7-4a72-a495-ac24311f09d7

theorem solution (d : Nat) (hd : 2 ≤ d) : 3 * d + 2 < 2 ^ d * 4 := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h1 : 3 * k + 2 < 2 ^ k * 4 := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      decide
