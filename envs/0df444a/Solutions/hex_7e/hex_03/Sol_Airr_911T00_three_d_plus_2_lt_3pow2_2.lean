-- Prove2me | solution 2 for Airr_911T00.three_d_plus_2_lt_3pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:45:46.068659+00:00
-- url     : https://prove2.me/submissions/6a018817-1144-4e3c-a94e-5842432def23

theorem solution (d : Nat) (hd : 2 ≤ d) : 3 * d + 2 < 2 ^ d * 3 := by
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 2 ≤ k
    · have h1 : 3 * k + 2 < 2 ^ k * 3 := ih hk
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      decide
