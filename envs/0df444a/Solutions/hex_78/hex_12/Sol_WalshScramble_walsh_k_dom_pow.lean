-- Prove2me | solution 1 for WalshScramble.walsh_k_dom_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:40:59.472027+00:00
-- url     : https://prove2.me/submissions/4a46d8a4-21ae-474e-b2ed-693e905ce3fc

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (k : Nat) (hk : 7 ≤ k) :
    40 * (k * k) < 31 * 2 ^ (k - 1) + 9 := by
  induction k with
  | zero => omega
  | succ r ih =>
    by_cases hr : r < 7
    · have : r = 6 := by omega
      subst this; decide
    · have hih := ih (by omega)
      have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
        have hre : r = (r - 1) + 1 := by omega
        calc 2 ^ r = 2 ^ ((r - 1) + 1) := by rw [← hre]
          _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
          _ = 2 * 2 ^ (r - 1) := Nat.mul_comm _ _
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub, hpow]
      have hquad : 40 * ((r + 1) * (r + 1)) + 9 ≤ 80 * (r * r) := by
        have h1 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [h1]
        have h2 : 7 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
        omega
      omega
