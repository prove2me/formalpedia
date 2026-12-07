-- Prove2me | solution 1 for UnionClosedWojcik.popcount_add_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:08:41.837228+00:00
-- url     : https://prove2.me/submissions/b59194aa-17ba-408d-b4c6-f06f64b55a4c

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik

namespace UnionClosedWojcik

private theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount]

private theorem popcount_two_mul (k : Nat) : popcount (2 * k) = popcount k := by
  cases k with
  | zero => simp [popcount_zero]
  | succ m =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, popcount]
    have hmod : ((2 * m + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    rw [hmod, hdiv, Nat.zero_add]

private theorem popcount_one : popcount 1 = 1 := by
  rw [popcount]
  simp [popcount_zero]

private theorem popcount_two_mul_add_one (k : Nat) : popcount (2 * k + 1) = 1 + popcount k := by
  rw [popcount]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]

end UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (t j : Nat) (hj : j < 2 ^ t) :
    popcount (2 ^ t + j) = 1 + popcount j := by
  induction t generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp [popcount_zero, popcount_one]
  | succ t ih =>
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
    let k := j / 2
    have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
    have hjdiv : j = 2 * k + j % 2 := (Nat.div_add_mod j 2).symm
    rcases hmod with h0 | h1
    · have hj2 : j = 2 * k := by omega
      have hk : k < 2 ^ t := by omega
      have hsum : 2 ^ (t + 1) + 2 * k = 2 * (2 ^ t + k) := by rw [hpow]; omega
      rw [hj2, hsum, popcount_two_mul, popcount_two_mul, ih k hk]
    · have hj2 : j = 2 * k + 1 := by omega
      have hk : k < 2 ^ t := by omega
      have hsum : 2 ^ (t + 1) + (2 * k + 1) = 2 * (2 ^ t + k) + 1 := by rw [hpow]; omega
      rw [hj2, hsum, popcount_two_mul_add_one, popcount_two_mul_add_one, ih k hk]
