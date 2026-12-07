-- Prove2me | solution 1 for UnionClosedWojcik.sBin_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:09:30.293205+00:00
-- url     : https://prove2.me/submissions/a371cc28-7319-49d4-8037-671c292921e0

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

private theorem popcount_two_mul_add_one (k : Nat) : popcount (2 * k + 1) = 1 + popcount k := by
  rw [popcount]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]

end UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (m : Nat) : sBin (2 * m) = 2 * sBin m + m := by
  induction m with
  | zero => simp [sBin]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, sBin, sBin, ih, popcount_two_mul_add_one, popcount_two_mul, sBin]
    omega
