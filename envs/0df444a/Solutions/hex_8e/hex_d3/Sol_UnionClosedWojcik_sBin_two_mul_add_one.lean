-- Prove2me | solution 1 for UnionClosedWojcik.sBin_two_mul_add_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:09:44.348359+00:00
-- url     : https://prove2.me/submissions/ca81a21f-c0a8-4389-879c-568b82dbc4cc

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_a9.hex_30.Thm_UnionClosedWojcik_sBin_two_mul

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

end UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (m : Nat) : sBin (2 * m + 1) = sBin (m + 1) + sBin m + m := by
  rw [sBin, sBin_two_mul, popcount_two_mul, sBin]
  omega
