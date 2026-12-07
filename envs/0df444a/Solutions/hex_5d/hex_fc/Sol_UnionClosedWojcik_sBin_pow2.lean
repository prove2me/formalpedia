-- Prove2me | solution 1 for UnionClosedWojcik.sBin_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:09:13.197266+00:00
-- url     : https://prove2.me/submissions/83f9e4a3-48c5-4219-a136-3fa89e9b34f7

import Definitions.hex_fe.hex_b6.Def_UnionClosedWojcik
import Theorems.hex_3e.hex_79.Thm_UnionClosedWojcik_sBin_add_pow2

namespace UnionClosedWojcik

private theorem popcount_zero : popcount 0 = 0 := by
  rw [popcount]

end UnionClosedWojcik

open UnionClosedWojcik in
theorem solution (t : Nat) : 2 * sBin (2 ^ t) = t * 2 ^ t := by
  induction t with
  | zero => simp [sBin, popcount_zero]
  | succ t ih =>
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
    rw [hpow, sBin_add_pow2 t (2 ^ t) (Nat.le_refl _)]
    have hmul : (t + 1) * (2 ^ t + 2 ^ t) = t * 2 ^ t + t * 2 ^ t + 2 * 2 ^ t := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    omega
