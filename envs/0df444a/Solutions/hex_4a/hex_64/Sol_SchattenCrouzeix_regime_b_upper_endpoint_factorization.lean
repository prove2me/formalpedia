-- Prove2me | solution 1 for SchattenCrouzeix.regime_b_upper_endpoint_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:46:33.512939+00:00
-- url     : https://prove2.me/submissions/e38772df-9641-4fa9-938b-2376daee6e77

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution (lam x : Int) :
    lam * lam * (lam * lam) - lam * lam * (x * x + 1) + x * x =
    (lam * lam - 1) * (lam * lam - x * x) := by
  have hr : (lam * lam - 1) * (lam * lam - x * x) =
      lam * lam * (lam * lam) - lam * lam * (x * x) - lam * lam + x * x := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
    omega
  have hl : lam * lam * (x * x + 1) = lam * lam * (x * x) + lam * lam := by
    rw [Int.mul_add, Int.mul_one]
  rw [hl, hr]
  omega
