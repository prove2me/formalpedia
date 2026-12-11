-- Prove2me | solution 1 for YM246.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:40:36.700572+00:00
-- url     : https://prove2.me/submissions/6076bd34-665e-4940-a0b2-363477f5e316

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution (z : Int) : z * z ≥ 0 := by
  cases z with
  | ofNat n =>
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_mul_negSucc]
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))
