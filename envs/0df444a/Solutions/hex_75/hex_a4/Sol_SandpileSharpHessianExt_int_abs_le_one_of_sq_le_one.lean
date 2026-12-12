-- Prove2me | solution 1 for SandpileSharpHessianExt.int_abs_le_one_of_sq_le_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:15:54.117978+00:00
-- url     : https://prove2.me/submissions/22282068-66d4-4f97-8ae3-962c2a91533e

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution {a : Int} (h : a * a ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by
  constructor
  · by_cases hlt : a ≤ -2
    · have hge : 2 ≤ -a := by omega
      have hsq : 4 ≤ (-a) * (-a) := Int.mul_le_mul hge hge (by omega) (by omega)
      rw [Int.neg_mul_neg] at hsq
      omega
    · omega
  · by_cases hgt : 2 ≤ a
    · have hsq : 4 ≤ a * a := Int.mul_le_mul hgt hgt (by omega) (by omega)
      omega
    · omega
