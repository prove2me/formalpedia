-- Prove2me | solution 2 for DualChowExtensions.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:16:47.168216+00:00
-- url     : https://prove2.me/submissions/629fa00c-acb8-4df3-88f9-0c651f80d4d3

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -z := by omega
    have h3 : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    rw [← h3]
    exact Int.mul_nonneg h2 h2
