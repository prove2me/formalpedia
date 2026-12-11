-- Prove2me | solution 1 for NonPerronKyFan.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:35:15.247289+00:00
-- url     : https://prove2.me/submissions/87d70101-614c-421d-ad54-c221c0e0b81d

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg hneg hneg
