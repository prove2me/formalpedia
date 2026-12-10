-- Prove2me | solution 1 for ImmanantHermiteWronskian.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:34:06.625831+00:00
-- url     : https://prove2.me/submissions/4110cb96-96e5-4ab2-9514-2393b869f35a

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (x : Int) : 0 ≤ x * x := by
  cases Int.lt_trichotomy x 0 with
  | inl hneg =>
    have hpos : 0 < -x := by omega
    have hmul : 0 < (-x) * (-x) := Int.mul_pos hpos hpos
    rw [Int.neg_mul_neg] at hmul
    omega
  | inr hrest =>
    cases hrest with
    | inl hzero =>
      rw [hzero]
      omega
    | inr hpos =>
      have hmul : 0 < x * x := Int.mul_pos hpos hpos
      omega
