-- Prove2me | solution 1 for FiniteFreeOttoVillani.laguerre_bd_hessian_lower_bound_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:59:58.200281+00:00
-- url     : https://prove2.me/submissions/e31c60e4-e37d-4dfa-bd95-341f638359fd

import Theorems.hex_50.hex_2d.Thm_FiniteFreeOttoVillani_sq_nonneg

open FiniteFreeOttoVillani

theorem solution (v1 v2 a1 a2 wm wp : Int)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hwm : 0 ≤ wm) (hwp : 0 ≤ wp) :
    v1 * v1 + v2 * v2
      ≤ v1 * v1 + v2 * v2 + a1 * (v1 * v1) + a2 * (v2 * v2)
        + wm * ((v1 - v2) * (v1 - v2)) + wp * ((v1 + v2) * (v1 + v2)) := by
  have t1 : 0 ≤ a1 * (v1 * v1) := Int.mul_nonneg ha1 (sq_nonneg _)
  have t2 : 0 ≤ a2 * (v2 * v2) := Int.mul_nonneg ha2 (sq_nonneg _)
  have t3 : 0 ≤ wm * ((v1 - v2) * (v1 - v2)) := Int.mul_nonneg hwm (sq_nonneg _)
  have t4 : 0 ≤ wp * ((v1 + v2) * (v1 + v2)) := Int.mul_nonneg hwp (sq_nonneg _)
  omega
