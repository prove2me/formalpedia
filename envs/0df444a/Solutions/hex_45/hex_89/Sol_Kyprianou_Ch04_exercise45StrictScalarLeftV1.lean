-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45StrictScalarLeftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:03:40.081953+00:00
-- url     : https://prove2.me/submissions/1baf7b47-251a-4987-9a7e-2e5d2bfa05fb

import Mathlib
open Filter Set Topology
set_option autoImplicit false

/-- The strict scalar threshold tends to its closed version from below. -/
theorem solution (x y a : ℝ) :
    Tendsto (fun r : ℝ => if r < x then y else 0) (nhdsWithin a (Iio a))
      (nhds (if a ≤ x then y else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : a ≤ x
  · filter_upwards [self_mem_nhdsWithin (s := Iio a) (a := a)] with r hr
    simp [h,(mem_Iio.mp hr).trans_le h]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h))]
      with r hr
    simp [h,not_lt.mpr (mem_Ioi.mp hr).le]
