-- Prove2me | solution 1 for Noba2021.Bridges.characteristicSecondOrderBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:29:59.48975+00:00
-- url     : https://prove2.me/submissions/6279736f-e61d-4af2-ac4c-4235bc51e1ab

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (z : ℂ) (hz : z.re ≤ 0) : ‖Complex.exp z-1-z‖ ≤ 3*‖z‖^2 := by
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (by nlinarith [sq_nonneg ‖z‖])
  · have h' : 1 ≤ ‖z‖ := (lt_of_not_ge h).le
    have H : ‖Complex.exp z‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hz
    have K := norm_sub_le (Complex.exp z-1) z
    have G := norm_sub_le (Complex.exp z) (1:ℂ)
    rw [norm_one] at G
    have p : ‖z‖ ≤ ‖z‖^2 := by nlinarith
    linarith
