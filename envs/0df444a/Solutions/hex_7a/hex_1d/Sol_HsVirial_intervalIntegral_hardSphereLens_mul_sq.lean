-- Prove2me | solution 1 for HsVirial.intervalIntegral_hardSphereLens_mul_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:03.685482+00:00
-- url     : https://prove2.me/submissions/47583a71-fc7c-4d17-a1c8-8cd3be1f95ab

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Theorems.hex_c9.hex_08.Thm_HsVirial_hardSphereLens_eq_polynomial

set_option autoImplicit true
open HsVirial
open Set
open MeasureTheory
open intervalIntegral
open scoped Interval
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2) =
      5 * Real.pi / 24 := by
  calc
    (∫ s in (0 : ℝ)..1, hardSphereLens s * s ^ 2) =
        ∫ s in (0 : ℝ)..1,
          (Real.pi / 12) * (16 * s ^ 2 - 12 * s ^ 3 + s ^ 5) := by
      apply intervalIntegral.integral_congr
      intro s hs
      change hardSphereLens s * s ^ 2 =
        (Real.pi / 12) * (16 * s ^ 2 - 12 * s ^ 3 + s ^ 5)
      rw [hardSphereLens_eq_polynomial]
      ring
    _ = (Real.pi / 12) *
        (16 * (∫ s in (0 : ℝ)..1, s ^ 2) -
          12 * (∫ s in (0 : ℝ)..1, s ^ 3) +
          ∫ s in (0 : ℝ)..1, s ^ 5) := by
      rw [intervalIntegral.integral_const_mul]
      have h23 : IntervalIntegrable
          (fun s : ℝ => 16 * s ^ 2 - 12 * s ^ 3) volume 0 1 :=
        (intervalIntegrable_pow 2).const_mul 16 |>.sub
          ((intervalIntegrable_pow 3).const_mul 12)
      rw [intervalIntegral.integral_add h23 (intervalIntegrable_pow 5)]
      rw [intervalIntegral.integral_sub
        ((intervalIntegrable_pow 2).const_mul 16)
        ((intervalIntegrable_pow 3).const_mul 12)]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    _ = 5 * Real.pi / 24 := by
      rw [integral_pow, integral_pow, integral_pow]
      norm_num
      ring
end HsVirial
