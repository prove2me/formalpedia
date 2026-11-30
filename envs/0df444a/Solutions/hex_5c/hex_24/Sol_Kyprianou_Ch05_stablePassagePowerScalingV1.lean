-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassagePowerScalingV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:00:39.28284+00:00
-- url     : https://prove2.me/submissions/41a1b708-fd91-44bd-81fa-f3565b5cb8d3

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Stable passage density power scaling. -/
theorem solution (alpha x u y : Real) (hx : 0 < x) (hu : 0 < u)
    (hy : 0 < y) (hy1 : y < 1) :
    x ^ (2 : Nat) * ((x-x*y) ^ (alpha-1) * (x*y+x*u) ^ (-1-alpha)) =
      (1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha) := by
  rw [show x-x*y = x*(1-y) by ring, show x*y+x*u = x*(y+u) by ring,
    Real.mul_rpow hx.le (sub_nonneg.mpr hy1.le),
    Real.mul_rpow hx.le (add_nonneg hy.le hu.le)]
  have hp : x ^ (alpha-1) * x ^ (-1-alpha) = (x ^ (2 : Nat))⁻¹ := by
    rw [← Real.rpow_add hx]
    rw [show alpha-1+(-1-alpha) = -(2 : Real) by ring,
      Real.rpow_neg hx.le, Real.rpow_two]
  calc
    _ = (x ^ (2 : Nat) * (x ^ (alpha-1) * x ^ (-1-alpha))) *
        ((1-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) := by ring
    _ = _ := by rw [hp, mul_inv_cancel₀ (pow_ne_zero 2 hx.ne'), one_mul]
