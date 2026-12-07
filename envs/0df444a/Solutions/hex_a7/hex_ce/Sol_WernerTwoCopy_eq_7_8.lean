-- Prove2me | solution 1 for WernerTwoCopy.eq_7_8
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:05:01.699461+00:00
-- url     : https://prove2.me/submissions/5cfe21cf-402d-477f-9a96-27c0f9a67952

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

open Matrix
open scoped ComplexOrder

open WernerTwoCopy in
theorem solution (N : ℕ) (x y : Fin N → ℂ) :
    (outer x y).trace = star y ⬝ᵥ x ∧
    frobSq (outer x y) = vecNormSq x * vecNormSq y := by
  constructor
  · simp only [outer, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  · simp only [frobSq, vecNormSq, outer, Matrix.vecMulVec_apply, norm_mul, Pi.star_apply,
      norm_star, mul_pow, Finset.sum_mul_sum]
