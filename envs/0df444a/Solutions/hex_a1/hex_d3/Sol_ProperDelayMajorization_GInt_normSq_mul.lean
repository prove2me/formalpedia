-- Prove2me | solution 1 for ProperDelayMajorization.GInt.normSq_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:15:28.211737+00:00
-- url     : https://prove2.me/submissions/d91f06b3-43e8-4236-a2fe-c2c40b78c072

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (z w : GInt) : (mul z w).normSq = z.normSq * w.normSq := by
  dsimp only [mul, normSq]
  have hr : (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) =
      z.re * z.re * (w.re * w.re) - 2 * (z.re * w.re * (z.im * w.im)) +
      z.im * z.im * (w.im * w.im) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : z.re * w.re * (z.re * w.re) = z.re * z.re * (w.re * w.re) := by ac_rfl
    have e2 : z.im * w.im * (z.im * w.im) = z.im * z.im * (w.im * w.im) := by ac_rfl
    have e3 : z.im * w.im * (z.re * w.re) = z.re * w.re * (z.im * w.im) := by ac_rfl
    omega
  have hi : (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
      z.re * z.re * (w.im * w.im) + 2 * (z.re * w.re * (z.im * w.im)) +
      z.im * z.im * (w.re * w.re) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : z.re * w.im * (z.re * w.im) = z.re * z.re * (w.im * w.im) := by ac_rfl
    have e2 : z.im * w.re * (z.im * w.re) = z.im * z.im * (w.re * w.re) := by ac_rfl
    have e3 : z.re * w.im * (z.im * w.re) = z.re * w.re * (z.im * w.im) := by ac_rfl
    have e4 : z.im * w.re * (z.re * w.im) = z.re * w.re * (z.im * w.im) := by ac_rfl
    omega
  have hrhs : (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) =
      z.re * z.re * (w.re * w.re) + z.re * z.re * (w.im * w.im) +
      z.im * z.im * (w.re * w.re) + z.im * z.im * (w.im * w.im) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  omega
