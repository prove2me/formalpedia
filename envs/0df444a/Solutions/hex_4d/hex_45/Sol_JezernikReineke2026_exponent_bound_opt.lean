-- Prove2me | solution 1 for JezernikReineke2026.exponent_bound_opt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:12:53.361783+00:00
-- url     : https://prove2.me/submissions/25590a15-3cd3-43dd-b22f-c00f9ce24c08

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib
open JezernikReineke2026

open Module Filter Topology

theorem solution (k : ℕ) (hk : 2 ≤ k) (n d r : ℝ) (hd : 0 ≤ d) (hdn : 2 * d ≤ n)
    (_hr : 0 ≤ r) (hre : r ≤ epsOpt k * d) :
    Eform k n d (d + r) ≤ -((k : ℝ) - 1 - epsOpt k) * d * (n - 2 * d) := by
  have hS : (0:ℝ) ≤ (k:ℝ) ^ 2 - 2 * k + 5 := by nlinarith [sq_nonneg ((k:ℝ) - 1)]
  have hs2 : Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) ^ 2 = (k:ℝ) ^ 2 - 2 * k + 5 := Real.sq_sqrt hS
  have hs0 : 0 ≤ Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) := Real.sqrt_nonneg _
  have hP : epsOpt k ^ 2 - (k + 1) * epsOpt k + ((k:ℝ) - 1) = 0 := by
    unfold epsOpt; nlinarith [hs2]
  have hHat : epsHat k = (k:ℝ) + 1 - epsOpt k := rfl
  have hgap : epsHat k - epsOpt k = Real.sqrt ((k:ℝ) ^ 2 - 2 * k + 5) := by
    rw [hHat]; unfold epsOpt; ring
  have h1 : 0 ≤ epsOpt k * d - r := by linarith
  have h2 : 0 ≤ epsHat k * d - r := by nlinarith [mul_nonneg hs0 hd]
  have h3 : 0 ≤ n - 2 * d := by linarith
  have key : -((k : ℝ) - 1 - epsOpt k) * d * (n - 2 * d) - Eform k n d (d + r) =
      (epsOpt k * d - r) * (epsHat k * d - r) + (n - 2 * d) * (epsOpt k * d - r)
        + d ^ 2 * (epsOpt k ^ 2 - (k + 1) * epsOpt k + ((k:ℝ) - 1)) := by
    rw [hHat]; unfold Eform; ring
  rw [hP, mul_zero, add_zero] at key
  nlinarith [mul_nonneg h1 h2, mul_nonneg h3 h1]


