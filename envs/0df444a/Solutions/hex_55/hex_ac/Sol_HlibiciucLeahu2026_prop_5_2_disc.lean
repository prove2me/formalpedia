-- Prove2me | solution 1 for HlibiciucLeahu2026.prop_5_2_disc
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:11:36.719448+00:00
-- url     : https://prove2.me/submissions/22069f39-3b1b-4667-9094-aa782ed10fb9

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open HlibiciucLeahu2026

theorem solution (u v u' v' ε : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hu' : u' ∈ Set.Icc (0 : ℝ) 1)
    (hv' : v' ∈ Set.Icc (0 : ℝ) 1)
    (h1 : |u - u'| ≤ ε) (h2 : |v - v'| ≤ ε) :
    |disc u v - disc u' v'| ≤ 4 * ε := by
  let s := u + v + u' + v'
  have hS : 0 ≤ s := by dsimp [s]; linarith [hu.1,hv.1,hu'.1,hv'.1]
  have hS4 : s ≤ 4 := by dsimp [s]; linarith [hu.2,hv.2,hu'.2,hv'.2]
  have he : disc u v - disc u' v' = s*(u-u')+(s-4)*(v-v') := by
    unfold disc s
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hS, abs_of_nonpos (sub_nonpos.mpr hS4)]
  nlinarith only [mul_le_mul_of_nonneg_left h1 hS,
    mul_le_mul_of_nonneg_left h2 (neg_nonneg.mpr (sub_nonpos.mpr hS4))]
