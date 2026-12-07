-- Prove2me | solution 2 for O3.lpPower_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:02:02.994201+00:00
-- url     : https://prove2.me/submissions/626580ab-a63a-412b-b723-6d06dec3e56e

import Mathlib
import Definitions.hex_56.hex_bd.Def_O3_Geometry
set_option autoImplicit true
open scoped BigOperators
open O3
theorem solution (p : ℝ) {d : ℕ} (x : Point d) : 0 ≤ lpPower p x := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
