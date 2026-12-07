-- Prove2me | solution 2 for FixedNumerator.countAbs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:12:39.081391+00:00
-- url     : https://prove2.me/submissions/a6b0689f-1cee-4669-86a5-2cdddd2246c3

module
public import Definitions.hex_d7.hex_17.Def_FixedNumerator_Determinant
public import Definitions.hex_91.hex_1d.Def_FixedNumerator_Sharp
set_option autoImplicit true
@[expose] public section
public section
open Complex Finset Filter Asymptotics Topology
open scoped ContDiff
open FixedNumerator
theorem solution (a : ℕ → ℂ) (x : ℝ) : 0 ≤ countAbs a x := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
