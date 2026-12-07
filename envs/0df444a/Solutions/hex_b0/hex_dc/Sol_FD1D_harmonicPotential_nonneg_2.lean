-- Prove2me | solution 2 for FD1D.harmonicPotential_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:23.905295+00:00
-- url     : https://prove2.me/submissions/a208afe4-f28b-4e4a-ae56-54c5c3990708

import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_84.hex_53.Def_FD1D_Parameters
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
set_option autoImplicit true
open FD1D
noncomputable section
open Set intervalIntegral
open scoped BigOperators
theorem solution {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 ≤ harmonicPotential a k := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
