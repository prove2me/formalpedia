-- Prove2me | solution 2 for FD1D.V5.LocalBellman.Normalized.lambda_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:58:02.6533+00:00
-- url     : https://prove2.me/submissions/f94c494e-39d5-4bca-b3f0-93f993972c02

import Definitions.hex_18.hex_3f.Def_FD1D_V5_LocalInvariants
import Definitions.hex_a0.hex_65.Def_FD1D_V5_LocalBellman
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.LocalBellman
noncomputable section
open LocalPolicy
open FD1D.V5.LocalBellman.Normalized
theorem solution (ρ : ℝ) :
    0 ≤ lambda ρ := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
