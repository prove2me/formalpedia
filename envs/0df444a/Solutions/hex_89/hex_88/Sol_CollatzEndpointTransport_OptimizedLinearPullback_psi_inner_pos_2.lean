-- Prove2me | solution 2 for CollatzEndpointTransport.OptimizedLinearPullback.psi_inner_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:59.180046+00:00
-- url     : https://prove2.me/submissions/26db869f-5c46-4244-adb4-3bcef185bb3f

import Definitions.hex_5c.hex_a5.Def_CollatzEndpointTransport_Common_QuantitativeDensityConstants
import Mathlib.Analysis.Calculus.Deriv.Slope
import Definitions.hex_57.hex_60.Def_CollatzEndpointTransport_Linear_OptimizedLinearPullbackConstants
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.OptimizedLinearPullback
open scoped Real Topology
noncomputable section
theorem solution (D : ℝ) :
    0 < (1 + Real.exp (-D * Real.log 3)) / 2 := by 
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos
