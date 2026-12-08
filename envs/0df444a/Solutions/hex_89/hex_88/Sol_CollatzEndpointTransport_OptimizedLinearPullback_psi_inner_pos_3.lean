-- Prove2me | solution 3 for CollatzEndpointTransport.OptimizedLinearPullback.psi_inner_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:43:01.403737+00:00
-- url     : https://prove2.me/submissions/6012ab17-1e9a-4b43-8d3a-9e26a6557e7e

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
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold Real.exp; try unfold Real.log; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
