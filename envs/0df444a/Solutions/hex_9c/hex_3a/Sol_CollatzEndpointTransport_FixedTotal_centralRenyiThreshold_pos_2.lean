-- Prove2me | solution 2 for CollatzEndpointTransport.FixedTotal.centralRenyiThreshold_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:01:38.330973+00:00
-- url     : https://prove2.me/submissions/3348659b-59d5-48ca-a944-8759c341019e

import Definitions.hex_af.hex_50.Def_CollatzEndpointTransport_Linear_CentralRenyiShell
import Definitions.hex_cd.hex_b1.Def_CollatzEndpointTransport_Linear_FixedTotalNonlinearShell
import Definitions.hex_13.hex_89.Def_CollatzEndpointTransport_Linear_CentralRenyiPullback
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
open scoped Real Topology
noncomputable section
attribute [local instance] CollatzEndpointTransport.FixedTotal.centralPullbackSourceCodeDecidableEq
theorem solution
    (theta D : ℝ) (M : ℕ) :
    0 < centralRenyiThreshold theta D M := by 
  first | positivity | exact Real.exp_pos _ | exact Real.pi_pos
