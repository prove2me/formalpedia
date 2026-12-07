-- Prove2me | solution 2 for CollatzEndpointTransport.QuantitativeDensity.mem_basePullback
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:36.983928+00:00
-- url     : https://prove2.me/submissions/a876b1de-c083-4806-9c60-30862cb7569f

import Definitions.hex_99.hex_51.Def_CollatzEndpointTransport_Common_AffineCorrectionDensity
import Definitions.hex_c2.hex_51.Def_CollatzEndpointTransport_Common_TerrasInitialWindow
import Definitions.hex_ce.hex_51.Def_CollatzEndpointTransport_Common_QuantitativePullbackDefs
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.QuantitativeDensity
open scoped Real
noncomputable section
theorem solution {alpha : ℝ} {S : Set ℕ} {n : ℕ} :
    n ∈ basePullback alpha S ↔ baseMap alpha n ∈ S := by 
  exact Iff.rfl
