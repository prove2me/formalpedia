-- Prove2me | solution 2 for CollatzEndpointTransport.QuantitativeDensity.mem_collatzPullback
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:20.512488+00:00
-- url     : https://prove2.me/submissions/689b7bfa-d7c1-44df-90f3-6b764fc29b6c

import Definitions.hex_99.hex_51.Def_CollatzEndpointTransport_Common_AffineCorrectionDensity
import Definitions.hex_c2.hex_51.Def_CollatzEndpointTransport_Common_TerrasInitialWindow
import Definitions.hex_ce.hex_51.Def_CollatzEndpointTransport_Common_QuantitativePullbackDefs
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.QuantitativeDensity
open scoped Real
noncomputable section
theorem solution {S : Set ℕ} {n : ℕ} :
    n ∈ collatzPullback S ↔ (Terras.T^[Nat.log 2 n]) n ∈ S := by 
  exact Iff.rfl
