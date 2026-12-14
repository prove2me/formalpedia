-- Prove2me | solution 3 for CollatzEndpointTransport.QuantitativeDensity.mem_basePullback
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:01.67386+00:00
-- url     : https://prove2.me/submissions/9102d56e-2597-405f-9c81-923e446d9de2

import Mathlib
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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold basePullback; try unfold alpha; try unfold baseMap; first | tauto | simp_all | grind | aesop)
