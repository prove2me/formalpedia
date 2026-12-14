-- Prove2me | solution 3 for CollatzEndpointTransport.QuantitativeDensity.mem_collatzPullback
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:54.237187+00:00
-- url     : https://prove2.me/submissions/e541d653-2fb4-400e-90d0-9d00118d19c7

import Mathlib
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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold collatzPullback; try unfold Terras.T; try unfold Nat.log; first | tauto | simp_all | grind | aesop)
