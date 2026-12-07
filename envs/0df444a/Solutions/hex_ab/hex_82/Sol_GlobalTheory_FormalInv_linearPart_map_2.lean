-- Prove2me | solution 2 for GlobalTheory.FormalInv.linearPart_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:20:51.558601+00:00
-- url     : https://prove2.me/submissions/11225351-076e-4709-bebb-0a524e8ee4f1

import Mathlib
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries Finsupp
noncomputable section
open GlobalTheory GlobalTheory.FormalInv
variable {σ τ υ ι : Type*} {R : Type*} [CommRing R]
theorem solution {S : Type*} [CommRing S] (φ : R →+* S) (u : ι → MvPowerSeries σ R) :
    linearPart (fun i => MvPowerSeries.map φ (u i)) = (linearPart u).map φ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
