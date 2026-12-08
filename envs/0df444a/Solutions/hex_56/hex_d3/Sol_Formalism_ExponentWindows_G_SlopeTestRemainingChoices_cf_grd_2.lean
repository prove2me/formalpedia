-- Prove2me | solution 2 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_grd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:51:14.654382+00:00
-- url     : https://prove2.me/submissions/265398be-a578-4546-ab4e-1d6dc50a1710

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
theorem solution (τ : Ks ≃ₐ[LL] Ks) (a : LLˣ) (f : Amb LL Ks D) (i : ℤ) :
    cf (grd τ a f) i = ((a ^ i : LLˣ) : LL) • tD D τ (cf f i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
