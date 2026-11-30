-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.inv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:59:51.398803+00:00
-- url     : https://prove2.me/submissions/d193919b-d1e8-4e9b-82c4-f80125dfc4ac

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_56.hex_d3.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_grd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (f : Amb LL Ks D) (h : Lev.Inv f) (j : Δ) :
    tD D (Lev.τ j) (cf f 0) = cf f 0 := by
  have := cf_grd (Lev.τ j) (Lev.a j) f 0
  rw [show grd (Lev.τ j) (Lev.a j) f = f from h j] at this
  simpa using this.symm
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
