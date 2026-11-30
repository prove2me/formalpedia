-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.grd_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:00:19.111674+00:00
-- url     : https://prove2.me/submissions/6605ac1b-a118-46cc-bb2b-797f085789d2

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_20.hex_99.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_tmul
import Theorems.hex_aa.hex_d8.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_amb_ext
import Theorems.hex_56.hex_d3.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_grd
import Theorems.hex_21.hex_98.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst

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
theorem _root_.solution (τ : Ks ≃ₐ[LL] Ks) (a : LLˣ) (d : D) : grd τ a (cstD Ks d) = cstD Ks d := by
  apply amb_ext
  intro i
  simp only [cf_grd, cf_cst]
  split_ifs with h
  · subst h
    simp [tD_tmul]
  · simp
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
