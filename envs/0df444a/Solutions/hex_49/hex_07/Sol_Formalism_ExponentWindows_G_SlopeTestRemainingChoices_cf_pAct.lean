-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_pAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:41.312162+00:00
-- url     : https://prove2.me/submissions/35de15ec-f757-4f77-9c8d-620ee1031e8d

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_9c.hex_8a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sum
import Theorems.hex_5e.hex_21.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_smul
import Theorems.hex_52.hex_4c.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_iter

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
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (Lev : Level LL Ks Δ) (P : Polynomial LL) (f : Amb LL Ks D) (i : ℤ) :
    cf (Lev.pAct P f) i = Polynomial.aeval (Ti Lev D i) P (cf f i) := by
  unfold Level.pAct
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum]
  rw [cf_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  first
    | (rw [cf_smul, cf_iter, algebraMap_smul]
       try rfl)
    | (rw [cf_smul, cf_iter, algebraMap_smul, Module.End.mul_apply, Module.algebraMap_end_apply])
    | simp [cf_smul, cf_iter, Module.algebraMap_end_apply]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
