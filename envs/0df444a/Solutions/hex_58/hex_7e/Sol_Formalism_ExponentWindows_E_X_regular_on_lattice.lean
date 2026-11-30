-- Prove2me | solution 1 for Formalism.ExponentWindows.E.X_regular_on_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:45:36.824053+00:00
-- url     : https://prove2.me/submissions/429bdf61-32ba-4e3e-87dd-79a115850897

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_a1.hex_41.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E
theorem _root_.solution : XRegOf := by
  intro O _ B n _ V _ _ L hF i v hv h0
  obtain ⟨r, ⟨Φ⟩⟩ := cp_coord L (hF i)
  have h1 : Φ ⟨v, hv⟩ = 0 := by
    have h2 : (X : PowerSeries O) • Φ ⟨v, hv⟩ = 0 := by
      rw [← map_smul]
      have : (X : PowerSeries O) • (⟨v, hv⟩ : L.N i) = 0 := Subtype.ext h0
      rw [this, map_zero]
    funext t
    ext k
    have h3 := congrArg (coeff (k + 1)) (congrFun h2 t)
    rwa [Pi.smul_apply, smul_eq_mul, coeff_succ_X_mul] at h3
  have h4 : (⟨v, hv⟩ : L.N i) = 0 := Φ.injective (by rw [h1, map_zero])
  exact congrArg Subtype.val h4
end Formalism.ExponentWindows.E
