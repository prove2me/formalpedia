-- Prove2me | solution 1 for Formalism.ExponentWindows.E.completion_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:53:14.323891+00:00
-- url     : https://prove2.me/submissions/89f1dff4-3dc2-481a-99c2-4902d88c793e

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_bb.hex_6e.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_cp_complete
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
theorem _root_.solution : CompleteOf := by
  intro O _ B n _ V _ _ L hO hF i
  obtain ⟨r, ⟨Φ⟩⟩ := cp_coord L (hF i)
  exact cp_complete (B.ℓ : O) hO Φ
end Formalism.ExponentWindows.E
