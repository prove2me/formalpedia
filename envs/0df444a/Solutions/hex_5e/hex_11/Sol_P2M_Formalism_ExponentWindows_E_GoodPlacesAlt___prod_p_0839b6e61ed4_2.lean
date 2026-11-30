-- Prove2me | solution 2 for P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___prod_p_0839b6e61ed4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:53.848124+00:00
-- url     : https://prove2.me/submissions/768317e7-849f-4d7d-8d55-9dbe828a191e

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_55.hex_6f.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt___p_5a49f0c983a8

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
open Formalism.ExponentWindows.E.GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (B : Base O) (k : ℕ) (e : ℕ → ℕ) :
    B.φ (∏ s ∈ Finset.range k, B.p s ^ e s) = ∏ s ∈ Finset.range k, B.p (s + 1) ^ e s := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun s _ => by rw [map_pow, φ_p]
end Formalism.ExponentWindows.E.GoodPlacesAlt
