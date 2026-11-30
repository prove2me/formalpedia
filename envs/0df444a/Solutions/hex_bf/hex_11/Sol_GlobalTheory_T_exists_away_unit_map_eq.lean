-- Prove2me | solution 1 for GlobalTheory.T.exists_away_unit_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:37.207006+00:00
-- url     : https://prove2.me/submissions/e082dac2-1412-4b5f-a78b-f2aff74ce542

import Mathlib
import Definitions.hex_11.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationDescendAway
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_e3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsLocalizationDescendAwayStatement
import Theorems.hex_13.hex_f9.Thm_GlobalTheory_units_localization_descend_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] (M : Submonoid A) (u : (Localization M)ˣ), ∃ m ∈ M, ∃ v : (Localization.Away m)ˣ, ∀ φ : Localization.Away m →+* Localization M, φ.comp (algebraMap A _) = algebraMap A _ → Units.map φ.toMonoidHom v = u := by
  first | (exact @GlobalTheory.units_localization_descend_away) | (exact GlobalTheory.units_localization_descend_away) | (intros; apply GlobalTheory.units_localization_descend_away <;> assumption)
end _root_.GlobalTheory.T
