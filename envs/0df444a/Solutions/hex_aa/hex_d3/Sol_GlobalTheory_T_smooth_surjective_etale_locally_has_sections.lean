-- Prove2me | solution 1 for GlobalTheory.T.smooth_surjective_etale_locally_has_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:41.747446+00:00
-- url     : https://prove2.me/submissions/b20e2090-3288-4998-b421-9f9f697800c0

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveEtaleLocallyHasSections
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothSurjectiveEtaleLocallyHasSectionsStatement
import Theorems.hex_48.hex_c5.Thm_GlobalTheory_EtC_smooth_surjective_loc_sections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [Smooth f] [Surjective f] (U : Scheme.{0}) (y : U ⟶ X), Loc U fun V g => ∃ x : V ⟶ Y, x ≫ f = g ≫ y := by
  first | exact @GlobalTheory.EtC.smooth_surjective_loc_sections | exact GlobalTheory.EtC.smooth_surjective_loc_sections | (intros; apply GlobalTheory.EtC.smooth_surjective_loc_sections <;> assumption)
end _root_.GlobalTheory.T
