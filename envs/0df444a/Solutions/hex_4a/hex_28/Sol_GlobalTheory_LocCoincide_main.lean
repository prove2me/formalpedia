-- Prove2me | solution 1 for GlobalTheory.LocCoincide.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:07.765566+00:00
-- url     : https://prove2.me/submissions/7c9d9b5d-770f-4067-a0ae-0547056c9fe7

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentification
import Definitions.hex_d8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationEqOfHeckeAgreementTwistLawsStatement
import Definitions.hex_26.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BuiltLaws
import Theorems.hex_f2.hex_d5.Thm_GlobalTheory_LocCoincide_built_laws
import Theorems.hex_07.hex_74.Thm_GlobalTheory_T_localization_eq_of_heckeAgreement_twistLaws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
noncomputable section
open GlobalTheory GlobalTheory.LocCoincide
namespace GlobalTheory.LocCoincide
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (M : Formalism.L2.MtFam D), GlobalTheory.HeightCounting.NBuilt hL D →
    Formalism.L2.HeckeTied D M → KillingConditions.LocalisationUniqueness D := fun hL D M b hT =>
  have h := built_laws hL D b
  GlobalTheory.T.localization_eq_of_heckeAgreement_twistLaws D M hT h.1 h.2.1 h.2.2
end GlobalTheory.LocCoincide
