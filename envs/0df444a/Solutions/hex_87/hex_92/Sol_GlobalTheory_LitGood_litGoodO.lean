-- Prove2me | solution 1 for GlobalTheory.LitGood.litGoodO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:10:47.517321+00:00
-- url     : https://prove2.me/submissions/4899d223-029b-4b61-9336-b59a193e977b

import Mathlib
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodORingOfIntegers
import Definitions.hex_9e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntegersFiniteExtGoodCoefficientRing
import Theorems.hex_c8.hex_26.Thm_GlobalTheory_Pass_goodO_ringOfIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.LitGood
namespace GlobalTheory.LitGood
theorem _root_.solution : LitGoodO :=
  fun l _ LL => GlobalTheory.Pass.goodO_ringOfIntegers l LL
end GlobalTheory.LitGood
