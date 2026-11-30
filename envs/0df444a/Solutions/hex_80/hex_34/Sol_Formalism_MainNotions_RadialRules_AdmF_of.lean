-- Prove2me | solution 1 for Formalism.MainNotions.RadialRules.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:19:02.306061+00:00
-- url     : https://prove2.me/submissions/56bb42f8-e8bf-4bc1-9cb0-b1c1269a971a

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Theorems.hex_96.hex_3d.Thm_Formalism_MainNotions_RadialRuleConsequences_Adm_of
import Theorems.hex_a4.hex_02.Thm_Formalism_MainNotions_RadialChainStatements_Adm_of
import Theorems.hex_fd.hex_d7.Thm_Formalism_MainNotions_HereditaryPositivity_Adm_of
import Theorems.hex_89.hex_70.Thm_Formalism_MainNotions_OnePlaceEstimates_Adm_of
import Theorems.hex_1f.hex_22.Thm_Formalism_MainNotions_BlockEstimateTheorem_Adm_of
import Theorems.hex_98.hex_5a.Thm_Formalism_MainNotions_RadialRules_Adm_of
import Theorems.hex_32.hex_56.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_Adm_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {CB Co Cd Cs Cg₁ Cg₂ c C₁ : ℝ}
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
namespace RadialRules
theorem _root_.solution (Ca : ℝ) (h25 : ChoiceOfModulusAndDiscriminant.FamilyTargetsAtConstants Fm Ca) (hB : PX.lemmaB CB) (hL : PX.ClassicalAnalysisAndRepresentationTheorems) : RadialRules.AdmF Fm CB Ca :=
  ⟨fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.2.1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.2.2.1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.2.2.2.1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.2.2.2.2.1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.2.2.2.2.2.1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.2.2.2.2.2.2.1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.2.2.2.2.2.2.2.1,
    fun x i => (RadialRules.Adm_of (Fm.D x i) CB Ca (ChoiceOfModulusAndDiscriminant.Adm_of (Fm.D x i) hB hL) (h25 x i)).2.2.2.2.2.2.2.2.2⟩
end RadialRules
end Formalism.MainNotions
