-- Prove2me | solution 1 for Formalism.MainNotions.RadialRuleConsequences.level_tools_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:26:31.981149+00:00
-- url     : https://prove2.me/submissions/c7090d2c-2f7d-420c-ab3e-14c88fdcf4e3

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
import Theorems.hex_17.hex_51.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_tele_of
import Theorems.hex_44.hex_a6.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_entry_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable (D : Formalism.BasicNotions.D7) (C : ℝ)
namespace Formalism.MainNotions
namespace RadialRuleConsequences
theorem _root_.solution (h : ChoiceOfModulusAndDiscriminant.aux₃ D C) : RadialRuleConsequences.adm7 D := ⟨ChoiceOfModulusAndDiscriminant.tele_of h, ChoiceOfModulusAndDiscriminant.entry_of h⟩
end RadialRuleConsequences
end Formalism.MainNotions
