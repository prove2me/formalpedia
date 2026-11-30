-- Prove2me | solution 1 for Formalism.MainNotions.N.bloch_kato_input_of_dropping
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:36.843056+00:00
-- url     : https://prove2.me/submissions/79dc7d55-c700-4520-8dce-a01c57cabfed

import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_02.hex_95.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ArchimedeanSignatureMatchingOfLiftingTheory

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7)
    (hconds5 : Formalism.MainNotions.LocalSituation.Conclusion5 D) :
    Formalism.MainNotions.ElementDenominator.adm13 D := by
  unfold Formalism.MainNotions.ElementDenominator.adm13
  exact hconds5
end Formalism.MainNotions.N
