-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.Top.sandwichZp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:46.67822+00:00
-- url     : https://prove2.me/submissions/3439de95-b663-424b-b3be-21c9da26c432

import Definitions.hex_35.hex_56.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_GlFirstLineDividedPowers
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero
import Definitions.hex_32.hex_58.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Spread
import Definitions.hex_07.hex_6f.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Descent
import Definitions.hex_60.hex_05.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Ascent
import Definitions.hex_aa.hex_1d.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Assemble
import Definitions.hex_f1.hex_66.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_FinalW
import Theorems.hex_80.hex_3e.Thm_Formalism_InvariantFactorPaths_INST_Top_spreadTop
import Theorems.hex_7e.hex_99.Thm_Formalism_InvariantFactorPaths_INST_Top_spreadSquare
import Theorems.hex_1c.hex_82.Thm_Formalism_InvariantFactorPaths_INST_Top_coreQp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST Formalism.InvariantFactorPaths.INST.Top
namespace Formalism.InvariantFactorPaths.INST.Top
theorem _root_.solution : SandwichZp := by
  intro p hp r n hn ν hν l hL x hx
  have hS : Spread (Padic p) r n ν l := by
    rcases hL with h | ⟨rfl, h⟩
    · exact spreadTop _ r n ν l h
    · exact spreadSquare _ _ ν l h
  exact coreQp p r n hn ν hν l hS x hx
end Formalism.InvariantFactorPaths.INST.Top
