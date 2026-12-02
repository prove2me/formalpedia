-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.Top.sandwichModelLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:20.008427+00:00
-- url     : https://prove2.me/submissions/96072970-a122-4637-a6db-e6a50e75dab7

import Definitions.hex_35.hex_56.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_GlFirstLineDividedPowers
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero
import Definitions.hex_32.hex_58.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Spread
import Definitions.hex_07.hex_6f.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Descent
import Definitions.hex_60.hex_05.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Ascent
import Definitions.hex_aa.hex_1d.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_Assemble
import Definitions.hex_f1.hex_66.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_FinalW
import Theorems.hex_19.hex_f4.Thm_Formalism_InvariantFactorPaths_INST_Top_unitsOfLocal
import Theorems.hex_2a.hex_94.Thm_Formalism_InvariantFactorPaths_INST_Top_sandwichModel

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
theorem _root_.solution : SandwichModelLocal := by
  intro p hp O Kf _ _ _ _ _ hpu m lam hlam
  exact sandwichModel p O Kf (unitsOfLocal p O hpu) m lam hlam
end Formalism.InvariantFactorPaths.INST.Top
