-- Prove2me | solution 1 for UpperTheory.eisenstein_central_lie_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:28:07.124562+00:00
-- url     : https://prove2.me/submissions/66e6bb3b-64a3-48f3-bc18-abef6ce6a3f6

import Definitions.hex_b3.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_PerDeriv
import Definitions.hex_e7.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ScalarStabilizers_Trzero
import Definitions.hex_af.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinCentralLieAction
import Theorems.hex_7e.hex_2c.Thm_UpperTheory_V_Sd_Hm_trzero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Sd.Eis
namespace UpperTheory
theorem _root_.solution :
    UpperTheory.V.Sd.Eis.CentLie :=
  fun F _ _ _ _ _ ω hω φ hφ v => UpperTheory.V.Sd.Hm.trzero F ω hω φ hφ.cent v
end UpperTheory
