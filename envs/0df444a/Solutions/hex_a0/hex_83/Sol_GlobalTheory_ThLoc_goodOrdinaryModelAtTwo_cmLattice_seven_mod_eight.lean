-- Prove2me | solution 1 for GlobalTheory.ThLoc.goodOrdinaryModelAtTwo_cmLattice_seven_mod_eight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:34:41.232945+00:00
-- url     : https://prove2.me/submissions/59d83ab5-1fb7-4a7a-94b7-23ccb0f78cb9

import Mathlib
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodOrdinaryModelAtTwoCmLatticeSevenModEight
import Theorems.hex_c9.hex_0e.Thm_GlobalTheory_ThLoc_GoodTwo_goodModelTwo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThLoc
namespace GlobalTheory.ThLoc
theorem _root_.solution : Formalism.L2.Th1.Top.GoodModelTwo :=
  GlobalTheory.ThLoc.GoodTwo.goodModelTwo
end GlobalTheory.ThLoc
