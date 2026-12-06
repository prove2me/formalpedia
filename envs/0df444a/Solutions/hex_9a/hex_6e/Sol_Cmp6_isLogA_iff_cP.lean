-- Prove2me | solution 1 for Cmp6.isLogA_iff_cP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:43:26.306013+00:00
-- url     : https://prove2.me/submissions/8b07dccf-267e-46ab-89cd-9f9750f633e5

import Mathlib
import Definitions.hex_be.hex_a8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisPlusHomAlgebraMap
import Definitions.hex_a7.hex_7b.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcFrob
import Definitions.hex_fd.hex_b6.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfInverseMaps_AinfInvMapGOC
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
import Definitions.hex_62.hex_9a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_LogEps
import Definitions.hex_3d.hex_c9.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_BcrisLogTeichmullerEqT
import Definitions.hex_67.hex_c3.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_CAFrobAinf
import Definitions.hex_e6.hex_f4.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_Assembly
import Theorems.hex_6c.hex_3c.Thm_Cmp6_comparison_algebraMap_ainf
import Theorems.hex_75.hex_8c.Thm_Cmp6_isLogA_iff_of_compat
import Theorems.hex_b8.hex_fc.Thm_P2M_Cmp6__D_cP_3c3d8a718d23


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge Formalism.BasicNotions.Loc
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (ε : PreTilt ↥(PadicComplexInt l) l) (y : Reformulated.AutPerF.BdRPlus l (OC l)) :
    IsLogA l ε y ↔ Formalism.Per6.IsLog l ε (cP l y) :=
  isLogA_iff_of_compat l (cP l) (comparison_algebraMap_ainf l) (θD_cP l) ε y
end Cmp6
