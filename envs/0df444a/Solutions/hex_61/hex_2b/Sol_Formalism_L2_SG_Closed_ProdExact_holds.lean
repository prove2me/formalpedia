-- Prove2me | solution 1 for Formalism.L2.SG.Closed.ProdExact_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:39:59.150949+00:00
-- url     : https://prove2.me/submissions/14448bde-3a81-4551-9138-e4c34e71fd75

import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_37.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_VanishingOrbitalPoints
import Definitions.hex_87.hex_52.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdExactHolds
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UniformDenominatorExpansionLocal
import Theorems.hex_a7.hex_ed.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_ProdExact_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution : Formalism.L2.SG.Pf.NcReal.ProdExact := Formalism.L2.SG.RealObj.InfCut.ProductExactness.ProdExact_holds
end Formalism.L2.SG.Closed
