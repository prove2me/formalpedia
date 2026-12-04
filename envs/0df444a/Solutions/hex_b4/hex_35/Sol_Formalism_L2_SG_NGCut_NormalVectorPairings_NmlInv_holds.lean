-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.NmlInv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:43:19.63369+00:00
-- url     : https://prove2.me/submissions/a63c7605-852b-4377-ad6f-a4f738387039

import Mathlib
import Definitions.hex_c5.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlPtDCHolds
import Definitions.hex_d3.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlIntHolds
import Definitions.hex_ef.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlInvHolds
import Theorems.hex_54.hex_01.Thm_Formalism_L2_SG_NGCut_NormalIntegrality_NmlInt_holds
import Theorems.hex_eb.hex_7a.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_NmlLine_holds
import Theorems.hex_a4.hex_03.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_NmlSep_holds
import Theorems.hex_a2.hex_8a.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_nmlInv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution : Formalism.L2.SG.NGCut.NormalInvariants.NmlInv :=
  nmlInv_of NmlLine_holds Formalism.L2.SG.NGCut.NormalIntegrality.NmlInt_holds NmlSep_holds
end Formalism.L2.SG.NGCut.NormalVectorPairings
