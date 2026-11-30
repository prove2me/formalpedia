-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_HookTableauCount_proof_672c6084e6ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:58:30.868948+00:00
-- url     : https://prove2.me/submissions/688427bc-1ea7-456b-a95c-2ee6eb73e19f

import Mathlib
import Definitions.hex_5b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_StatementsTop
import Definitions.hex_59.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_NumStandardTableEqCardMonotone
import Definitions.hex_7e.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PHookTableauCount
import Theorems.hex_0a.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_numStandardTable_hookShape_succ_a5c1b36142c3
import Theorems.hex_ee.hex_49.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_YoungDiagramCombinatorics_numSYT_hookShape_4cc1d79bbf5a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.RestTerms
open Finset
namespace GroundTheory.Heights₂.Heights.RestTerms
namespace HookTableauCount
theorem _root_.solution (h : FrobeniusDimensionFormula.Statement) :
    HookTableauCount.Statement := by
  intro r k l hlk hlr
  rw [← YoungDiagramCombinatorics.numSYT_hookShape r k l hlr, YoungDiagramCombinatorics.numSYT_hookShape (l + 1) k l (by omega)]
  exact numStandardTable_hookShape_succ h hlk
end HookTableauCount
end GroundTheory.Heights₂.Heights.RestTerms
