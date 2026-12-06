-- Prove2me | solution 1 for GlobalTheory.T.limit_trees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:31:19.196383+00:00
-- url     : https://prove2.me/submissions/836c49d6-4c85-4b50-b367-4caed21b7b72

import Mathlib
import Definitions.hex_1f.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTrees
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTreesStatement
import Theorems.hex_1a.hex_da.Thm_GlobalTheory_CompanionTheory_EGlue_LimT_limTrees
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.EGlue.ConvComp → GlobalTheory.CompanionTheory.EGlue.LimTrees := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.LimT.limTrees | exact GlobalTheory.CompanionTheory.EGlue.LimT.limTrees | (intros; apply GlobalTheory.CompanionTheory.EGlue.LimT.limTrees <;> assumption)
end _root_.GlobalTheory.T
