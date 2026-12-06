-- Prove2me | solution 1 for GlobalTheory.T.relations_of_existence_of_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:58:26.01055+00:00
-- url     : https://prove2.me/submissions/b200880f-2ae2-4e0b-833f-bf33375ab535

import Mathlib
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_de.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroupStatement
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_CompanionTheory_LocalParam_relOfMain_of_exSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LocalGlobalAboveLAlt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ExSub → RelOfMain := by
  first | exact @GlobalTheory.CompanionTheory.LocalParam.relOfMain_of_exSub | exact GlobalTheory.CompanionTheory.LocalParam.relOfMain_of_exSub | (intros; apply GlobalTheory.CompanionTheory.LocalParam.relOfMain_of_exSub <;> assumption)
end _root_.GlobalTheory.T
