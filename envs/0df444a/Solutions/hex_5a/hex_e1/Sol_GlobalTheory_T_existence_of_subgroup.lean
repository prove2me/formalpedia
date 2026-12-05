-- Prove2me | solution 1 for GlobalTheory.T.existence_of_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:20:56.214147+00:00
-- url     : https://prove2.me/submissions/147fb9a1-1bc6-4738-a164-c01b52d76bc5

import Mathlib
import Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroup
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_13.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroupStatement
import Theorems.hex_a2.hex_7b.Thm_GlobalTheory_CompanionTheory_ExSubLeaf_exSub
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
theorem solution : ExSub := by
  first | exact @GlobalTheory.CompanionTheory.ExSubLeaf.exSub | exact GlobalTheory.CompanionTheory.ExSubLeaf.exSub | (intros; apply GlobalTheory.CompanionTheory.ExSubLeaf.exSub <;> assumption)
