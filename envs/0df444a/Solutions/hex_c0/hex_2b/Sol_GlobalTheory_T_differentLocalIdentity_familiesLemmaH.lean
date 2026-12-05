-- Prove2me | solution 1 for GlobalTheory.T.differentLocalIdentity_familiesLemmaH
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:59:08.74785+00:00
-- url     : https://prove2.me/submissions/60858bf5-59fb-4454-8101-ac0ed64ae0b4

import Mathlib
import Definitions.hex_0c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentLocalIdentityFamiliesLemmaH
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_69.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentLocalIdentityFamiliesLemmaHStatement
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_HTieLeaf_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : Formalism.L2.SG.FamDefs.HTie := by
  first | exact @GlobalTheory.HTieLeaf.main | exact GlobalTheory.HTieLeaf.main | (intros; apply GlobalTheory.HTieLeaf.main <;> assumption)
