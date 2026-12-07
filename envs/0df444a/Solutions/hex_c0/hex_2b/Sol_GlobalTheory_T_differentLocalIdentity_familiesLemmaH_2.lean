-- Prove2me | solution 2 for GlobalTheory.T.differentLocalIdentity_familiesLemmaH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:24:17.202812+00:00
-- url     : https://prove2.me/submissions/9d62d0df-7f80-4727-9257-52f00b15b439

import Mathlib
import Definitions.hex_0c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentLocalIdentityFamiliesLemmaH
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_69.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentLocalIdentityFamiliesLemmaHStatement
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_28.hex_98.Thm_GlobalTheory_HTThetaLeaf_main
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_HTieLeaf_main
import Theorems.hex_61.hex_e4.Thm_GlobalTheory_TypeUnifProd_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_e7.hex_ab.Thm_PI_TrDualLocW_main
import Theorems.hex_0b.hex_16.Thm_PI_UnitaryGroupMassFormula_FlagGramNonneg_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.L2.SG.FamDefs.HTie := by
  first | exact @GlobalTheory.HTieLeaf.main | exact GlobalTheory.HTieLeaf.main | (intros; apply GlobalTheory.HTieLeaf.main <;> assumption)
end _root_.GlobalTheory.T
