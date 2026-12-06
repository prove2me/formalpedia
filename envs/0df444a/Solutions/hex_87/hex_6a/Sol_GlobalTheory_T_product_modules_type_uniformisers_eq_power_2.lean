-- Prove2me | solution 2 for GlobalTheory.T.product_modules_type_uniformisers_eq_power
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:27.855087+00:00
-- url     : https://prove2.me/submissions/f2602820-cd5e-41ce-a177-a69ec00c8880

import Mathlib
import Definitions.hex_fc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductModulesTypeUniformisersEqPower
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_de.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductModulesTypeUniformisersEqPowerStatement
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_28.hex_98.Thm_GlobalTheory_HTThetaLeaf_main
import Theorems.hex_61.hex_e4.Thm_GlobalTheory_TypeUnifProd_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main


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
theorem _root_.solution : Formalism.L2.SG.NGHTie.HTTheta := by
  first | exact @GlobalTheory.HTThetaLeaf.main | exact GlobalTheory.HTThetaLeaf.main | (intros; apply GlobalTheory.HTThetaLeaf.main <;> assumption)
end _root_.GlobalTheory.T
