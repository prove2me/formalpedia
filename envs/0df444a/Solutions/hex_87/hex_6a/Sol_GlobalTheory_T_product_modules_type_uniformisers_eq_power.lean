-- Prove2me | solution 1 for GlobalTheory.T.product_modules_type_uniformisers_eq_power
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:33:54.85067+00:00
-- url     : https://prove2.me/submissions/00288fa6-127a-4230-8552-c9acb02788d1

import Mathlib
import Definitions.hex_fc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductModulesTypeUniformisersEqPower
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_de.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductModulesTypeUniformisersEqPowerStatement
import Theorems.hex_28.hex_98.Thm_GlobalTheory_HTThetaLeaf_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : Formalism.L2.SG.NGHTie.HTTheta := by
  first | exact @GlobalTheory.HTThetaLeaf.main | exact GlobalTheory.HTThetaLeaf.main | (intros; apply GlobalTheory.HTThetaLeaf.main <;> assumption)
