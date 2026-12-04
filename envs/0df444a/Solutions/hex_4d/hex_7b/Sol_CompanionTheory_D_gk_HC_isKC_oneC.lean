-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.isKC_oneC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:16:21.503757+00:00
-- url     : https://prove2.me/submissions/70c9ea6a-4863-4cb6-bea7-b45de22fff9b

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Theorems.hex_34.hex_1f.Thm_CompanionTheory_D_gk_HC_comm_iff_KC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
variable {p q : ℕ}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution : Formalism.BasicNotions.TH.IsKC (1 : Formalism.BasicNotions.TH.Mat p q) := by
  rw [← comm_iff_KC, Matrix.one_mul, Matrix.mul_one]
end CompanionTheory.D.gk.HC
