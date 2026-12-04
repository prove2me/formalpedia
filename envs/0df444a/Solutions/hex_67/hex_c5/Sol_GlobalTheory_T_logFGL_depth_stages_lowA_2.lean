-- Prove2me | solution 2 for GlobalTheory.T.logFGL_depth_stages_lowA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:29.926627+00:00
-- url     : https://prove2.me/submissions/d73d80b9-2661-4eb4-84b9-dd5275e4cc3b

import Mathlib
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_df.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAStatement
import Theorems.hex_c6.hex_df.Thm_GlobalTheory_DepthStages_lowA_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LowAStatement := by
  first | exact @GlobalTheory.DepthStages.lowA_statement | exact GlobalTheory.DepthStages.lowA_statement | (intros; apply GlobalTheory.DepthStages.lowA_statement <;> assumption)
end _root_.GlobalTheory.T
