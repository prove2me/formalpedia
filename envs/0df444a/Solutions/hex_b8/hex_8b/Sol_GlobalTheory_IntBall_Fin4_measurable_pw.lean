-- Prove2me | solution 1 for GlobalTheory.IntBall.Fin4.measurable_pw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:46:58.684207+00:00
-- url     : https://prove2.me/submissions/944a1e69-fa3f-4559-b884-c9acb877c66a

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_09.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnGramDeterminantUnitLowerThreeStatement
import Definitions.hex_7e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagGramDensityInequalityComplexStatement
import Definitions.hex_e8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUpdateSubShearStatement
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_a5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralCutoffGramBoundMixedBlockRankFourLtTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD MeasureTheory GlobalTheory.IntBall
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.IntBall GlobalTheory.IntBall.Fin4
noncomputable section
namespace GlobalTheory.IntBall.Fin4
theorem _root_.solution : Measurable fun t : ℂ => ENNReal.ofReal (pw t) := by
  unfold pw; fun_prop
end GlobalTheory.IntBall.Fin4
