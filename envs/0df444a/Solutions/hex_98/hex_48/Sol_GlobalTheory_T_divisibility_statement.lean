-- Prove2me | solution 1 for GlobalTheory.T.divisibility_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:12.938928+00:00
-- url     : https://prove2.me/submissions/a2c15650-0b01-4b04-966e-a4852c0afa8c

import Mathlib
import Definitions.hex_bc.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityStatement
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_f5.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityStatementStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3d.hex_38.Thm_GlobalTheory_CompanionTheory_DivMult_div_multiplier


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ResidueKilled.Tr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Div := by
  first | exact @GlobalTheory.CompanionTheory.DivMult.div_multiplier | exact GlobalTheory.CompanionTheory.DivMult.div_multiplier | (intros; apply GlobalTheory.CompanionTheory.DivMult.div_multiplier <;> assumption)
end _root_.GlobalTheory.T
