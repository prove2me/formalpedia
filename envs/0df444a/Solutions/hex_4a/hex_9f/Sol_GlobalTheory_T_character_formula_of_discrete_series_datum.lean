-- Prove2me | solution 1 for GlobalTheory.T.character_formula_of_discrete_series_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:56:27.932157+00:00
-- url     : https://prove2.me/submissions/cec7cbc1-d04d-41a6-b45b-2a71c14cbccd

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatum
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_46.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterFormulaOfDiscreteSeriesDatumStatement
import Theorems.hex_c5.hex_9a.Thm_GlobalTheory_CompanionTheory_Hilb_stepFormulaF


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
theorem _root_.solution : PositivityTheory.RgDs.Hilb.StepDatum → PositivityTheory.RgDs.Hilb.StepFormulaF := by
  first | exact @GlobalTheory.CompanionTheory.Hilb.stepFormulaF | exact GlobalTheory.CompanionTheory.Hilb.stepFormulaF | (intros; apply GlobalTheory.CompanionTheory.Hilb.stepFormulaF <;> assumption)
end _root_.GlobalTheory.T
