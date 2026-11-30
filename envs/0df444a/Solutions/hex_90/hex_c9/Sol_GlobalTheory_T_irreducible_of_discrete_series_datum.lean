-- Prove2me | solution 1 for GlobalTheory.T.irreducible_of_discrete_series_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:50:20.836485+00:00
-- url     : https://prove2.me/submissions/74fd5322-348b-4c23-8a60-e8b900fc50e1

import Mathlib
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleOfDiscreteSeriesDatum
import Definitions.hex_78.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_DiscreteSeriesHilbert_StepSqInt
import Definitions.hex_2a.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleOfDiscreteSeriesDatumStatement
import Theorems.hex_ed.hex_34.Thm_GlobalTheory_CompanionTheory_RgDsHilb_stepIrred_of_stepDatum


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
theorem _root_.solution : PositivityTheory.RgDs.Hilb.StepDatum → PositivityTheory.RgDs.Hilb.StepIrred := by
  first | exact @GlobalTheory.CompanionTheory.RgDsHilb.stepIrred_of_stepDatum | exact GlobalTheory.CompanionTheory.RgDsHilb.stepIrred_of_stepDatum | (intros; apply GlobalTheory.CompanionTheory.RgDsHilb.stepIrred_of_stepDatum <;> assumption)
end _root_.GlobalTheory.T
