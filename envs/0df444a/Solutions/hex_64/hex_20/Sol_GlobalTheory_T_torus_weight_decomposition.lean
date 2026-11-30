-- Prove2me | solution 1 for GlobalTheory.T.torus_weight_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:05:41.030252+00:00
-- url     : https://prove2.me/submissions/0bc53c53-4cdf-43fb-a63b-ba3ee69b465c

import Mathlib
import Definitions.hex_1f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusWeightDecomposition
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_51.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusWeightDecompositionStatement
import Theorems.hex_24.hex_22.Thm_GlobalTheory_CompanionTheory_RgDsTor_torW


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
theorem _root_.solution : PositivityTheory.RgDs.K.TorW := by
  first | exact @GlobalTheory.CompanionTheory.RgDsTor.torW | exact GlobalTheory.CompanionTheory.RgDsTor.torW | (intros; apply GlobalTheory.CompanionTheory.RgDsTor.torW <;> assumption)
end _root_.GlobalTheory.T
