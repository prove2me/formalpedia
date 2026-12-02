-- Prove2me | solution 1 for GlobalTheory.T.unfolding_of_average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:24:57.765171+00:00
-- url     : https://prove2.me/submissions/14790a23-c213-45f8-b24c-31cfbb3afbd9

import Mathlib
import Definitions.hex_75.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfAverage
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_42.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfAverageStatement
import Theorems.hex_c2.hex_d9.Thm_GlobalTheory_CompanionTheory_RgEisUnfold_unfold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SecLaw → AvgMem → Unfold := by
  first | exact @GlobalTheory.CompanionTheory.RgEisUnfold.unfold | exact GlobalTheory.CompanionTheory.RgEisUnfold.unfold | (intros; apply GlobalTheory.CompanionTheory.RgEisUnfold.unfold <;> assumption)
end _root_.GlobalTheory.T
