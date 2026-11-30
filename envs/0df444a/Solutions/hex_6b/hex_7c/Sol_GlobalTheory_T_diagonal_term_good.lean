-- Prove2me | solution 1 for GlobalTheory.T.diagonal_term_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:20:41.25395+00:00
-- url     : https://prove2.me/submissions/0915baf9-c172-4229-9b0a-f67a2e74e536

import Mathlib
import Definitions.hex_7e.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTermGood
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_9e.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTermGoodStatement
import Theorems.hex_49.hex_b8.Thm_GlobalTheory_CompanionTheory_RgEisDGood_dGood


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
theorem _root_.solution : DGood := by
  first | exact @GlobalTheory.CompanionTheory.RgEisDGood.dGood | exact GlobalTheory.CompanionTheory.RgEisDGood.dGood | (intros; apply GlobalTheory.CompanionTheory.RgEisDGood.dGood <;> assumption)
end _root_.GlobalTheory.T
