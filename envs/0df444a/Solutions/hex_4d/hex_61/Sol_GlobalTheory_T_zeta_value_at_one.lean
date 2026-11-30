-- Prove2me | solution 1 for GlobalTheory.T.zeta_value_at_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:32:23.792157+00:00
-- url     : https://prove2.me/submissions/eeb14130-3102-4a65-874f-58ce544355eb

import Mathlib
import Definitions.hex_37.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaValueAtOne
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_b0.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaValueAtOneStatement
import Theorems.hex_c5.hex_ad.Thm_GlobalTheory_CompanionTheory_EisMG_zetaOne_of_epMain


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
theorem _root_.solution : EpMain → ZetaOne := by
  first | exact @GlobalTheory.CompanionTheory.EisMG.zetaOne_of_epMain | exact GlobalTheory.CompanionTheory.EisMG.zetaOne_of_epMain | (intros; apply GlobalTheory.CompanionTheory.EisMG.zetaOne_of_epMain <;> assumption)
end _root_.GlobalTheory.T
