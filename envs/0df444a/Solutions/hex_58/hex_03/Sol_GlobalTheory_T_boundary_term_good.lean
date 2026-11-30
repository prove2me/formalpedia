-- Prove2me | solution 1 for GlobalTheory.T.boundary_term_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:25:09.307871+00:00
-- url     : https://prove2.me/submissions/d4ec4736-2d51-4a22-a78e-f8e58d5bb7f3

import Mathlib
import Definitions.hex_8e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryTermGood
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_76.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryTermGoodStatement
import Theorems.hex_a1.hex_93.Thm_GlobalTheory_CompanionTheory_RgEisLeft_bGood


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
theorem _root_.solution : BGood := by
  first | exact @GlobalTheory.CompanionTheory.RgEisLeft.bGood | exact GlobalTheory.CompanionTheory.RgEisLeft.bGood | (intros; apply GlobalTheory.CompanionTheory.RgEisLeft.bGood <;> assumption)
end _root_.GlobalTheory.T
