-- Prove2me | solution 1 for GlobalTheory.T.boundary_square_levi_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:46:16.455267+00:00
-- url     : https://prove2.me/submissions/af80dd78-84f9-4934-a068-58f0807852ad

import Mathlib
import Definitions.hex_db.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundarySquareLeviReal
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_1c.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundarySquareLeviRealStatement
import Theorems.hex_09.hex_02.Thm_GlobalTheory_CompanionTheory_KPChains_bdSqL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgBcC.RealD.BdSqL := by
  first | exact @GlobalTheory.CompanionTheory.KPChains.bdSqL | exact GlobalTheory.CompanionTheory.KPChains.bdSqL | (intros; apply GlobalTheory.CompanionTheory.KPChains.bdSqL <;> assumption)
end _root_.GlobalTheory.T
