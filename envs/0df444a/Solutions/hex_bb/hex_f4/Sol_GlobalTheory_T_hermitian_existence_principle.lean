-- Prove2me | solution 1 for GlobalTheory.T.hermitian_existence_principle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:58.79094+00:00
-- url     : https://prove2.me/submissions/3e5ba494-bd1a-45b1-81d7-e75c18aef5c5

import Mathlib
import Definitions.hex_e4.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianExistencePrinciple
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_36.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianExistencePrincipleStatement
import Theorems.hex_bb.hex_73.Thm_GlobalTheory_CompanionTheory_RgBase_hEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Base1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HEx := by
  first | exact @GlobalTheory.CompanionTheory.RgBase.hEx | exact GlobalTheory.CompanionTheory.RgBase.hEx | (intros; apply GlobalTheory.CompanionTheory.RgBase.hEx <;> assumption)
end _root_.GlobalTheory.T
