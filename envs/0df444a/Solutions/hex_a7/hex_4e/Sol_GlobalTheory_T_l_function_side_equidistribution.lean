-- Prove2me | solution 1 for GlobalTheory.T.l_function_side_equidistribution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:06:51.71882+00:00
-- url     : https://prove2.me/submissions/95a81132-760d-418f-9440-84798e2afe01

import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionSideEquidistribution
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_71.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionSideEquidistributionStatement
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_lside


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
theorem _root_.solution : PositivityTheory.Rg.Mass.Equi → LSide := by
  first | exact @GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.lside | exact GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.lside | (intros; apply GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.lside <;> assumption)
end _root_.GlobalTheory.T
