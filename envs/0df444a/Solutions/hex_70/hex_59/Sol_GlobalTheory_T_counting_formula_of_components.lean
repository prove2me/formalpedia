-- Prove2me | solution 1 for GlobalTheory.T.counting_formula_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:59:46.158203+00:00
-- url     : https://prove2.me/submissions/0f71b511-7c1f-4b06-b5d2-1b53d80098df

import Mathlib
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_ca.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponentsStatement
import Theorems.hex_cc.hex_7e.Thm_GlobalTheory_CompanionTheory_RgBaseCnt_cnt_of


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
theorem _root_.solution : Tate → PsiSide → Ratio → HEx → TestEx → Dens → LSide → ThetaId → Cnt := by
  first | exact @GlobalTheory.CompanionTheory.RgBaseCnt.cnt_of | exact GlobalTheory.CompanionTheory.RgBaseCnt.cnt_of | (intros; apply GlobalTheory.CompanionTheory.RgBaseCnt.cnt_of <;> assumption)
end _root_.GlobalTheory.T
