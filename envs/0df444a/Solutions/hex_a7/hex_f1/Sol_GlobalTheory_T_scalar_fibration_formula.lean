-- Prove2me | solution 1 for GlobalTheory.T.scalar_fibration_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:02:59.725314+00:00
-- url     : https://prove2.me/submissions/902580be-1346-4213-a602-1b8e5784245d

import Mathlib
import Definitions.hex_80.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarFibrationFormula
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_4a.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarFibrationFormulaStatement
import Theorems.hex_b4.hex_57.Thm_GlobalTheory_CompanionTheory_RgBase_ScalFib_scal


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
theorem _root_.solution : Scal := by
  first | exact @GlobalTheory.CompanionTheory.RgBase.ScalFib.scal | exact GlobalTheory.CompanionTheory.RgBase.ScalFib.scal | (intros; apply GlobalTheory.CompanionTheory.RgBase.ScalFib.scal <;> assumption)
end _root_.GlobalTheory.T
