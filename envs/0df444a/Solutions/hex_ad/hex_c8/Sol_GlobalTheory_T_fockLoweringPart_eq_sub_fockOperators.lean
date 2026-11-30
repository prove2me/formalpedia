-- Prove2me | solution 1 for GlobalTheory.T.fockLoweringPart_eq_sub_fockOperators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:57:11.40968+00:00
-- url     : https://prove2.me/submissions/dd789495-cf49-448a-bfea-82bf0d3c33f3

import Mathlib
import Definitions.hex_63.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockLoweringPartEqSubFockOperators
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_0f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockLoweringPartEqSubFockOperatorsStatement
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_FockLowDiff_lowering_eq_diff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q r s : ℕ) (Z : Mat p q), IsPC Z → ∀ P : Pol p q r s, omAct p q r s (Matrix.kroneckerMap (· * ·) Z (1 : Mat r s)) P - omAct p q r s (Matrix.kroneckerMap (· * ·) (Jm p q * Z) (Jm r s)) P = (2 : ℂ) • minusPart (fockAct1 p q r s Z) P := by
  first | exact @GlobalTheory.FockLowDiff.lowering_eq_diff | exact GlobalTheory.FockLowDiff.lowering_eq_diff | (intros; apply GlobalTheory.FockLowDiff.lowering_eq_diff <;> assumption)
end _root_.GlobalTheory.T
