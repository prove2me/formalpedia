-- Prove2me | solution 1 for GlobalTheory.T.sum_coeff_window_crossing_fiber_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:04:09.50427+00:00
-- url     : https://prove2.me/submissions/eb273e5c-29a8-4874-9fdd-4412ecc3c651

import Mathlib
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Theorems.hex_22.hex_12.Thm_GlobalTheory_FlagCurveCore_sum_coeff_fibPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ), 1 ≤ j → j < N → ∑ p ∈ winSet ι N j, ∑ q ∈ crSet ι N j, coeff (mono (insert q ((winSet ι N j).erase p))) (toForm (fibPt ι N j) : FormPol ι N) = (Fintype.card ι : ℝ) * (2 * (j : ℝ) - N) * coeff (mono (winSet ι N j)) (toForm (fibPt ι N j) : FormPol ι N) := by
  first | exact @GlobalTheory.FlagCurveCore.sum_coeff_fibPt | exact GlobalTheory.FlagCurveCore.sum_coeff_fibPt | (intros; apply GlobalTheory.FlagCurveCore.sum_coeff_fibPt <;> assumption)
end _root_.GlobalTheory.T
