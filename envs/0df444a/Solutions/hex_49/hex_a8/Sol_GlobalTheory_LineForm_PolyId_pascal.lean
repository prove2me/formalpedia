-- Prove2me | solution 1 for GlobalTheory.LineForm.PolyId.pascal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:39:50.940482+00:00
-- url     : https://prove2.me/submissions/17946ac6-4def-4dad-b287-9e8fdc7ec1b0

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolyId
namespace GlobalTheory.LineForm.PolyId
theorem _root_.solution (n j : ℕ) : (n + 2 - (j + 1)).choose (j + 1) = (n - j).choose j + (n + 1 - (j + 1)).choose (j + 1) := by
  rcases le_or_gt j n with h | h
  · rw [show n + 2 - (j + 1) = (n - j) + 1 by omega, show n + 1 - (j + 1) = n - j by omega, Nat.choose_succ_succ']
  · rw [show n + 2 - (j + 1) = 0 by omega, show n - j = 0 by omega, show n + 1 - (j + 1) = 0 by omega,
      Nat.choose_eq_zero_of_lt (by omega : 0 < j + 1), Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
end GlobalTheory.LineForm.PolyId
