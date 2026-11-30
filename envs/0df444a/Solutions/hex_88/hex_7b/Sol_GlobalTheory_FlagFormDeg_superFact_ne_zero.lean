-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.superFact_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:04:45.182288+00:00
-- url     : https://prove2.me/submissions/1259b231-df58-4889-9455-efd2f59407ce

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution (N : ℕ) : (superFact N : ℝ) ≠ 0 := by
  rw [superFact, Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.2 fun k _ => Nat.cast_ne_zero.2 k.factorial_ne_zero
end GlobalTheory.FlagFormDeg
