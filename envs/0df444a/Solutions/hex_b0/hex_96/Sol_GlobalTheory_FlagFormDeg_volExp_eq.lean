-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.volExp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:05:09.896366+00:00
-- url     : https://prove2.me/submissions/d2749a88-f125-4347-8114-328f179e0a10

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
theorem _root_.solution : (volExp : (ι × Fin N × Fin N) →₀ ℕ) = ∑ e ∈ pairs ι N, Finsupp.single e 1 := by
  ext p
  simp [volExp, pairs, Finsupp.finset_sum_apply, Finsupp.single_apply]
end GlobalTheory.FlagFormDeg
