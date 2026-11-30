-- Prove2me | solution 1 for GlobalTheory.OneFunctional.RowWeights.nR_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:11:20.759458+00:00
-- url     : https://prove2.me/submissions/51130876-a1a3-4dc5-afb5-7fd8a5fc8446

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.RowWeights
variable {S : Sizes}
namespace GlobalTheory.OneFunctional.RowWeights
theorem _root_.solution {i j : ℕ} (h : i ≤ j) : S.nR i ≤ S.nR j := by
  unfold Sizes.nR
  have := Nat.mul_le_mul_right (S.t + 1) h
  omega
end GlobalTheory.OneFunctional.RowWeights
