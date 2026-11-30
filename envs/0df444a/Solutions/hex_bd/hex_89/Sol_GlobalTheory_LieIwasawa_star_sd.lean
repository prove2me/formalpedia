-- Prove2me | solution 1 for GlobalTheory.LieIwasawa.star_sd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:56:11.917502+00:00
-- url     : https://prove2.me/submissions/d64e3725-f990-47c5-a66b-a6eecc65d765

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.LieIwasawa
variable {n : ℕ}
namespace GlobalTheory.LieIwasawa
theorem _root_.solution (a b : Fin n → ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  simp [dotProduct, mul_comm]
end GlobalTheory.LieIwasawa
