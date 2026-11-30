-- Prove2me | solution 1 for GlobalTheory.LieIwasawa.star_dot_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:08.590145+00:00
-- url     : https://prove2.me/submissions/c2a9cfd3-167b-4c69-abf6-7a24bb8c9307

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
theorem _root_.solution (D : Matrix (Fin n) (Fin n) ℂ) (hD : Dᴴ = D) (a b : Fin n → ℂ) :
    star a ⬝ᵥ D *ᵥ b = star (D *ᵥ a) ⬝ᵥ b := by
  rw [Matrix.star_mulVec, hD, Matrix.dotProduct_mulVec]
end GlobalTheory.LieIwasawa
