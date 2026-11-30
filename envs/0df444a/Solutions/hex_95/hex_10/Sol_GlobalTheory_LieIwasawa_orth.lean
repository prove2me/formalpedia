-- Prove2me | solution 1 for GlobalTheory.LieIwasawa.orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:09.824962+00:00
-- url     : https://prove2.me/submissions/1cff698b-07e3-473a-b855-7e98dd3d8a6e

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Theorems.hex_54.hex_e9.Thm_GlobalTheory_LieIwasawa_star_dot_mulVec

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
theorem _root_.solution (D : Matrix (Fin n) (Fin n) ℂ) (hD : Dᴴ = D) (a b : Fin n → ℂ)
    (ha : D *ᵥ a = a) (hb : D *ᵥ b = -b) : star a ⬝ᵥ b = 0 ∧ star b ⬝ᵥ a = 0 := by
  have h1 := star_dot_mulVec D hD a b
  have h2 := star_dot_mulVec D hD b a
  rw [ha, hb] at h1 h2
  simp only [dotProduct_neg, star_neg, neg_dotProduct] at h1 h2
  constructor
  · linear_combination (-1/2 : ℂ) * h1
  · linear_combination (1/2 : ℂ) * h2
end GlobalTheory.LieIwasawa
