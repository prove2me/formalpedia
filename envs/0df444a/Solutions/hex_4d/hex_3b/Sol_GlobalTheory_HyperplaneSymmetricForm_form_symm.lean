-- Prove2me | solution 1 for GlobalTheory.HyperplaneSymmetricForm.form_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:11:38.377746+00:00
-- url     : https://prove2.me/submissions/f684b23c-4b25-4fcb-af02-83dccdb5b461

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_5e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperplane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.HyperplaneSymmetricForm
namespace GlobalTheory.HyperplaneSymmetricForm
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (x z : Fin n → ℂ) :
    star x ⬝ᵥ A *ᵥ z = (starRingEnd ℂ) (star z ⬝ᵥ A *ᵥ x) := by
  have : star (star z ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ z := by
    rw [← star_dotProduct_star, star_star, star_mulVec, hA.eq, ← dotProduct_mulVec]
  rw [← this]; rfl
end GlobalTheory.HyperplaneSymmetricForm
