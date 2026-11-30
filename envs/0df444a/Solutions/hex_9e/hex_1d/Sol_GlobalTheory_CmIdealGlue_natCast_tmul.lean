-- Prove2me | solution 1 for GlobalTheory.CmIdealGlue.natCast_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:55:46.977643+00:00
-- url     : https://prove2.me/submissions/89b963b4-7306-46a8-a0dd-fce253160bad

import Mathlib
import Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]
namespace GlobalTheory.CmIdealGlue
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (b : Λ) :
    ((n : ℤ_[ℓ]) ⊗ₜ[ℤ] b) = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] ((n : Λ) * b) := by
  rw [← nsmul_one, TensorProduct.smul_tmul, nsmul_eq_mul]
end GlobalTheory.CmIdealGlue
