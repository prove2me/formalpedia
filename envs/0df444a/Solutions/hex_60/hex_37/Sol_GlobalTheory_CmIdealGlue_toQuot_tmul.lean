-- Prove2me | solution 1 for GlobalTheory.CmIdealGlue.toQuot_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:55:54.119454+00:00
-- url     : https://prove2.me/submissions/8e71e167-89b8-47f1-a760-719f75ec3d3d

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
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) (a : Λ) :
    toQuot ℓ k ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] a) = Ideal.Quotient.mk _ a := by
  simp [toQuot]
end GlobalTheory.CmIdealGlue
