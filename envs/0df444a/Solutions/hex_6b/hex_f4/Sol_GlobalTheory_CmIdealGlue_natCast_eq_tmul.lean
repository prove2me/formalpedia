-- Prove2me | solution 1 for GlobalTheory.CmIdealGlue.natCast_eq_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:30.16343+00:00
-- url     : https://prove2.me/submissions/c0fe4a8b-9115-46dd-ad23-60ed0a4a45af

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
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    (n : ℤ_[ℓ] ⊗[ℤ] Λ) = (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (n : Λ) := by
  rw [← Algebra.TensorProduct.includeRight_apply (R := ℤ) (A := ℤ_[ℓ]), map_natCast]
end GlobalTheory.CmIdealGlue
