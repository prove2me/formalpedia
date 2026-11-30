-- Prove2me | solution 1 for GlobalTheory.LocalApprox.isUnit_of_isUnit_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:26.89645+00:00
-- url     : https://prove2.me/submissions/4d71701a-2b88-4bd3-bef0-b4d4a2f8da0d

import Mathlib
import Definitions.hex_42.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeMulIsIntegralOfPadicIntegralStatement
import Definitions.hex_00.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvOneAddPrimeMulPadicStatement
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxUnitPadicTensorStatement
import Definitions.hex_64.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalNormApproxOfLocalPadicNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LocalApprox
namespace GlobalTheory.LocalApprox
theorem _root_.solution (E : Type) [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (ℓ : ℕ) [Fact ℓ.Prime] (b : E) (hb : IsUnit ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] b)) : IsUnit b := by
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : E →ₐ[ℚ] ℚ_[ℓ] ⊗[ℚ] E) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℚ_[ℓ]).injective
  have h1 : Function.Injective (LinearMap.mulLeft ℚ b) := by
    intro x y hxy
    apply hinj
    have h := congrArg (Algebra.TensorProduct.includeRight : E →ₐ[ℚ] ℚ_[ℓ] ⊗[ℚ] E) hxy
    simp only [LinearMap.mulLeft_apply, map_mul] at h
    exact hb.mul_left_cancel h
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 h1 1
  have hw' : b * w = 1 := hw
  exact ⟨⟨b, w, hw', by rw [mul_comm]; exact hw'⟩, rfl⟩
end GlobalTheory.LocalApprox
