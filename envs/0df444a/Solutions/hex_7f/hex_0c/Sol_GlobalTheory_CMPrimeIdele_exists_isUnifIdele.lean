-- Prove2me | solution 1 for GlobalTheory.CMPrimeIdele.exists_isUnifIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:08:07.720795+00:00
-- url     : https://prove2.me/submissions/7078e8d1-effa-414d-8b69-cd9d65176594

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_87.hex_b0.Thm_GlobalTheory_CMPrimeIdele_exists_isPrimeIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.CMPrimeIdele
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
namespace GlobalTheory.CMPrimeIdele
theorem _root_.solution (hσ : IsCMExt F E σ) (P : HeightOneSpectrum (𝓞 E)) :
    ∃ x, IsUnifIdele σ P x := by
  obtain ⟨e, f, he, h⟩ := exists_isPrimeIdem hσ P
  obtain ⟨ϖ, h1, h2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P.asIdeal P.ne_bot P.isPrime.ne_top 1
  rw [pow_one] at h1
  have h0 : (ϖ : E) ≠ 0 := fun h0 => h2 (by
    have : ϖ = 0 := RingOfIntegers.ext h0
    rw [this]; exact zero_mem _)
  have hm : incA F E (ϖ : E) * incA F E (ϖ : E)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  have hu : (e * incA F E (ϖ : E) + (1 - e)) * (e * incA F E (ϖ : E)⁻¹ + (1 - e)) = 1 := by
    generalize incA F E (ϖ : E) = a at hm ⊢
    generalize incA F E (ϖ : E)⁻¹ = b at hm ⊢
    linear_combination e * e * hm + (2 - a - b) * he
  exact ⟨Units.mkOfMulEqOne _ _ hu, e, f, ϖ, h, h1, h2, rfl⟩
end GlobalTheory.CMPrimeIdele
