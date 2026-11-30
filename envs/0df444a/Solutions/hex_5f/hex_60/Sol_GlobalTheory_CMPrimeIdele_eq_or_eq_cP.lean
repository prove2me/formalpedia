-- Prove2me | solution 1 for GlobalTheory.CMPrimeIdele.eq_or_eq_cP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:45:51.829101+00:00
-- url     : https://prove2.me/submissions/2eb0a7e1-7b68-475f-a929-d76bc205b5d8

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_7a.hex_e7.Thm_GlobalTheory_CMPrimeIdele_exists_of_conj_eq
import Theorems.hex_dc.hex_1c.Thm_GlobalTheory_CMPrimeIdele_eq_of_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (hσ : IsCMExt F E σ) {P Q : HeightOneSpectrum (𝓞 E)}
    (h : Q.under (𝓞 F) = P.under (𝓞 F)) : Q = P ∨ Q = cP hσ P := by
  have hle : (Q.asIdeal : Set (𝓞 E)) ⊆ P.asIdeal ∪ (cP hσ P).asIdeal := by
    intro x hx
    obtain ⟨t, ht⟩ := exists_of_conj_eq hσ (x := (x : E) * σ (x : E))
      (by rw [map_mul, conj_conj hσ, mul_comm])
    have hint : IsIntegral ℤ t := by
      rw [← isIntegral_algHom_iff (algebraMap F E).toIntAlgHom (algebraMap F E).injective]
      change IsIntegral ℤ (algebraMap F E t)
      rw [ht]
      exact (x * cO σ x).isIntegral_coe
    have e : algebraMap (𝓞 F) (𝓞 E) ⟨t, hint⟩ = x * cO σ x := RingOfIntegers.ext ht
    have h1 : (⟨t, hint⟩ : 𝓞 F) ∈ (Q.under (𝓞 F)).asIdeal := by
      change algebraMap (𝓞 F) (𝓞 E) _ ∈ Q.asIdeal
      rw [e]
      exact Ideal.mul_mem_right _ _ hx
    rw [h] at h1
    change algebraMap (𝓞 F) (𝓞 E) _ ∈ P.asIdeal at h1
    rw [e] at h1
    exact P.isPrime.mem_or_mem h1
  exact (Ideal.subset_union.1 hle).imp eq_of_le eq_of_le
end GlobalTheory.CMPrimeIdele
