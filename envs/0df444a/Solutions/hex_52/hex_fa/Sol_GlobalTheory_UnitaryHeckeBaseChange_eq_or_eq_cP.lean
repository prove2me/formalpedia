-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.eq_or_eq_cP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:01:36.929066+00:00
-- url     : https://prove2.me/submissions/b27499dc-74b7-4c6e-b4cb-63a11b29a984

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Theorems.hex_6b.hex_cf.Thm_GlobalTheory_UnitaryHeckeBaseChange_exists_of_fixed
import Theorems.hex_a9.hex_b4.Thm_GlobalTheory_UnitaryHeckeBaseChange_eq_of_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_05.hex_b4.Thm_GlobalTheory_PlaceIdem_sig_sig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution (h : IsCMExt F E σ) {P Q : HeightOneSpectrum (𝓞 E)}
    (hQ : Q.under (𝓞 F) = P.under (𝓞 F)) : Q = P ∨ Q = cP h P := by
  have hle : (Q.asIdeal : Set (𝓞 E)) ⊆ P.asIdeal ∪ (cP h P).asIdeal := by
    intro x hx
    obtain ⟨t, ht⟩ := exists_of_fixed h (x := (x : E) * σ x) (by rw [map_mul, sig_sig h, mul_comm])
    have hint : IsIntegral ℤ t := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F E) (algebraMap F E).injective]
      change IsIntegral ℤ (algebraMap F E t)
      rw [ht]
      exact (x * cO σ x).isIntegral_coe
    have e : algebraMap (𝓞 F) (𝓞 E) ⟨t, hint⟩ = x * cO σ x := RingOfIntegers.ext ht
    have h1 : (⟨t, hint⟩ : 𝓞 F) ∈ (Q.under (𝓞 F)).asIdeal := by
      change algebraMap (𝓞 F) (𝓞 E) _ ∈ Q.asIdeal
      rw [e]
      exact Ideal.mul_mem_right _ _ hx
    rw [hQ] at h1
    change algebraMap (𝓞 F) (𝓞 E) _ ∈ P.asIdeal at h1
    rw [e] at h1
    exact P.isPrime.mem_or_mem h1
  exact (Ideal.subset_union.1 hle).imp eq_of_le eq_of_le
end GlobalTheory.UnitaryHeckeBaseChange
