-- Prove2me | solution 1 for P2M_GlobalTheory_CMPrimeIdele_Comparison__conj_82669e03c325
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:46:43.419057+00:00
-- url     : https://prove2.me/submissions/c0b697bd-da6d-4ff0-bbf9-473b3da44c71

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Theorems.hex_32.hex_b8.Thm_GlobalTheory_CMPrimeIdele_mem_cP
import Theorems.hex_9a.hex_43.Thm_GlobalTheory_CMPrimeIdele_cA_incA
import Theorems.hex_34.hex_23.Thm_GlobalTheory_CMPrimeIdele_cA_cA
import Theorems.hex_1b.hex_d7.Thm_GlobalTheory_CMPrimeIdele_finPart_cA_mem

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
namespace Comparison₂
theorem _root_.solution (hσ : IsCMExt F E σ) {P : HeightOneSpectrum (𝓞 E)} {e : AE F E} (h : Comparison₂ P e) :
    Comparison₂ (cP hσ P) (cA σ e) := by
  intro x hx
  have e1 : cA σ (e * incA F E ((cO σ x : E)⁻¹)) = cA σ e * incA F E ((x : E)⁻¹) := by
    rw [map_mul, cA_incA, cO_coe, map_inv₀ σ, conj_conj hσ]
  have hx' : cO σ x ≠ 0 := fun h0 => hx (by rw [← cO_cO hσ x, h0, map_zero])
  rw [mem_cP, h _ hx', ← e1]
  refine not_congr ⟨finPart_cA_mem, fun h => ?_⟩
  have := finPart_cA_mem (σ := σ) h
  rwa [cA_cA hσ] at this
end Comparison₂
end GlobalTheory.CMPrimeIdele
