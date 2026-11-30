-- Prove2me | solution 1 for GlobalTheory.StrongApproximationSL2.idem_of_isPlacesIdem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:26.340678+00:00
-- url     : https://prove2.me/submissions/65187bfe-cfff-4d93-89cb-06a4d02af038

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_b8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveStrongApproximationAvoidingFinsetStatement
import Definitions.hex_6f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalIdempotentsAdeleUnitCombinationStatement
import Definitions.hex_11.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSL2Adeles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.StrongApproximationSL2
namespace GlobalTheory.StrongApproximationSL2
theorem _root_.solution {F : Type} [Field F] [NumberField F] {S₁ : Finset (InfinitePlace F)}
    {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {ε : AF F} (h : IsPlacesIdem S₁ S₂ ε) : ε * ε = ε := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine Prod.ext (funext fun w => ?_) (RestrictedProduct.ext _ _ fun v => ?_)
  · change fstA F ε w * fstA F ε w = fstA F ε w
    by_cases hw : w ∈ S₁
    · rw [h1 w hw, one_mul]
    · rw [h2 w hw, zero_mul]
  · change evalV F v (sndA F ε) * evalV F v (sndA F ε) = evalV F v (sndA F ε)
    by_cases hv : v ∈ S₂
    · rw [h3 v hv, one_mul]
    · rw [h4 v hv, zero_mul]
end GlobalTheory.StrongApproximationSL2
