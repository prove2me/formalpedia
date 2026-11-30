-- Prove2me | solution 1 for GlobalTheory.QSA.Unconj.isPlacesIdem_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:38:15.337289+00:00
-- url     : https://prove2.me/submissions/5c2c4f3e-4bce-4800-8c9b-cec9d572ccb5

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_64.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupPropertiesStatement
import Definitions.hex_cd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtInvS
import Definitions.hex_9e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLocAdele
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalNormOneOfIdempotentConj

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
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.Unconj
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.QSA.Unconj
theorem _root_.solution {S₁ : Finset (InfinitePlace F)} {S₂ : Finset (HeightOneSpectrum (𝓞 F))} {η : AF F}
    (hη : IsPlacesIdem S₁ S₂ η) : η * η = η := by
  have h1 : fstA F (η * η) = fstA F η := by
    rw [map_mul]
    funext w
    change fstA F η w * fstA F η w = fstA F η w
    by_cases hw : w ∈ S₁
    · rw [hη.1 w hw, one_mul]
    · rw [hη.2.1 w hw, zero_mul]
  have h2 : sndA F (η * η) = sndA F η := by
    refine RestrictedProduct.ext _ _ fun u => ?_
    change evalV F u (sndA F (η * η)) = evalV F u (sndA F η)
    rw [map_mul, map_mul]
    by_cases hu : u ∈ S₂
    · rw [hη.2.2.1 u hu, one_mul]
    · rw [hη.2.2.2 u hu, zero_mul]
  exact Prod.ext h1 h2
end GlobalTheory.QSA.Unconj
