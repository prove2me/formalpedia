-- Prove2me | solution 1 for GlobalTheory.HolDict.ShortVec.isIntegral_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:51.607496+00:00
-- url     : https://prove2.me/submissions/7c350ca2-d257-4c5b-98da-20ca57caefb2

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Theorems.hex_db.hex_98.Thm_GlobalTheory_HolDict_ShortVec_mem_intRing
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
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.HolDict.ShortVec
theorem _root_.solution {x : F} (h : algebraMap F (Af F) x ∈ intRing F) : IsIntegral ℤ x := by
  obtain ⟨r, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x fun v => by
    have h1 := mem_intRing.1 h v
    rw [AlgHom.commutes] at h1
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x]
    exact Valued.toNormedField.norm_le_one_iff.1 h1
  exact r.2
end GlobalTheory.HolDict.ShortVec
