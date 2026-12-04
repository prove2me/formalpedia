-- Prove2me | solution 1 for GlobalTheory.HTRho.CRTSplit.actC_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:45:35.960037+00:00
-- url     : https://prove2.me/submissions/b5810444-4ce0-4f23-8849-cba7d6fd4f6d

import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_10.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceQuotientActionTop
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
noncomputable section
open GlobalTheory GlobalTheory.HTRho GlobalTheory.HTRho.CRTSplit
variable {k O C V : Type*} [Field k] [Ring O] [CommRing C] [Algebra C O] [AddCommGroup V] [Module k V]
namespace GlobalTheory.HTRho.CRTSplit
theorem _root_.solution (τ : O →+* Module.End k V) (f : MonoidAlgebra k C) (v : V) :
    actC τ f v = ∑ c ∈ f.coeff.support, f.coeff c • τ (algebraMap C O c) v := by
  rw [actC, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
  rfl
end GlobalTheory.HTRho.CRTSplit
