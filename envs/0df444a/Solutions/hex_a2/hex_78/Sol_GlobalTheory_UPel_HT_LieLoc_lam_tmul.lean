-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieLoc.lam_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:12:53.617524+00:00
-- url     : https://prove2.me/submissions/52c28ff9-35d6-4822-8a3a-93d1e8b3277b

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_66.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberMorphismEqOfLocal
import Definitions.hex_f1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionOfBasicOpenCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLoc
open scoped TensorProduct
variable {R' O M : Type} [CommRing R'] [CommRing O] [AddCommGroup M] [Module R' M]
  (μ : O →+* Module.End R' M)
namespace GlobalTheory.UPel.HT.LieLoc
theorem _root_.solution (r : R') (c : O) : lam μ (r ⊗ₜ c) = algebraMap R' _ r * μ c := by
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
end GlobalTheory.UPel.HT.LieLoc
