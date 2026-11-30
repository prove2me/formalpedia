-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.dualWeylImage_det_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:27:37.22016+00:00
-- url     : https://prove2.me/submissions/b523b0ed-4df0-488a-8cee-028525e86e10

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_0d.hex_70.Thm_Formalism_MainNotions_G_Joints_KP_transposeInclusion_apply
import Theorems.hex_08.hex_a0.Thm_Formalism_MainNotions_G_Joints_KP_dualWeylImage_finrank
import Theorems.hex_d6.hex_66.Thm_Formalism_MainNotions_G_Joints_KP_finrank_map_mul_unit
import Theorems.hex_69.hex_c3.Thm_Formalism_MainNotions_G_Joints_KP_det_unit_natPow_eq
import Theorems.hex_1a.hex_0f.Thm_Formalism_MainNotions_G_Joints_KP_dualWeylImage_le_highest_weight
import Theorems.hex_b4.hex_60.Thm_Formalism_MainNotions_G_Joints_KP_polynomial_mem_weight_space
import Theorems.hex_ed.hex_98.Thm_Formalism_MainNotions_G_Joints_KP_det_pow_mul_mem_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
variable (K : Type) [Field K]
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution (hA : PolyHB) (hB1 : BideterminantInHighestWeight) (hB2 : HBLin) (hB3 : HBMul) (hB4 : HBDet) (hS : Shift)
    (r : ℕ) (ν : Fin (r + 1) → ℕ) (M : ℕ) :
    (dualWeylImage K (r + 1) ν).map
        (LinearMap.mulLeft K ((detU K (r + 1) ^ (M : ℤ) : (GLCoord K (r + 1))ˣ) : GLCoord K (r + 1))) =
      dualWeylImage K (r + 1) (fun t => ν t + M) := by
  have := (dualWeylImage_finrank K (r + 1) ν).1
  have := (dualWeylImage_finrank K (r + 1) (fun t => ν t + M)).1
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := dualWeylImage_le_highest_weight K hB1 hB2 r ν x hx
    obtain ⟨Q, hQ, rfl⟩ := hx
    have hm := det_pow_mul_mem_shift K hB3 hB4 r (ν 0) ((fun t => ν t + M) 0 : ℕ) (M : ℤ) (fun i => ν i.succ)
      (fun i => ((fun t => ν t + M) i.succ : ℕ)) (by push_cast; ring) (fun i => by push_cast; ring) _ hx'
    rw [LinearMap.mulLeft_apply]
    rw [det_unit_natPow_eq, transposeInclusion_apply, ← map_mul] at hm ⊢
    exact polynomial_mem_weight_space K hA r _ _ hm
  · rw [(finrank_map_mul_unit K _ _).2, (dualWeylImage_finrank K _ ν).2, (dualWeylImage_finrank K _ _).2]
    exact (hS _ ν M).symm
end Formalism.MainNotions.G.Joints.KP
