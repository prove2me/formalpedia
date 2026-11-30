-- Prove2me | solution 1 for GlobalTheory.ThetaVeryAmple.mem_nonzeroLocus_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:01:59.013138+00:00
-- url     : https://prove2.me/submissions/8e72d681-b3ee-4be9-8133-56cd317076f9

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_99.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemThetaDomainIffIsSiegelAddTranspose
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMulDotProductLeOfIsCompactThetaDomain
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_DifferentiableOnThetaProdOfNormal
import Definitions.hex_89.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ClassicalThetaLevelAndLinearIndependent
import Definitions.hex_14.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannThetaLevelOneNeZero
import Definitions.hex_39.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsApplySubSmulNeZeroAndApplyAddNeZero
import Definitions.hex_b6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MulVecOfRealVecAddMemSpanPeriodLattice
import Definitions.hex_fd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfThetaTranslateEqUnitMul
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesPoints
import Definitions.hex_36.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesTangentVectors
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_c7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsTestFunctionsSubsetOfMemNhds
import Definitions.hex_ea.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEtaleCoordsVanishing
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_77.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfExpThetaLinForm
import Definitions.hex_bd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FormallyUnramifiedOfDerivations
import Theorems.hex_ff.hex_a2.Thm_GlobalTheory_ThetaVeryAmple_exists_chart_pow
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_ComplexPoints_top_le_preimage_basicOpen_iff
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_ThetaAmple_top_le_preimage_iSup
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_top_le_preimage_basicOpen_iff
import Theorems.hex_c8.hex_5f.Thm_P2M_GlobalTheory_top_le_preimage_of_valAt__ne_zero_a6acb076de42
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ThetaVeryAmple
open ProjModelDim TangentOrigin
variable {X : Over (Sp ℂ)} [GrpObj X] {L : LB X.left} {g : ℕ} (u : HolUnif X L g) (hL : L.IsLB) {M : ℕ}
include hL
namespace GlobalTheory.ThetaVeryAmple
theorem _root_.solution {s : (lbPow L M).Sec} {θ : (Fin g → ℂ) → ℂ} (h : u.IsFnPow M s θ) (z : Fin g → ℂ) :
    ⊤ ≤ (u.ex z).left ⁻¹ᵁ Out.nonzeroLocus s ↔ θ z ≠ 0 := by
  refine (ThetaAmple.top_le_preimage_iSup _ _).trans ⟨fun ⟨j, hj⟩ => ?_, fun h0 => ?_⟩
  · have h1 := (top_le_preimage_basicOpen_iff _ _ _).1 hj
    exact left_ne_zero_of_mul ((h j z (top_le_preimage_of_valAt'_ne_zero _ h1)).symm.trans_ne h1)
  · obtain ⟨i, hi, hf⟩ := exists_chart_pow u hL M z
    exact ⟨fun _ => i, (top_le_preimage_basicOpen_iff _ _ _).2
      ((h _ z hi).trans_ne (mul_ne_zero h0 (pow_ne_zero _ hf)))⟩
end GlobalTheory.ThetaVeryAmple
