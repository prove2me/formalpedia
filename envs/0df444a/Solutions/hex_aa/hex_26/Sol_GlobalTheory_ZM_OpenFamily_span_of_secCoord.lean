-- Prove2me | solution 1 for GlobalTheory.ZM.OpenFamily.span_of_secCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:02.63461+00:00
-- url     : https://prove2.me/submissions/208165b7-9e3b-4565-bd44-0c9544da145c

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f1.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectNearGoodPrimeStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_60.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyThetaCoordinateSchemeDataStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_40.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyThetaFamilyOverOpenClosure
import Theorems.hex_29.hex_85.Thm_GlobalTheory_ZM_OpenFamily_exists_spMap
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_04.hex_31.Thm_GlobalTheory_ZM_CoordChart_exists_spMap
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.OpenFamily
open GlobalTheory.ThetaClosed
variable {o : Type} [CommRing o] {g N' n : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {em : o →+* ℂ}
  {C : TObj g (N' ^ 2) J b (spMap em) → Prop}
variable {I : Ideal (MvPolynomial (Ix g (N' ^ 2)) o)} {Y : MMPre n N' I}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ}
namespace GlobalTheory.ZM.OpenFamily
theorem _root_.solution {R : Type} [CommRing R] {x : Sp R ⟶ Y.MM} {v : Ix g (N' ^ 2) → R}
    (h : SecCoord Y.de Y.th x v) : Ideal.span (Set.range v) = ⊤ := by
  obtain ⟨β, hβ⟩ := exists_spMap (x ≫ Y.s)
  have hin := Y.loc R β x v hβ h
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨c, hc⟩ := hin.2 M hM.isPrime 0
  exact hc (hle (Ideal.subset_span ⟨_, rfl⟩))
end GlobalTheory.ZM.OpenFamily
