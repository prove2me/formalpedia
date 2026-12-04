-- Prove2me | solution 1 for GlobalTheory.FamGlue.hasTh_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:25:21.790002+00:00
-- url     : https://prove2.me/submissions/1d620037-a6fc-423a-832e-5b48da2bfd22

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullbackStatement
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_e8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyFromVeryDensePointsStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_b4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VeryDenseClosedPointObjectsOfMinimalPrimesStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapeOfGenericPointStatement
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianSchemeStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyOverThetaPointScheme
import Theorems.hex_2e.hex_cf.Thm_GlobalTheory_FamGlue_hasTh_iff
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_da.hex_87.Thm_GlobalTheory_T_hasThetaConstants_ring_baseChange
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamGlue
open ShapePull ThetaClosed
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ}
namespace GlobalTheory.FamGlue
theorem _root_.solution (h₂ : Out.Laws2) {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {s : Sp R ⟶ Sp o}
    {s' : Sp R' ⟶ Sp o} {t : TObj g (N' ^ 2) J b s} {t' : TObj g (N' ^ 2) J b s'} (h : TMap t' t (spMap φ))
    {v : Ix g (N' ^ 2) → R} (H : t.HasTh (𝟙 _) v) : t'.HasTh (𝟙 _) (fun a => φ (v a)) :=
  (hasTh_iff h ((Category.id_comp _).trans (Category.comp_id _).symm) _).2 (T.hasThetaConstants_ring_baseChange h₂ o g N' J b _ s t R R' φ _ v H)
end GlobalTheory.FamGlue
