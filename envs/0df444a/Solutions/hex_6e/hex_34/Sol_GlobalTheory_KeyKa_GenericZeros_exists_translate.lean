-- Prove2me | solution 1 for GlobalTheory.KeyKa.GenericZeros.exists_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:06:37.959416+00:00
-- url     : https://prove2.me/submissions/5f510158-7079-493a-ba5f-98ad8971ee74

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_2d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DetNeZeroOfGenericLinearFormsVanish
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FiniteOfIsClosedSingleton
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Theorems.hex_0f.hex_fc.Thm_GlobalTheory_KeyKa_GenericZeros_spMap_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.GenericZeros
open EtBaseChange
namespace GlobalTheory.KeyKa.GenericZeros
theorem _root_.solution {k F K : Type} [CommRing k] [CommRing F] [CommRing K] (a : k →+* F) (e : F →+* K)
    {G : Over (Sp k)} [GrpObj G] {G' : Over (Sp K)} [GrpObj G'] {φ : G'.left ⟶ G.left}
    (h : IsGrpPullback G' G (spMap (e.comp a)) φ) (E : DualNumber k →+* DualNumber K)
    (h₁ : ∀ r, E (algebraMap k _ r) = algebraMap K _ (e (a r))) (h₂ : E DualNumber.eps = DualNumber.eps)
    (z' : 𝟙_ (Over (Sp K)) ⟶ G') (q : Sp F ⟶ G.left) (hq : q ≫ G.hom = spMap a) (hz : spMap e ≫ q = z'.left ≫ φ)
    (v : epsR k ⟶ G) (v' : epsR K ⟶ G') (hv : v'.left ≫ φ = spMap E ≫ v.left) :
    ∃ r : Sp (DualNumber F) ⟶ G.left,
      ((toUnit (epsR K) ≫ z') * v').left ≫ φ = spMap (Chart.dualMapR e) ≫ r := by
  have hE : (Chart.dualMapR e).comp (Chart.dualMapR a) = E := by
    refine RingHom.ext fun t => ?_
    have : t = algebraMap k _ t.fst + algebraMap k _ t.snd * DualNumber.eps := by
      ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
    conv_rhs => rw [this, map_add, map_mul, h₁, h₁, h₂]
    ext <;> simp [Chart.dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
  have c₁ : (Chart.dualMapR e).comp (algebraMap F (DualNumber F)) = (algebraMap K (DualNumber K)).comp e := by
    ext r <;> simp [Chart.dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
  have c₂ : (Chart.dualMapR a).comp (algebraMap k (DualNumber k)) = (algebraMap F (DualNumber F)).comp a := by
    ext r <;> simp [Chart.dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
  have s₁ : spMap (Chart.dualMapR e) ≫ spMap (algebraMap F (DualNumber F)) =
      spMap (algebraMap K (DualNumber K)) ≫ spMap e := by rw [spMap_comp, spMap_comp, c₁]
  have s₂ : spMap (Chart.dualMapR a) ≫ spMap (algebraMap k (DualNumber k)) =
      spMap (algebraMap F (DualNumber F)) ≫ spMap a := by rw [spMap_comp, spMap_comp, c₂]
  let T : Over (Sp k) := Over.mk (spMap (algebraMap F (DualNumber F)) ≫ spMap a)
  let qT : T ⟶ G := Over.homMk (spMap (algebraMap F (DualNumber F)) ≫ q)
    ((Category.assoc _ _ _).trans (congrArg (spMap (algebraMap F (DualNumber F)) ≫ ·) hq))
  have hvw : v.left ≫ G.hom = spMap (algebraMap k (DualNumber k)) := Over.w v
  let vT : T ⟶ G := Over.homMk (spMap (Chart.dualMapR a) ≫ v.left)
    ((Category.assoc _ _ _).trans ((congrArg (spMap (Chart.dualMapR a) ≫ ·) hvw).trans s₂))
  have hD : spMap (Chart.dualMapR e) ≫ spMap (algebraMap F (DualNumber F)) ≫ spMap a =
      spMap (algebraMap K (DualNumber K)) ≫ spMap (e.comp a) := by
    rw [← Category.assoc, s₁, Category.assoc, spMap_comp a e]
  let D : Over.mk ((epsR K).hom ≫ spMap (e.comp a)) ⟶ T := Over.homMk (spMap (Chart.dualMapR e)) hD
  have e₁ : (D ≫ qT).left = (toUnit (epsR K) ≫ z').left ≫ φ := by
    show spMap (Chart.dualMapR e) ≫ spMap (algebraMap F (DualNumber F)) ≫ q =
      (spMap (algebraMap K (DualNumber K)) ≫ z'.left) ≫ φ
    rw [← Category.assoc, s₁, Category.assoc, hz]
    exact (Category.assoc _ _ _).symm
  have e₂ : (D ≫ vT).left = v'.left ≫ φ := by
    refine Eq.trans ?_ hv.symm
    show spMap (Chart.dualMapR e) ≫ spMap (Chart.dualMapR a) ≫ v.left = _
    rw [← Category.assoc, spMap_comp, hE]
  refine ⟨(qT * vT).left, ?_⟩
  rw [← h.2 (epsR K) _ _ (D ≫ qT) (D ≫ vT) e₁ e₂, ← MonObj.comp_mul]
  rfl
end GlobalTheory.KeyKa.GenericZeros
