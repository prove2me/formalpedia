-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ModelFib.exists_complete_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:52:46.109014+00:00
-- url     : https://prove2.me/submissions/1352748c-cf62-4701-acd8-17d81824bb47

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteDvrDominatingValuationStatement
import Definitions.hex_b6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeometricPowerFreeFunctorialStatement
import Definitions.hex_83.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PelUniformisedGeometricFreeStatement
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_5a.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_GtBaseChange
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_91.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelFibresPowerFree
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_CompanionTheory_Relay_complete_dvr_dominating_valuation
import Theorems.hex_43.hex_98.Thm_GlobalTheory_T_complete_dvr_dominating_valuation
import Theorems.hex_d2.hex_de.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_BlowUpChart_full_cae90b0c43b5
import Theorems.hex_ad.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_BundlesAgree_full_fe27a9b929f6
import Theorems.hex_17.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_FiniteIntegralClosure_full_5444de294a50
import Theorems.hex_f3.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_HeightOneIntersection_full_2392eee5a60d
import Theorems.hex_98.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_KrullAkizuki_full_ef9d327237d9
import Theorems.hex_94.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_LatticesAgree_full_7256769c8a26
import Theorems.hex_fe.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_MertensUpper_full_041c69557351
import Theorems.hex_d5.hex_73.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SectionNef_full_f7831f179501
import Theorems.hex_ee.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SumCp_full_8812385af3ef
import Theorems.hex_52.hex_49.Thm_P2M_GroundTheory_Heights__Heights_Model_BlowUpChart_full_93f6114d049b
import Theorems.hex_f4.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Model_BundlesAgree_full_1d5a56965b68
import Theorems.hex_7a.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Model_ChartBundlesAgree_full_ee4feff99e4b
import Theorems.hex_63.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Model_ChartGlue_full_b106bfee7a56
import Theorems.hex_4e.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Model_DominatingDVR_full_d1f19c079a94
import Theorems.hex_0e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Model_FiniteIntegralClosure_full_0f4b64d44d04
import Theorems.hex_c1.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Model_FiniteNormalization_full_2fb4faa234a5
import Theorems.hex_92.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Model_GenericGermInjective_full_5c1b3ba8c19f
import Theorems.hex_31.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Model_GenericSectionsInj_full_46239b71930a
import Theorems.hex_19.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Model_GlueModulesStar_full_2690755571fa
import Theorems.hex_19.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Model_HeightOneIntersection_full_7e2d4b9fd592
import Theorems.hex_2a.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Model_HeightOneSections_full_503d9f678f3a
import Theorems.hex_f8.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Model_InvOpenInsideRat_full_d4df49c6b3ea
import Theorems.hex_1d.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Model_InvOpenInside_full_eabab86e6e51
import Theorems.hex_89.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Model_KrullAkizukiQuotientLength_full_a303c3b7f094
import Theorems.hex_fa.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Model_KrullAkizuki_full_b7f0357d1b83
import Theorems.hex_8b.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Model_LatticesAgree_full_de9928dcea5d
import Theorems.hex_f1.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Model_MertensUpper_full_954257899a39
import Theorems.hex_4e.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Model_PrimeOpensCover_full_b983607e7dc6
import Theorems.hex_17.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackFaithful_full_e276e1b1f69b
import Theorems.hex_d9.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Model_RatLocalAffine_full_72f3bace75ef
import Theorems.hex_3a.hex_14.Thm_P2M_GroundTheory_Heights__Heights_Model_SectionNefGenerated_full_2d16352a735a
import Theorems.hex_5a.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Model_SectionNef_full_37f977bd2e0b
import Theorems.hex_d3.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Model_SpreadHomInj_full_07d53b13ba65
import Theorems.hex_db.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Model_SumCp_full_22505c1695c8
import Theorems.hex_27.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Model_TorsionFreeQuotientLength_full_242583691949
import Theorems.hex_c5.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_Model_VectorBundleLocal_full_4094555fa977
import Theorems.hex_61.hex_48.Thm_P2M_GroundTheory_Heights__Heights_Model_VectorBundleRestrict_full_b5aac3454635
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ModelFib
open IsLocalRing
namespace GlobalTheory.CompanionTheory.Ar.ModelFib
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] (hA : ¬ IsField A)
    (k : Type) [Field k] [Algebra (ResidueField A) k] [FiniteDimensional (ResidueField A) k] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R) (g : A →+* R) (_ : IsLocalHom g)
      (s : k →+* ResidueField R), IsAdicComplete (maximalIdeal R) R ∧ Function.Injective g ∧
        s.comp (algebraMap _ k) = ResidueField.map g := by
  obtain ⟨V, hV, hA1, hA2⟩ := GroundTheory.Heights₂.Heights.Model.DominatingDVR.full A hA (FractionRing A)
  haveI := hV
  let g₀ : A →+* V := (algebraMap A (FractionRing A)).codRestrict V hA1
  have hg₀ : Function.Injective g₀ := fun a b h =>
    IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h)
  haveI : IsLocalHom g₀ := ⟨fun a ha => by
    by_contra hu
    exact (hA2 a).mpr hu ha⟩
  let _ : Algebra (ResidueField A) (ResidueField V) := (ResidueField.map g₀).toAlgebra
  let Ω := AlgebraicClosure (ResidueField V)
  let σ : k →ₐ[ResidueField A] Ω := IsAlgClosed.lift
  let bs := Module.finBasis (ResidueField A) k
  let k' := IntermediateField.adjoin (ResidueField V) (Set.range fun i => σ (bs i))
  haveI : FiniteDimensional (ResidueField V) k' :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hmem : ∀ x : k, σ x ∈ k' := fun x => by
    rw [← bs.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply (ResidueField A) (ResidueField V) Ω]
    exact mul_mem (k'.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  obtain ⟨R, iR, iD, iV, f, iL, s, hc, hf, hs⟩ := GlobalTheory.T.complete_dvr_dominating_valuation V k'
  refine ⟨R, iR, iD, iV, f.comp g₀, inferInstance, s.comp (σ.toRingHom.codRestrict k'.toSubring hmem), hc,
    hf.comp hg₀, ?_⟩
  have e₁ : (σ.toRingHom.codRestrict k'.toSubring hmem).comp (algebraMap (ResidueField A) k) =
      (algebraMap (ResidueField V) k').comp (ResidueField.map g₀) := by
    ext x
    exact σ.commutes x
  rw [RingHom.comp_assoc, e₁, ← RingHom.comp_assoc, hs, ResidueField.map_comp]
end GlobalTheory.CompanionTheory.Ar.ModelFib
