-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_IntClosureLocFinite_proof_b41b36e97dba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T03:53:59.149445+00:00
-- url     : https://prove2.me/submissions/ac5bc3dc-c621-492c-96b2-d13b3ff4946c

import Mathlib
import Definitions.hex_53.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StIntClosureLocFinite
import Definitions.hex_b9.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StRelAlgClosureFinite
import Definitions.hex_0c.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Assembly
import Definitions.hex_e6.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PIntClosureLocFinite
import Theorems.hex_34.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_BlowUpChart_equiv_0396188e9345
import Theorems.hex_d2.hex_de.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_BlowUpChart_full_cae90b0c43b5
import Theorems.hex_cd.hex_77.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_BundlesAgree_equiv_b3f485893abc
import Theorems.hex_ad.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_BundlesAgree_full_fe27a9b929f6
import Theorems.hex_6f.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_ClearDenominators_equiv_7e8f63595873
import Theorems.hex_2a.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_Dominates_equiv_25ce9aaa0a49
import Theorems.hex_03.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_DominatingDVR_equiv_360232e0e385
import Theorems.hex_58.hex_17.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_FiniteIntegralClosure_equiv_119cab424104
import Theorems.hex_17.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_FiniteIntegralClosure_full_5444de294a50
import Theorems.hex_37.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_HeightOneIntersection_equiv_8770081d66e8
import Theorems.hex_f3.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_HeightOneIntersection_full_2392eee5a60d
import Theorems.hex_f6.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_KrullAkizuki_equiv_dc190e01df28
import Theorems.hex_98.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_KrullAkizuki_full_ef9d327237d9
import Theorems.hex_08.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_LatticesAgree_equiv_12f6f6ffc009
import Theorems.hex_94.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_LatticesAgree_full_7256769c8a26
import Theorems.hex_bc.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_MertensUpper_equiv_5b700530320b
import Theorems.hex_fe.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_MertensUpper_full_041c69557351
import Theorems.hex_fa.hex_94.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SectionNef_equiv_77d18ef4e695
import Theorems.hex_d5.hex_73.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SectionNef_full_f7831f179501
import Theorems.hex_4c.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_equiv_c44baf2ba3eb
import Theorems.hex_8a.hex_78.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadIso_equiv_221dddaf2d5b
import Theorems.hex_68.hex_48.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SumCp_equiv_3655b3fdecb0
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


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Inter
namespace IntClosureLocFinite
theorem _root_.solution (h : RelAlgClosureFinite.Statement) :
    IntClosureLocFinite.Statement := by
  classical
  intro F L _ _ φ S hS A T hDA hloc
  let : Algebra A L := (φ.comp A.subtype).toAlgebra

  let D : Subring F := Subring.closure (T : Set F)
  have : Algebra.FiniteType ℤ D :=
    Algebra.FiniteType.equiv ((Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset T))
      (Subring.closureEquivAdjoinInt _).symm
  let : Algebra D L := (φ.comp D.subtype).toAlgebra
  let : Algebra D A := (Subring.inclusion hDA).toAlgebra
  have : IsScalarTower D A L := IsScalarTower.of_algebraMap_eq fun _ => rfl

  let K := FractionRing D
  have hinj : Function.Injective (φ.comp D.subtype) := φ.injective.comp Subtype.val_injective
  let : Algebra K L := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower D K L :=
    IsScalarTower.of_algebraMap_eq fun d => (IsFractionRing.lift_algebraMap hinj d).symm
  have hKS : IntermediateField.adjoin K (S : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Subfield.closure (S : Set L) := hS ▸ Subfield.mem_top x
    exact (Subfield.closure_le (t := (IntermediateField.adjoin K (S : Set L)).toSubfield)).mpr
      (IntermediateField.subset_adjoin K _) hx

  let M := algebraicClosure K L
  have : FiniteDimensional K M := h K L S hKS
  have : IsScalarTower D M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfin : Module.Finite D (integralClosure D M) :=
    GroundTheory.Heights₂.Heights.Model.FiniteIntegralClosure.full D K M
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨s.image fun g : integralClosure D M => ((g : M) : L), fun x hx => ?_⟩

  let U : Submonoid D := (IsUnit.submonoid A).comap (Subring.inclusion hDA)
  have : IsLocalization U A := by
    rw [isLocalization_iff]
    refine ⟨fun y => y.2, fun z => ?_, fun {d₁ d₂} hd => ⟨1, ?_⟩⟩
    · obtain ⟨b, hb, c, hc, hc0, hcA, hzc⟩ := hloc z z.2
      have hunit : IsUnit (Subring.inclusion hDA ⟨c, hc⟩) :=
        IsUnit.of_mul_eq_one (⟨c⁻¹, hcA⟩ : A) (Subtype.ext (mul_inv_cancel₀ hc0))
      exact ⟨(⟨b, hb⟩, ⟨⟨c, hc⟩, hunit⟩), Subtype.ext hzc⟩
    · rw [Subring.inclusion_injective hDA hd]
  obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := A) U x hx

  obtain ⟨y, hy⟩ : ∃ y : L, y = (⟨m, hm⟩ : U) • x := ⟨_, rfl⟩
  rw [← hy] at hmx
  have hyK : IsIntegral K y := hmx.tower_top
  let yM : M := ⟨y, hyK⟩
  have hyMint : IsIntegral D yM := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom D M L) (fun a b hab => Subtype.ext hab)]
    exact hmx
  have hyspan : (⟨yM, hyMint⟩ : integralClosure D M) ∈ Submodule.span D (s : Set _) :=
    hs ▸ Submodule.mem_top
  let f : integralClosure D M →ₗ[D] L :=
    (IsScalarTower.toAlgHom D M L).toLinearMap ∘ₗ (integralClosure D M).val.toLinearMap
  have hyD : y ∈ Submodule.span D ((s.image fun g : integralClosure D M => ((g : M) : L)) : Set L) := by
    have hmap := Submodule.mem_map_of_mem (f := f) hyspan
    rw [Submodule.map_span] at hmap
    rw [Finset.coe_image]
    exact hmap
  have hyA := Submodule.span_subset_span D A _ hyD

  have hu : IsUnit (algebraMap D A m) := hm
  have hyu : y = (hu.unit : A) • x := by
    rw [hy, Submonoid.smul_def, IsUnit.unit_spec, algebraMap_smul]
  have hx' : x = ((hu.unit⁻¹ : Aˣ) : A) • y := by
    rw [hyu, smul_smul, Units.inv_mul, one_smul]
  rw [hx']
  exact Submodule.smul_mem _ _ hyA
end IntClosureLocFinite
end GroundTheory.Heights₂.Heights.Inter
