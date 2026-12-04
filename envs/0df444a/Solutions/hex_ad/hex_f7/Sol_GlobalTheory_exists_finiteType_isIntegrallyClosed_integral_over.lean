-- Prove2me | solution 1 for GlobalTheory.exists_finiteType_isIntegrallyClosed_integral_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:50:22.922429+00:00
-- url     : https://prove2.me/submissions/bfabaf7c-781e-4312-b526-bcea7955cf42

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_14.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOver
import Theorems.hex_b5.hex_d3.Thm_GlobalTheory_isFractionRing_of_forall_eq_div
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (A B : Type) [CommRing A] [Algebra.EssFiniteType ℤ A] [CommRing B] [IsDomain B]
      [IsIntegrallyClosed B] [Algebra A B] (C : Subalgebra A B), Algebra.FiniteType A C →
      (∀ b : B, ∃ a ∈ C, ∃ s ∈ C, s ≠ 0 ∧ s * b = a) →
      ∃ C' : Subalgebra A B, C ≤ C' ∧ Algebra.FiniteType A C' ∧ IsIntegrallyClosed C' ∧
        ∀ x ∈ C', IsIntegral C x := by
  intro A B _ _ _ _ _ _ C hC hfrac
  haveI : Algebra.FiniteType A C := hC
  haveI : Algebra.EssFiniteType ℤ C := Algebra.EssFiniteType.comp ℤ A C
  haveI : IsNoetherianRing C := Algebra.EssFiniteType.isNoetherianRing ℤ C
  set K := FractionRing B
  set D : Subalgebra C B := integralClosure C B with hD
  haveI hCK : IsFractionRing C K := by
    refine isFractionRing_of_forall_eq_div (B := B) K C Subtype.val_injective
      (fun b => ?_)
    obtain ⟨a, ha, s, hs, hne, e⟩ := hfrac b
    refine ⟨⟨a, ha⟩, ⟨s, hs⟩, ?_, e⟩
    intro h0; apply hne; simpa using congrArg Subtype.val h0
  haveI hDK : IsFractionRing D K := by
    refine isFractionRing_of_forall_eq_div (B := B) K D Subtype.val_injective
      (fun b => ?_)
    obtain ⟨a, ha, s, hs, hne, e⟩ := hfrac b
    refine ⟨⟨a, D.algebraMap_mem ⟨a, ha⟩⟩, ⟨s, D.algebraMap_mem ⟨s, hs⟩⟩, ?_, e⟩
    intro h0; apply hne; simpa using congrArg Subtype.val h0
  have hinjBK : Function.Injective (IsScalarTower.toAlgHom C B K) :=
    IsFractionRing.injective B K

  have hfinK : Module.Finite C (integralClosure C K) := by
    haveI := finite_integralClosure_of_essFiniteType_int C
    let e : FractionRing C ≃ₐ[C] K := IsLocalization.algEquiv (nonZeroDivisors C) _ _
    exact Module.Finite.equiv e.mapIntegralClosure.toLinearEquiv
  have hfinD : Module.Finite C D := by
    let f : D →ₗ[C] integralClosure C K :=
      { toFun := fun x => ⟨algebraMap B K x, x.2.map (IsScalarTower.toAlgHom C B K)⟩
        map_add' := fun x y => by ext; simp
        map_smul' := fun c x => by
          ext; simp [Algebra.smul_def]; left; exact (IsScalarTower.algebraMap_apply C B K c).symm }
    refine Module.Finite.of_injective f (fun x y hxy => ?_)
    apply Subtype.ext; apply IsFractionRing.injective B K
    exact congrArg Subtype.val hxy
  have hftD : Algebra.FiniteType A D := Algebra.FiniteType.trans hC inferInstance
  have hicD : IsIntegrallyClosed D := by
    refine (isIntegrallyClosed_iff K).mpr (fun {x} hx => ?_)
    have hxB : IsIntegral B x := hx.tower_top
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxB
    have hxC : IsIntegral C (algebraMap B K y) := isIntegral_trans _ hx
    have hyC : IsIntegral C y := (isIntegral_algHom_iff _ hinjBK).mp hxC
    exact ⟨⟨y, hyC⟩, rfl⟩
  refine ⟨D.restrictScalars A, fun x hx => ?_, hftD, hicD, fun x hx => hx⟩
  exact isIntegral_algebraMap (R := C) (A := B) (x := ⟨x, hx⟩)
end GlobalTheory
