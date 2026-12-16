-- Prove2me | solution 1 for GlobalTheory.FamWtZero.exists_psi_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:47:17.276183+00:00
-- url     : https://prove2.me/submissions/f8310a0c-4f0b-4467-a11a-7877a79e5b1a

import Mathlib
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_99.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralFamilyPrescribedTermUnitAtPrime
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfSval
import Theorems.hex_64.hex_63.Thm_GlobalTheory_FamWtZero_gs_thick_eq_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_83.hex_e1.Thm_GlobalTheory_FamIntAt_exists_psi_of_psiIn
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_LN_GenericPoint_jK_mem
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_LabelsAgree_exists_good
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_37.hex_b7.Thm_GlobalTheory_ModelSum_UnionAmple_mem_wchart
import Theorems.hex_87.hex_2d.Thm_GlobalTheory_PsiInPull_gs_injective
import Theorems.hex_46.hex_3d.Thm_GlobalTheory_PsiInPull_jK_mem
import Theorems.hex_52.hex_24.Thm_GlobalTheory_PsiInPull_mem_wchart
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_19.hex_73.Thm_GlobalTheory_TauPull_jK_mem
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_86.hex_18.Thm_GlobalTheory_TorusConst_exists_good
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FamWtZero
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.FamIntAt
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.FamWtZero
theorem _root_.solution {I : Ideal R} (D : DegData R I) (χ : D.toPre.X) (hχ : χ ≠ 0) :
    ∃ Ψ : LB.Sec (LB.LinComb D.toPre.P.L (Y := Spec (CommRingCat.of R)) (K := PUnit) (fun _ => (D.toPre.c χ).left)
      (fun _ => -1)),
      (∀ (T : Over (Spec (CommRingCat.of R))) (σ : T ⟶ TF (R := R) (FractionRing R)) (z : T.left) (J),
        Good D.toPre.P.L z J → sval Ψ ((σ.left ≫ jFK (R := R) (FractionRing R)) ≫ jK R) z J =
          (val (D.toPre.psi χ) (σ.left ≫ jFK (R := R) (FractionRing R)) z J).val) ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ Spec (CommRingCat.of (R ⧸ I ^ (0 + 1)))) (z : T) (J), Good D.toPre.P.L z J →
        sval Ψ (g ≫ thick R I 0) z J = 0 := by
  have hP := D.psi_pos χ hχ
  obtain ⟨Ψ, hΨ⟩ := exists_psi_of_psiIn hP
  refine ⟨Ψ, fun T σ z J hJ => hΨ _ _ z J hJ, fun T g z J hJ => ?_⟩
  set p := J ((g ≫ thick R I 0) ≫ (D.toPre.c χ).left) with hp
  have hm : (g ≫ thick R I 0) z ∈ (D.toPre.c χ).left ⁻¹ᵁ D.toPre.P.L.U p := hJ _
  obtain ⟨_, ⟨V, hV, rfl⟩, hvV, hVp⟩ := (Spec (CommRingCat.of R)).isBasis_affineOpens.exists_subset_of_mem_open
    (show (g ≫ thick R I 0) z ∈ ((D.toPre.c χ).left ⁻¹ᵁ D.toPre.P.L.U p : (Spec (CommRingCat.of R)).Opens) from hm)
    ((D.toPre.c χ).left ⁻¹ᵁ D.toPre.P.L.U p).isOpen
  have h' : jK R ⁻¹ᵁ V ≤ (LB.LinComb D.toPre.P.L (K := PUnit) (fun _ => D.toPre.xK χ) (fun _ => -1)).U (fun _ => p) :=
    fun y hy => PsiInPull.mem_wchart _ _ _ _ (hVp hy)
  obtain ⟨a, ha, hae⟩ := hP (fun _ => p) V hV hVp h'
  have hVW : V ≤ LB.wchart D.toPre.P.L (fun _ : PUnit => (D.toPre.c χ).left) (fun _ => p) :=
    fun y hy => PsiInPull.mem_wchart _ _ _ _ (hVp hy)
  have hgen : jK R (genPt R) ∈ V := PsiInPull.jK_mem _ V fun h0 =>
    (h0.le hvV : (g ≫ thick R I 0) z ∈ (⊥ : (Spec (CommRingCat.of R)).Opens))
  have eqa : ((Spec (CommRingCat.of R)).presheaf.map (homOfLE hVW).op).hom (Ψ.f (fun _ => p)) = a := by
    refine PsiInPull.gs_injective (jK R) (genPt R) (PsiInPull.jK_mem _) V hgen ((gs_res _ _ hVW hgen _).trans ?_)
    obtain ⟨J', hJ', eJ'⟩ := exists_good D.toPre.P.L D.toPre.P.isLB (genPt R)
      (fun _ : PUnit => jK R ≫ (D.toPre.c χ).left) (fun _ => p) (fun _ _ _ => rfl) (fun _ => hVp hgen)
    have e1 := hΨ _ (𝟙 _) (genPt R) J' hJ'
    rw [Category.id_comp, sval_of Ψ (jK R) (genPt R) J' (fun _ => p) (fun _ => eJ' PUnit.unit),
      val_of (D.toPre.psi χ) (𝟙 (TK R).left) (genPt R) J' (fun _ => p) (fun _ => (congrArg J' (Category.id_comp _)).trans (eJ' PUnit.unit))] at e1
    rw [e1]
    have e := gs_pull (𝟙 _) (jK R) (genPt R) V hgen a
    rw [Category.id_comp] at e
    rw [← e, hae]
    exact ((gs_res (𝟙 _) (genPt R) h' hgen _).trans (gs_unit _ _ _ (h' hgen) _)).symm
  rw [sval_of Ψ (g ≫ thick R I 0) z J (fun _ => p) (fun _ => rfl)]
  refine (gs_res _ z hVW hvV _).symm.trans ?_
  rw [eqa]
  exact gs_thick_eq_zero I g z V hvV ha
end GlobalTheory.FamWtZero
