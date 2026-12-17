-- Prove2me | solution 1 for GlobalTheory.pull_nsmul_cls_eq_zero_of_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:28:59.320291+00:00
-- url     : https://prove2.me/submissions/4a0021d1-e3ca-4cd6-bcef-da44a2067dba

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_9d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorTrivialOnFibers
import Theorems.hex_47.hex_5c.Thm_GlobalTheory_cechPic_sp_field_eq_zero
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_ArcDataDescent_lbIso_pull
import Theorems.hex_22.hex_b3.Thm_GlobalTheory_ArcUnique_lbIso_pull
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_2e.hex_1c.Thm_GlobalTheory_EffCartierData_effCartier_idealSheaf
import Theorems.hex_b1.hex_10.Thm_GlobalTheory_EffCartierData_exists_idealSheaf_eq
import Theorems.hex_d1.hex_22.Thm_GlobalTheory_EffCartierData_idealSheaf_nsmul
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_EffCartierData_keepsRegular_iff_effCartier
import Theorems.hex_f0.hex_7a.Thm_GlobalTheory_EffCartierData_lbIso_nsmul
import Theorems.hex_eb.hex_6d.Thm_GlobalTheory_EffCartierData_lbIso_of_idealSheaf_eq
import Theorems.hex_c1.hex_ea.Thm_GlobalTheory_EffCartierData_lbIso_pull
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_Ex_GenericFibre_lbIso_pull
import Theorems.hex_42.hex_d2.Thm_GlobalTheory_FamRep_lbIso_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_LN_GenericPoint_lbIso_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f1.hex_bd.Thm_GlobalTheory_PELPull_lbIso_pull
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_25.hex_e6.Thm_GlobalTheory_ThetaAffineGlue_lbIso_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_21.hex_79.Thm_GlobalTheory_ZH_PolAgree_lbIso_pull
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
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
import Theorems.hex_bd.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_nsmul
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {S S' X' : Scheme.{0}} (B : GlobalTheory.EffCartierData S') (n : ℕ) (h : S ⟶ S') (q : S ⟶ X')
    (I : X'.IdealSheafData), IsIso h → FinalTheorems.EffCartier I → I.comap q = (B.idealSheaf ^ n).comap h →
    ∀ (W : Scheme.{0}) (K : Type) [Field K] (g : W ⟶ S) (a : W ⟶ Sp K) (x0 : Sp K ⟶ X'), g ≫ q = a ≫ x0 →
    GlobalTheory.CechPic.pull (g ≫ h) (n • GlobalTheory.CechPic.cls B.lb B.isLB_lb) = 0 := by
  intro S S' X' B n h q I hh hI hc W K _ g a x0 hg
  obtain ⟨D, hD⟩ := GlobalTheory.EffCartierData.exists_idealSheaf_eq hI
  have kh : (B.nsmul n).KeepsRegular h := (B.nsmul n).keepsRegular_of_flat h
  have e1 : ((B.nsmul n).pull h kh).idealSheaf = D.idealSheaf.comap q := by
    rw [GlobalTheory.EffCartierData.idealSheaf_pull, GlobalTheory.EffCartierData.idealSheaf_nsmul, hD, hc]
  have kq : D.KeepsRegular q := (D.keepsRegular_iff_effCartier q).2
    (e1 ▸ ((B.nsmul n).pull h kh).effCartier_idealSheaf)
  have e2 : ((B.nsmul n).pull h kh).idealSheaf = (D.pull q kq).idealSheaf := by
    rw [e1, GlobalTheory.EffCartierData.idealSheaf_pull]
  have i1 := ((B.nsmul n).pull h kh).lbIso_of_idealSheaf_eq (D.pull q kq) e2
  have key : GlobalTheory.CechPic.pull h (n • GlobalTheory.CechPic.cls B.lb B.isLB_lb) =
      GlobalTheory.CechPic.pull q (GlobalTheory.CechPic.cls D.lb D.isLB_lb) := by
    rw [← GlobalTheory.CechPic.cls_lbPow B.isLB_lb n (B.isLB_lbPow n),
      ← (GlobalTheory.CechPic.cls_eq_iff (B.nsmul n).isLB_lb (B.isLB_lbPow n)).2 (B.lbIso_nsmul n),
      ← GlobalTheory.CechPic.cls_pull (B.nsmul n).isLB_lb h (pull_isLB (B.nsmul n).isLB_lb h),
      ← GlobalTheory.CechPic.cls_pull D.isLB_lb q (pull_isLB D.isLB_lb q),
      ← (GlobalTheory.CechPic.cls_eq_iff ((B.nsmul n).pull h kh).isLB_lb (pull_isLB (B.nsmul n).isLB_lb h)).2
        ((B.nsmul n).lbIso_pull h kh),
      ← (GlobalTheory.CechPic.cls_eq_iff (D.pull q kq).isLB_lb (pull_isLB D.isLB_lb q)).2 (D.lbIso_pull q kq)]
    exact (GlobalTheory.CechPic.cls_eq_iff _ _).2 i1
  rw [GlobalTheory.CechPic.pull_comp, key, ← GlobalTheory.CechPic.pull_comp, hg, GlobalTheory.CechPic.pull_comp,
    cechPic_sp_field_eq_zero K (GlobalTheory.CechPic.pull x0 _), map_zero]
end GlobalTheory
