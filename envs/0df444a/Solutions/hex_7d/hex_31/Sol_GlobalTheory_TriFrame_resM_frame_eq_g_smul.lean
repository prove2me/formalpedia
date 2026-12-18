-- Prove2me | solution 1 for GlobalTheory.TriFrame.resM_frame_eq_g_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:34:43.327765+00:00
-- url     : https://prove2.me/submissions/b400d431-0033-41e4-a974-bd71249c17bd

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_c2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleClassOfTriangularFrame
import Theorems.hex_84.hex_57.Thm_GlobalTheory_TriFrame_eq_coord_smul_frame
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f4.hex_be.Thm_GlobalTheory_VB_IsFrame_repr_resM
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TriFrame
variable {X : Scheme.{0}} {A : X.Opens} {G : X.Modules} {σ : Fin 1 → Γ(G, A)}
namespace GlobalTheory.TriFrame
theorem _root_.solution (hσ : IsFrame σ) (L : LB X) (ρ : ∀ k, Γ(X, A ⊓ L.U k))
    (hρ : IsGenOn A L ρ) {V V' : X.Opens} {e : Fin 1 → Γ(G, V)} {e' : Fin 1 → Γ(G, V')}
    (k k' : L.ι) (hk : V ≤ L.U k) (hk' : V' ≤ L.U k')
    (hd : coordIn hσ e 0 0 = resG X (le_inf inf_le_right (inf_le_left.trans hk)) (ρ k))
    (hd' : coordIn hσ e' 0 0 = resG X (le_inf inf_le_right (inf_le_left.trans hk')) (ρ k')) :
    resM G (inf_le_left.trans inf_le_right : V ⊓ V' ⊓ A ≤ V') (e' 0) =
      resG X (le_inf (inf_le_left.trans (inf_le_left.trans hk)) (inf_le_left.trans (inf_le_right.trans hk')) :
        V ⊓ V' ⊓ A ≤ L.U k ⊓ L.U k') (L.g k k').val •
        resM G (inf_le_left.trans inf_le_left : V ⊓ V' ⊓ A ≤ V) (e 0) := by
  have hWA : V ⊓ V' ⊓ A ≤ A := inf_le_right
  have c1 : (hσ.basis hWA).repr (resM G (inf_le_left.trans inf_le_left : V ⊓ V' ⊓ A ≤ V) (e 0)) 0 =
      resG X (le_inf hWA (inf_le_left.trans (inf_le_left.trans hk))) (ρ k) := by
    have := hσ.repr_resM (inf_le_right : V ⊓ A ≤ A) (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      V ⊓ V' ⊓ A ≤ V ⊓ A) (resM G inf_le_left (e 0)) 0
    rw [GlobalTheory.Twist.resM_resM] at this
    refine this.trans ?_
    change resG X _ (coordIn hσ e 0 0) = _
    rw [hd, GlobalTheory.LB.resG_resG]
  have c2 : (hσ.basis hWA).repr (resM G (inf_le_left.trans inf_le_right : V ⊓ V' ⊓ A ≤ V') (e' 0)) 0 =
      resG X (le_inf hWA (inf_le_left.trans (inf_le_right.trans hk'))) (ρ k') := by
    have := hσ.repr_resM (inf_le_right : V' ⊓ A ≤ A) (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      V ⊓ V' ⊓ A ≤ V' ⊓ A) (resM G inf_le_left (e' 0)) 0
    rw [GlobalTheory.Twist.resM_resM] at this
    refine this.trans ?_
    change resG X _ (coordIn hσ e' 0 0) = _
    rw [hd', GlobalTheory.LB.resG_resG]
  have hg := hρ k k' (V ⊓ V' ⊓ A) (le_inf hWA (inf_le_left.trans (inf_le_left.trans hk)))
    (le_inf hWA (inf_le_left.trans (inf_le_right.trans hk')))
    (le_inf (inf_le_left.trans (inf_le_left.trans hk)) (inf_le_left.trans (inf_le_right.trans hk')))
  rw [eq_coord_smul_frame hσ hWA (resM G _ (e' 0)), c2, hg, mul_smul, ← c1,
    ← eq_coord_smul_frame hσ hWA]
end GlobalTheory.TriFrame
