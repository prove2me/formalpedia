-- Prove2me | solution 1 for GlobalTheory.FlagSec.coord_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:08:32.233874+00:00
-- url     : https://prove2.me/submissions/888b4a15-db1f-46fa-ae8a-44e8bb3d0fbe

import Mathlib
import Definitions.hex_d0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagAgree
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_ee.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepOfIsEigBasis
import Theorems.hex_94.hex_d8.Thm_GlobalTheory_FlagSec_evalPt_appLE
import Theorems.hex_ca.hex_c5.Thm_GlobalTheory_FlagSec_repr_change
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f5.hex_09.Thm_GaussValuationUniqueness_sub_apply
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c9.hex_2b.Thm_GlobalTheory_ArtinKernel_evalPt_appLE
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_37.hex_b1.Thm_GlobalTheory_HolLieFrame_evalPt_appLE
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a2.hex_6b.Thm_GlobalTheory_RelChart_evalPt_appLE
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f4.hex_be.Thm_GlobalTheory_VB_IsFrame_repr_resM
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
import Theorems.hex_83.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_F_evalPt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagSec
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.TangentOrigin
variable {K : Type} [CommRing K] {Bs Y : Scheme.{0}} {M : Bs.Modules} [M.IsQuasicoherent] {m : ℕ} (π : Y ⟶ Bs)
namespace GlobalTheory.FlagSec
theorem _root_.solution (fl : Vert.Flag ((Scheme.Modules.pullback π).obj M) m) (y : Sp K ⟶ Y) (z : Sp K ⟶ Bs)
    (hz : z = y ≫ π) (i : Fin m) {U : Y.Opens} (e : Γ(fl.gr i, U)) {V V' : Bs.Opens} {f : Fin m → Γ(M, V)}
    {f' : Fin m → Γ(M, V')} (hf : IsFrame f) (hf' : IsFrame f') {W W' : Y.Opens} (hW : W ≤ U) (hW' : W' ≤ U)
    (hWV : W ≤ π ⁻¹ᵁ V) (hWV' : W' ≤ π ⁻¹ᵁ V') (t : Γ(fl.F i.succ, W)) (t' : Γ(fl.F i.succ, W'))
    (ht : (fl.π i).app W t = Twist.resM _ hW e) (ht' : (fl.π i).app W' t' = Twist.resM _ hW' e)
    (hx : ⊤ ≤ y ⁻¹ᵁ W) (hx' : ⊤ ≤ y ⁻¹ᵁ W') (hx'' : ⊤ ≤ y ⁻¹ᵁ (W ⊓ W')) (hxx : ⊤ ≤ z ⁻¹ᵁ (V ⊓ V')) :
    ∃ s : Γ(fl.F i.castSucc, W ⊓ W'), ∀ b,
      ∑ a, evalPt z (V ⊓ V') hxx (trCo hf f' b a) *
          evalPt y W' hx' (((hf'.pullback π).basis hWV').repr ((fl.ι i.succ).app W' t') a) =
        evalPt y W hx (((hf.pullback π).basis hWV).repr ((fl.ι i.succ).app W t) b) +
        evalPt y (W ⊓ W') hx'' (((hf.pullback π).basis (inf_le_left.trans hWV)).repr
          ((fl.ι i.castSucc).app (W ⊓ W') s) b) := by
  subst hz
  have hex : Function.Exact ((fl.step i).app (W ⊓ W')) ((fl.π i).app (W ⊓ W')) :=
    QCoh.exact_app_of_exact_of_mono (ShortComplex.exact_cokernel (fl.step i)) (W ⊓ W')
  have h0 : (fl.π i).app (W ⊓ W') (Twist.resM _ inf_le_right t' - Twist.resM _ inf_le_left t) = 0 := by
    rw [map_sub, Twist.app_resM, Twist.app_resM, ht, ht', Twist.resM_resM, Twist.resM_resM, sub_self]
  obtain ⟨s, hs⟩ := (hex _).1 h0
  refine ⟨s, fun b => ?_⟩
  have h1 : (fl.ι i.castSucc).app (W ⊓ W') s = Twist.resM _ inf_le_right ((fl.ι i.succ).app W' t') -
      Twist.resM _ inf_le_left ((fl.ι i.succ).app W t) := by
    rw [← Twist.app_resM, ← Twist.app_resM, ← map_sub, ← hs, ← fl.step_ι i]
    rfl
  have h2 : W ⊓ W' ≤ π ⁻¹ᵁ (V ⊓ V') := fun p hp => ⟨hWV hp.1, hWV' hp.2⟩
  rw [h1, map_sub, Finsupp.sub_apply, map_sub, IsFrame.repr_resM _ hWV inf_le_left, evalPt_res y _ hx, add_sub_cancel,
    repr_change π hf hf' _ (inf_le_right.trans hWV') h2, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, evalPt_appLE π y _ _ h2 hx'' hxx, IsFrame.repr_resM _ hWV' inf_le_right, evalPt_res y _ hx']
end GlobalTheory.FlagSec
