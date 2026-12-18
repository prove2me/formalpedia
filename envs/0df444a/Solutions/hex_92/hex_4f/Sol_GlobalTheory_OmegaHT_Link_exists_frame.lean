-- Prove2me | solution 1 for GlobalTheory.OmegaHT.Link.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:56:15.130793+00:00
-- url     : https://prove2.me/submissions/81f6c354-d354-4227-a040-4a09bd11d078

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtFieldPoint
import Definitions.hex_51.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFrameTransitionCoefficients
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualFrameCoefficients
import Definitions.hex_5b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSheafLocalModelBundleStatement
import Definitions.hex_19.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFrameAtIntegralPointStatement
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModel
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLinkStatement
import Theorems.hex_65.hex_77.Thm_GlobalTheory_OmegaHT_Link_exists_unique_coords
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_DualPull_isIso_theta
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_53.hex_8f.Thm_GlobalTheory_LieVB_exists_isFrame_omega
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_semi
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_38.hex_e8.Thm_GlobalTheory_TanSec_Frame_exists_unique_coords
import Theorems.hex_b5.hex_69.Thm_GlobalTheory_TanSec_Frame_frames_pullback
import Theorems.hex_3d.hex_fb.Thm_GlobalTheory_TanSec_Frame_isFrame_form
import Theorems.hex_78.hex_44.Thm_GlobalTheory_TanSec_Frame_isFrame_secOf
import Theorems.hex_2f.hex_26.Thm_GlobalTheory_TanSec_Frame_isIso_theta
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_TanSec_Frame_tanMor_eq
import Theorems.hex_23.hex_bc.Thm_GlobalTheory_TanSec_Glue_appLE_dualApp_secOf_tanMor
import Theorems.hex_65.hex_82.Thm_GlobalTheory_TanSec_Glue_tanMor_eq
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_a8.Thm_GlobalTheory_Vert_DivPull_pullbackComp_inv_app
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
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
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ChainPts
open GlobalTheory.LineNorm (IsTanBasis)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.Link
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.Conormal GlobalTheory.DualPull GlobalTheory.TanSec
open GlobalTheory.Twist (resM resM_resM resM_self app_resM resM_smul)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {X : Scheme.{0}} (t : SAB H X)
namespace GlobalTheory.OmegaHT.Link
theorem _root_.solution {Z S : Scheme.{0}} (π : Z ⟶ X) (h : S ⟶ Z) {V : S.Opens} (hV : IsAffineOpen V) {g : ℕ}
    {e : Fin g → (Sp (DualNumber Γ(S, V)) ⟶ t.G.left)} (he : IsTanBasis t (R := Γ(S, V)) (hV.fromSpec ≫ h ≫ π) e) :
    ∃ ε : Fin g → Γ((Scheme.Modules.pullback h).obj (dual ((Scheme.Modules.pullback π).obj (omega t.G))), V),
      VB.IsFrame ε ∧ ∀ (k : Type) [Field k] (κ : Γ(S, V) →+* k) (l : Fin g)
        (hv : IsTanAtG t (spMap κ ≫ hV.fromSpec ≫ h ≫ π) (spMap (Formalism.L2.Pj.dualMap κ) ≫ e l)) {U : X.Opens}
        (hU : ⊤ ≤ (spMap κ ≫ hV.fromSpec ≫ h ≫ π) ⁻¹ᵁ U) (s : Γ(omega t.G, U)) {T : Z.Opens} (hT : T ≤ π ⁻¹ᵁ U)
        {T' : S.Opens} (hT' : T' ≤ V) (hTT : T' ≤ h ⁻¹ᵁ T) (hw : ⊤ ≤ (spMap κ ≫ hV.fromSpec) ⁻¹ᵁ T'),
        (Scheme.ΓSpecIso (.of k)).hom ((spMap κ ≫ hV.fromSpec).appLE T' ⊤ hw
          (dualApp ((theta h _).app V (ε l)) hT' (pullbackSections h _ hTT (pullbackSections π _ hT s)))) =
          tanEv t hv hU s := by
  have := t.semi
  have := t.semi.smooth
  let j : Sp Γ(S, V) ⟶ S := hV.fromSpec
  have : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  have hj : j ''ᵁ ⊤ = V := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hV.opensRange_fromSpec
  have hθ := Frame.isIso_theta h (Frame.frames_pullback π (exists_isFrame_omega t.G))
  have hθ' := Frame.isIso_theta j (Frame.frames_pullback (h ≫ π) (exists_isFrame_omega t.G))
  have h₁ := Frame.isFrame_form _ (exists_unique_coords t he)
  have h₂ := h₁.map_iso (dualIso ((Scheme.Modules.pullbackComp j (h ≫ π)).app (omega t.G))).hom
  have h₃ : VB.IsFrame fun l => secOf j ((Scheme.Modules.pullback (h ≫ π)).obj (omega t.G))
      ((Scheme.Modules.pullbackComp j (h ≫ π)).hom.app _ ≫ tanMor t.G (j ≫ h ≫ π) (e l)) := by
    refine Frame.isFrame_secOf j _ hθ' _ ?_
    refine (congrArg VB.IsFrame (funext fun i => ?_)).mpr h₂
    rw [Frame.tanMor_eq (he.1 i)]
    rfl
  have h₄ := ((h₃.res hj.ge).map_iso (dualIso ((Scheme.Modules.pullbackComp h π).app (omega t.G))).hom).map_iso
    (inv (theta h ((Scheme.Modules.pullback π).obj (omega t.G))))
  refine ⟨_, h₄, fun k _ κ l hv U hU s T hT T' hT' hTT hw => ?_⟩
  have h₅ : T' ≤ (h ≫ π) ⁻¹ᵁ U := hTT.trans (h.preimage_mono hT)
  rw [← Glue.appLE_dualApp_secOf_tanMor t κ j (h ≫ π) hθ' (he.1 l) rfl (Category.assoc _ _ _) hv hU s
    (hT'.trans hj.ge) h₅ hw]
  have e₀ := IsIso.inv_hom_id (theta h ((Scheme.Modules.pullback π).obj (omega t.G)))
  have e₁ (σ) : (theta h ((Scheme.Modules.pullback π).obj (omega t.G))).app V
      ((inv (theta h ((Scheme.Modules.pullback π).obj (omega t.G)))).app V σ) = σ := congr(($e₀).app V σ)
  have e₂ := Vert.DivPull.pullbackComp_inv_app h π (omega t.G) hT hTT h₅ s
  have e₃ := ((Scheme.Modules.pullbackComp h π).app (omega t.G)).inv_hom_id
  have e₄ : ((Scheme.Modules.pullbackComp h π).hom.app (omega t.G)).app _
      (((Scheme.Modules.pullbackComp h π).inv.app (omega t.G)).app _ (pullbackSections (h ≫ π) _ h₅ s)) =
      pullbackSections (h ≫ π) _ h₅ s := congr(($e₃).app _ (pullbackSections (h ≫ π) _ h₅ s))
  rw [e₂] at e₄
  rw [e₁, ← e₄]
  rfl
end GlobalTheory.OmegaHT.Link
