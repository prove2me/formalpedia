-- Prove2me | solution 1 for GlobalTheory.FlagOverField.exists_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:15:40.265029+00:00
-- url     : https://prove2.me/submissions/bfcd3b2e-c0ed-49ea-ae59-9b9e144d82f8

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootDivisorsOfFrameBundle
import Theorems.hex_a7.hex_85.Thm_P2M_GlobalTheory_FlagOverField_app___eq_smul_b43c21fb3e6e
import Theorems.hex_56.hex_c7.Thm_GlobalTheory_FlagOverField_exists_chart_gr
import Theorems.hex_63.hex_ee.Thm_GlobalTheory_FlagOverField_val_detUnit_of_eq_smul
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
import Theorems.hex_1c.hex_18.Thm_GlobalTheory_Cartier_presents_ofLB
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_89.hex_cd.Thm_GlobalTheory_FlagBundle_Fr_nonempty
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_66.hex_42.Thm_GlobalTheory_FlagChain_Le_trans
import Theorems.hex_0b.hex_df.Thm_GlobalTheory_FlagChain_Same_trans
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_2b.hex_62.Thm_GlobalTheory_FlagOverField_exists_upper_of_spans
import Theorems.hex_b3.hex_3e.Thm_GlobalTheory_FlagOverField_isUnit_det_of_spans
import Theorems.hex_8d.hex_2f.Thm_GlobalTheory_FlagOverField_res_pullCol
import Theorems.hex_b1.hex_4a.Thm_GlobalTheory_FlagOverField_spans_pullCol_res
import Theorems.hex_af.hex_a0.Thm_GlobalTheory_FlagOverField_sum_smul_pullCol
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_FlatLine_FlatExists_nonempty
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagOverField
open GlobalTheory.Cartier
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.LB (resG_resG)
namespace GlobalTheory.FlagOverField
theorem _root_.solution : ∀ (F : Type) [Field F] (Y : Var F) (ι : Type) [Fintype ι] (r : ι → ℕ) (E : ι → (Sp F).Modules) (e : ∀ a, Fin (r a) → Γ(E a, ⊤)) (fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a)), (∀ a, IsVB (E a) (r a)) → (∀ a, IsFrame (e a)) → ∀ E' : Fr (ratOf Y) r r, (∀ y A', A' ∈ E'.S y ↔ AdFrame e fl y A') → ∃ gr : GlobalTheory.GoodMetric.Root r → Y.Dv, (∀ x, GlobalTheory.Cartier.toPic (gr x) = GlobalTheory.CechPic.cls ((fl x.1).root x.2) ((fl x.1).isLB_root x.2)) ∧ GlobalTheory.GoodMetric.IsGraded E' gr := by
  intro F _ Y ι _ r E e fl hE he E' hE'
  obtain ⟨B, hB⟩ := E'.nonempty (genericPoint Y.X)
  choose U₀ h₀ M₀ hM₀ hB₀ using (hE' _ _).1 hB
  choose t₀ ht₀ hf₀ using fun x : GlobalTheory.GoodMetric.Root r => exists_chart_gr (hM₀ x.1) x.2
  let c₀ (x : GlobalTheory.GoodMetric.Root r) : ((fl x.1).root x.2).ι := (⟨U₀ x.1, _, hf₀ x⟩ : Chart ((fl x.1).gr x.2) 1)
  have P (x : GlobalTheory.GoodMetric.Root r) := presents_ofLB ((fl x.1).isLB_root x.2) (c₀ x) (h₀ x.1)
  refine ⟨_, fun x => (P x).toPic_eq, B, hB, fun y x => ?_⟩
  obtain ⟨a, i⟩ := x
  obtain ⟨A, hA⟩ := E'.nonempty y
  obtain ⟨U, hy, M, hM, hAM⟩ := (hE' _ _).1 hA a
  obtain ⟨t, ht, hf⟩ := exists_chart_gr hM i
  let c : ((fl a).root i).ι := (⟨U, _, hf⟩ : Chart ((fl a).gr i) 1)
  refine ⟨A, hA, _, ?_, (P ⟨a, i⟩).isEqn c y hy⟩
  have := (hE a).isQuasicoherent
  have h₁ : U ⊓ U₀ a ≤ U := inf_le_left
  have h₂ : U ⊓ U₀ a ≤ U₀ a := inf_le_right
  have hN := spans_pullCol_res Y.str (e a) le_top h₁ hM
  have hN₀ := spans_pullCol_res Y.str (e a) le_top h₂ (hM₀ a)
  obtain ⟨T, hT, -, hMT⟩ := exists_upper_of_spans Y.str (he a) _ hN hN₀
  have hg : genericPoint Y.X ∈ U ⊓ U₀ a := memInf (gen_mem hy) (h₀ a)
  have hd : (hf.detUnit (hf₀ ⟨a, i⟩) h₁ h₂ : Γ(Y.X, U ⊓ U₀ a)) = T i i := by
    refine val_detUnit_of_eq_smul _ _ _ _ ?_
    rw [← app_resM, ← app_resM]
    refine app_π_eq_smul hN i hT ?_ ?_
    · rw [app_resM, ht]
      exact res_pullCol Y.str (e a) le_top h₁ M i
    · rw [app_resM, ht₀ ⟨a, i⟩]
      refine (res_pullCol Y.str (e a) le_top h₂ (M₀ a) i).trans (Eq.trans ?_ (sum_smul_pullCol Y.str (e a) le_top _ T i).symm)
      rw [hMT]
  have hv : (frameRat ((fl a).root i) (c₀ ⟨a, i⟩) (h₀ a) c : Y.X.functionField) = fnOf _ hg (T i i) :=
    (val_frameRat (L := (fl a).root i) (c₀ ⟨a, i⟩) (h₀ a) c (gen_mem hy)).trans (congrArg (fnOf _ hg) hd)
  refine Eq.trans ?_ hv.symm
  have hA' : A a = ((M.map (resG Y.X h₁)).map (fnOf _ hg)).transpose := by
    rw [hAM]
    ext j l
    exact (fnOf_resG h₁ hg _).symm
  have hB' : B a = (T.map (fnOf _ hg)).transpose * A a := by
    rw [hA', ← Matrix.transpose_mul, ← Matrix.map_mul, ← hMT, hB₀]
    ext j l
    exact (fnOf_resG h₂ hg _).symm
  have hu : IsUnit (A a).det := by
    rw [hA', Matrix.det_transpose]
    have hu := (isUnit_det_of_spans Y.str (he a) _ hN).map (fnOf _ hg)
    rwa [RingHom.map_det] at hu
  change (B a * (A a)⁻¹) i i = _
  rw [hB', Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  rfl
end GlobalTheory.FlagOverField
