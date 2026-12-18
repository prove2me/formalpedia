-- Prove2me | solution 1 for GlobalTheory.FlagRankTwoStar.exists_cokernel_twist_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:23.855836+00:00
-- url     : https://prove2.me/submissions/9c51cb4c-56d0-4f9f-8a58-59bcc8d09754

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_cb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeSymmetric
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExists
import Definitions.hex_45.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMapExtendsAfterScaling
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairDivisorClassSumStatement
import Definitions.hex_1e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairDivisorCapDegVanish
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_93.hex_65.Thm_Formalism_ThetaLiftIndependence_DeterminantSwapLemmas_equiv_apply
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_f7.hex_a2.Thm_GlobalTheory_AmpleBasis_extends_one
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_b6.hex_65.Thm_GlobalTheory_Cartier_SecMaps_isRegularSec
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_ec.hex_d1.Thm_GlobalTheory_Frames_NonzeroGenerates_sec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_05.hex_65.Thm_GlobalTheory_GenericFibreSections_sec_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_0b.hex_70.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OpenModelSections_Model_extends_one
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_7b.hex_9b.Thm_GlobalTheory_ModelPresentation_nonempty_cokernel_iso
import Theorems.hex_b9.hex_09.Thm_GlobalTheory_Moduli_LevelAction_sec_ext
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_d4.hex_31.Thm_GlobalTheory_NormTheta_sec_ext
import Theorems.hex_e7.hex_60.Thm_GlobalTheory_OneBasis_UnifLoc_sec_ext
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_32.hex_d0.Thm_GlobalTheory_Reg_TieUniq_sec_ext
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_95.hex_fc.Thm_GlobalTheory_SS_StalkGlue_sec_ext
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_e5.hex_21.Thm_GlobalTheory_SameForm_refl
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_SecAlg_sec_ext
import Theorems.hex_ce.hex_57.Thm_GlobalTheory_SecGlue_sec_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_6b.Thm_GlobalTheory_ShFam_Pad_Guard_SameFlags_refl
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_57.hex_7a.Thm_GlobalTheory_ThetaDictCompare_SameVal_refl
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_TorsionZero_sec_ext
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
import Theorems.hex_09.hex_66.Thm_GlobalTheory_Twist_preservesFiniteColimits_twistFunctor
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_ac.hex_21.Thm_GlobalTheory_UU_SchurComp_sec_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_97.hex_c0.Thm_GlobalTheory_VB_IsVB_isQuasicoherent
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_6b.hex_19.Thm_GlobalTheory_VB_Sub_isQuasicoherent
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_Vert_Model_GenIso_eqn_div_of_hom
import Theorems.hex_c1.hex_fe.Thm_GlobalTheory_Vert_Model_resG_injective
import Theorems.hex_74.hex_18.Thm_GlobalTheory_Vert_VertDiv_Extends_cls_eq_ofEff
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_98.hex_f0.Thm_GlobalTheory_Vert_VertDiv_extends_one
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_23.hex_12.Thm_GlobalTheory_ZH_WtPart_sec_ext
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7b.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_triv
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.FlagRankTwoStar
open GlobalTheory.Vert.Model
open GlobalTheory.VB (IsVB Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory.LB (resG_resG resG_self)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Z : Model O}
namespace GlobalTheory.FlagRankTwoStar
theorem _root_.solution {E E' : Z.X.Modules} (hE : IsVB E 1) (hE' : IsVB E' 1)
    {φ : Z.GenIso E E'} {j : E' ⟶ E} (hj : φ.inv = Z.genRes.map j) :
    ∃ I : Z.effVert, ofEff I = (φ.div hE hE').cls ∧
      Nonempty (twist (cokernel j) (lbZPow (det E 1) (-1)) ≅ divMod I.1) := by
  let s : (φ.div hE hE').M.Sec :=
    ⟨fun p : Chart E 1 × Chart E' 1 => (p.1.isFrame.basis (inf_le_left : p.1.U ⊓ p.2.U ≤ _)).det
      fun i => j.app _ (resM E' inf_le_right (p.2.e i)), fun p q =>
      Z.resG_injective inf_le_right le_rfl <| by
        change resG _ _ (resG _ _ _) = resG _ _ (_ * resG _ _ _)
        rw [map_mul, resG_resG, resG_resG]
        exact (GenIso.eqn_div_of_hom hE hE' hj p.1 p.2 (inf_le_inf_left _ inf_le_left)
          le_rfl).symm.trans (((φ.div hE hE').eqn_rel p q _ _ _).trans (congrArg _
            (GenIso.eqn_div_of_hom hE hE' hj q.1 q.2 (inf_le_inf_left _ inf_le_right) le_rfl)))⟩
  have h : (φ.div hE hE').Extends 1 s := VertDiv.extends_one (LB.sec_ext fun p =>
    (GenIso.eqn_div_of_hom hE hE' hj p.1 p.2 le_rfl le_rfl).symm.trans (resG_self _ _))
  refine ⟨h.eff one_ne_zero, h.cls_eq_ofEff.symm, ?_⟩
  have hN := hE.isLB_det
  have hM := Twist.isLB_lbZPow hN (-1)
  obtain ⟨e₁⟩ := nonempty_twist_twist_iso_of_cls_eq (structureModule Z.X) hN hM (LB.isLB_triv _)
    (by rw [cls_lbZPow hN, neg_one_zsmul, add_neg_cancel]; rfl)
  let e : twist E (lbZPow (det E 1) (-1)) ≅ structureModule Z.X :=
    (twistFunctor _).mapIso (hE.isoDet ≪≫ (Twist.unitTwistIso _).symm) ≪≫ e₁ ≪≫
      (Twist.trivIso _).symm
  have := Twist.preservesFiniteColimits_twistFunctor hM
  have := hE'.isQuasicoherent
  have := Twist.isQuasicoherent_twist (F := E') hM
  have H : IsMulBy (Twist.map (lbZPow (det E 1) (-1)) j ≫ e.hom)
      (EffCartierData.ofSec (φ.div hE hE').isLB s (h.isRegularSec one_ne_zero)).canonical := by
    rintro ⟨c, c'⟩ V hV
    have h₁ : V ≤ c.U := hV.trans inf_le_left
    have h₂ : V ≤ c'.U := hV.trans inf_le_right
    let u : Γ(E', V) ≃ₗ[Γ(Z.X, V)] Γ(E, V) :=
      (c'.isFrame.basis h₂).equiv (c.isFrame.basis h₁) (Equiv.refl _)
    have hu (t : Γ(E', V)) : j.app V t = resG Z.X hV (s.f (c, c')) • u t := by
      have : appLinear j V = resG Z.X hV (s.f (c, c')) • u.toLinearMap :=
        (c'.isFrame.basis h₂).ext fun i => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          have e₂ : resG Z.X hV (s.f (c, c')) =
              (c.isFrame.basis h₁).repr (j.app V (c'.isFrame.basis h₂ 0)) 0 := by
            refine (c.isFrame.resG_det _ hV _).trans ?_
            rw [Module.Basis.det_apply, Matrix.det_fin_one, Module.Basis.toMatrix_apply,
              VB.IsFrame.basis_apply]
            refine congrArg (fun t => (c.isFrame.basis h₁).repr t 0) ?_
            exact (app_resM j hV _).symm.trans (congrArg (j.app V) (resM_resM _ _ _))
          rw [e₂, LinearMap.smul_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
            Equiv.refl_apply, appLinear_apply]
          conv_lhs => rw [← (c.isFrame.basis h₁).sum_repr (j.app V _), Fin.sum_univ_one]
      exact LinearMap.congr_fun this t
    refine ⟨Twist.zchartEquiv hN (-1) c h₁ ≪≫ₗ u ≪≫ₗ (Twist.zchartEquiv hN (-1) c h₁).symm ≪≫ₗ
      LinearEquiv.ofBijective (appLinear e.hom V)
        (ConcreteCategory.bijective_of_isIso (e.hom.app V)), fun t => ?_⟩
    have e₃ : (Twist.map (lbZPow (det E 1) (-1)) j).app V t = resG Z.X hV (s.f (c, c')) •
        (Twist.zchartEquiv hN (-1) c h₁).symm (u (Twist.zchartEquiv hN (-1) c h₁ t)) := by
      refine (Twist.zchartEquiv hN (-1) c h₁).injective ?_
      rw [map_smul, LinearEquiv.apply_symm_apply, ← hu]
      exact Twist.chartEquiv_map_app hM _ _ _ t
    change e.hom.app V ((Twist.map (lbZPow (det E 1) (-1)) j).app V t) = _
    rw [e₃]
    exact map_smul (appLinear e.hom V) _ _
  obtain ⟨k⟩ := nonempty_cokernel_iso _ H
  exact ⟨PreservesCokernel.iso (twistFunctor _) j ≪≫ (cokernelCompIsIso _ e.hom).symm ≪≫ k⟩
end GlobalTheory.FlagRankTwoStar
