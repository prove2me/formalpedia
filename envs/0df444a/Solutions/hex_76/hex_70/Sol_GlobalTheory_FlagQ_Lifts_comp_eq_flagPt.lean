-- Prove2me | solution 1 for GlobalTheory.FlagQ.Lifts.comp_eq_flagPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:42:10.865739+00:00
-- url     : https://prove2.me/submissions/cca22456-c7f7-4f2b-b8f2-3ae8aea399a3

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHom
import Theorems.hex_b3.hex_71.Thm_GlobalTheory_FlagQ_Lifts_flagPt_eq_iff_par
import Theorems.hex_49.hex_29.Thm_GlobalTheory_FlagQ_Lifts_spMap_algebraMap_fromSpecStalk
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_43.hex_a2.Thm_GlobalTheory_FlagBundle_mem_O_ratOf
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_FlagBundle_spMap_stalkClosedPointTo
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_FlagBundle_val_ratOf
import Theorems.hex_63.hex_57.Thm_GlobalTheory_FlagQ_flagPt_genMat
import Theorems.hex_38.hex_43.Thm_GlobalTheory_FlagZ_exists_eq_flagPt_of_isLocalRing
import Theorems.hex_9f.hex_72.Thm_GlobalTheory_FlagZ_flagPt_eq_iff_below
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_c1.hex_76.Thm_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_det_ne
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagZ GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FlagQ GlobalTheory.FlagQ.Lifts
variable {ι : Type} [Fintype ι] {N : ℕ}
variable {Y : Var ℚ}
namespace GlobalTheory.FlagQ.Lifts
theorem _root_.solution (j : Y.X ⟶ Fl ι N) {K : Type} [Field K] (p : Sp K ⟶ Y.X) {A : Mat (fun _ : ι => N) Y.Fn}
    (hA : IsFrame j (p (IsLocalRing.closedPoint K)) A) (G : ι → GL (Fin N) K)
    (hG : ∀ τ, (G τ).1 = (A.map ((ratOf Y).val p) τ).transpose) :
    p ≫ j = flagPt Prod.fst Prod.snd G := by
  have hp := spMap_stalkClosedPointTo p
  generalize (Scheme.stalkClosedPointTo (R := .of K) p).hom = ψ at hp
  generalize p (IsLocalRing.closedPoint K) = y at hA ψ hp
  subst hp
  let θ := algebraMap (Y.X.presheaf.stalk y) Y.X.functionField
  have hθ : Function.Injective θ := IsFractionRing.injective _ _
  have hs (x : Y.Fn) (hx : x ∈ (ratOf Y).O y) : ∃ a, θ a = x := mem_O_ratOf.1 hx
  choose a ha using fun τ i k => hs _ ((hA.1 τ).1 i k)
  have ea (τ : ι) : (Matrix.of (a τ)).map θ = A τ := by
    ext i k
    exact ha τ i k
  have hu (τ : ι) : IsUnit (Matrix.of (a τ)).transpose.det := by
    obtain ⟨b, hb⟩ := hs _ (hA.1 τ).2.2.1
    refine IsUnit.of_mul_eq_one b (hθ ?_)
    rw [Matrix.det_transpose, map_mul, map_one, hb, RingHom.map_det, RingHom.mapMatrix_apply, ea]
    exact mul_inv_cancel₀ (hA.1.det_ne τ)
  let g : ι → GL (Fin N) (Y.X.presheaf.stalk y) := fun τ => Matrix.GeneralLinearGroup.mk'' _ (hu τ)
  have hl : IsLocalRing (Y.X.presheaf.stalk y) := inferInstance
  obtain ⟨g', hg'⟩ := @exists_eq_flagPt_of_isLocalRing ι (ι × Fin (N + 1)) _ _ N Prod.fst Prod.snd
    (Y.X.presheaf.stalk y) _ hl (Y.X.fromSpecStalk y ≫ j)
  have h₁ : flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd (fun τ => Matrix.GeneralLinearGroup.map θ (g' τ)) =
      flagPt Prod.fst Prod.snd (genMat j) := by
    rw [← spMap_flagPt, ← hg', ← Category.assoc, spMap_algebraMap_fromSpecStalk]
    exact flagPt_genMat j
  have h₂ : flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd (genMat j) =
      flagPt Prod.fst Prod.snd (fun τ => Matrix.GeneralLinearGroup.map θ (g τ)) := by
    refine (flagPt_eq_iff_par _ _ (genFrame j) A (fun τ => rfl) fun τ => ?_).2 hA.2
    ext i k
    exact ha τ k i
  have h₃ : flagPt (Prod.fst : ι × Fin (N + 1) → ι) Prod.snd g' = flagPt Prod.fst Prod.snd g := by
    rw [flagPt_eq_iff_below]
    intro τ i k hik
    have := (flagPt_eq_iff_below _ _ _ _ _ _ _ _).1 (h₁.trans h₂) τ i k hik
    rw [← map_inv, ← map_mul, Matrix.GeneralLinearGroup.map_apply] at this
    exact hθ (this.trans (map_zero θ).symm)
  rw [Category.assoc]
  refine (congrArg (spMap ψ ≫ ·) (hg'.trans h₃)).trans ?_
  rw [spMap_flagPt]
  congr 1
  funext τ
  ext i k
  rw [Matrix.GeneralLinearGroup.map_apply, hG]
  change ψ (a τ k i) = (ratOf Y).val _ (A τ k i)
  rw [← ha]
  exact (val_ratOf ψ (a τ k i)).symm
end GlobalTheory.FlagQ.Lifts
