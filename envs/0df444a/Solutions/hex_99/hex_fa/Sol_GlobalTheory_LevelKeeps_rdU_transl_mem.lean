-- Prove2me | solution 1 for GlobalTheory.LevelKeeps.rdU_transl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:51:11.046282+00:00
-- url     : https://prove2.me/submissions/242caf49-c825-4041-b78f-347ae5526c5c

import Mathlib
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Definitions.hex_60.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReading
import Definitions.hex_95.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostHalfRootAddConjEqOne
import Definitions.hex_3c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelBlock
import Definitions.hex_e2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSecRdUNeZero
import Definitions.hex_01.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecMemIdealLatHat
import Definitions.hex_21.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemCuspFormsOfMultipleRationalIsometryMove
import Definitions.hex_0b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KeepsCuspOfIsUnifAt
import Theorems.hex_75.hex_99.Thm_GlobalTheory_LevelKeeps_exists_carries
import Theorems.hex_d2.hex_48.Thm_GlobalTheory_LevelKeeps_exists_const
import Theorems.hex_7a.hex_5c.Thm_GlobalTheory_LevelKeeps_conj_mem
import Theorems.hex_6d.hex_c2.Thm_Formalism_L2_Herm_ClassTie_nonempty
import Theorems.hex_87.hex_ed.Thm_Formalism_L2_PjFree_holCusp_mem_holSub
import Theorems.hex_92.hex_05.Thm_Formalism_L2_Pj_dom_lact
import Theorems.hex_6c.hex_02.Thm_Formalism_L2_Pj_dom_rmul
import Theorems.hex_87.hex_68.Thm_Formalism_L2_Pj_holCusp_mem_holSub
import Theorems.hex_05.hex_51.Thm_Formalism_L2_Theta_ThetaTied_exists_const
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_AllWt_conj_mem
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c6.hex_8f.Thm_GlobalTheory_ArcConst_exists_const
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_56.hex_68.Thm_GlobalTheory_CMSpreadCompare_exists_const
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_comp
import Theorems.hex_d0.hex_21.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_congr
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_aa.hex_b2.Thm_GlobalTheory_ClsVal_Const_exists_const
import Theorems.hex_14.hex_3f.Thm_GlobalTheory_ClsVal_exists_const
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_33.hex_35.Thm_GlobalTheory_ConstTan_IsJet_const_mul
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_15.hex_67.Thm_GlobalTheory_CuspSecFin_mem_SS_of_mem_holSub
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_Dict_Extend_differentiable_lact
import Theorems.hex_55.hex_7b.Thm_GlobalTheory_Dict_Extend_lact_lact
import Theorems.hex_cf.hex_04.Thm_GlobalTheory_Dict_Extend_lact_rmul
import Theorems.hex_a9.hex_47.Thm_GlobalTheory_Dict_Pull_cast_bchar
import Theorems.hex_c3.hex_09.Thm_GlobalTheory_Dict_Pull_cast_bor
import Theorems.hex_0f.hex_1e.Thm_GlobalTheory_Dict_Pull_cast_diff
import Theorems.hex_3c.hex_4a.Thm_GlobalTheory_Dict_Pull_cast_rmul
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Dict_Pull_conj_mem
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_74.hex_8f.Thm_GlobalTheory_FlatLine_FlatExists_nonempty
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_f5.hex_43.Thm_GlobalTheory_FrameLift_exists_const
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_fc.Thm_GlobalTheory_GeoLevel_exists_const
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_86.hex_41.Thm_GlobalTheory_Ker_ONBasis_mem_dom
import Theorems.hex_12.hex_14.Thm_GlobalTheory_KeyConst_exists_const
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_9a.hex_5f.Thm_GlobalTheory_LevelCusp_IsMatch_mem_dom
import Theorems.hex_6c.hex_01.Thm_GlobalTheory_LevelCusp_mem_SS_of_isMatch
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_64.hex_ec.Thm_GlobalTheory_QkPairing_exists_const
import Theorems.hex_18.hex_e2.Thm_GlobalTheory_QuotCoord_exists_const
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_24.hex_05.Thm_GlobalTheory_RigidLinearisation_exists_const
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_SS_OrdTwist_exists_const
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_b0.hex_36.Thm_GlobalTheory_SS_WeakNeron_nonempty
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_cf.hex_a7.Thm_GlobalTheory_UnitConst_exists_const
import Theorems.hex_65.hex_50.Thm_GlobalTheory_UnitConst_lact_cast_lact
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_WeightGen_exists_const
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_ZH_ParTranslate_exists_carries
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_5e.hex_62.Thm_GlobalTheory_ZM_SFam_nonempty
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_43.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_lact
import Theorems.hex_8b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_lact
import Theorems.hex_b3.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_rmul
import Theorems.hex_5b.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_lact
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.LevelKeeps
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.LevelCusp GlobalTheory.DictMove GlobalTheory.AllWt GlobalTheory.LevDesc
open GlobalTheory.Dict (castFr)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.FormTies (levFull)
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r}
variable {g : ℕ} {e : Fin g ≃ Σ τ : E →+* ℂ, Fin (Dw.mult τ)}
  {F : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) (fun j => relab c σ (e j).1)}
  {ik : U.Comp → Fin F.n} {φ : ∀ k, (F.Di (ik k)).La ≃ₗ[𝓞 E] (U.X k).Λ}
namespace GlobalTheory.LevelKeeps
theorem _root_.solution (hσ : GoodEmb c σ) (hU : IsUnf U) (hpq : 1 ≤ Dw.p + Dw.q) (hA : l.A = 1)
    (hG : ∀ k k', (U.X k).Gm = (U.X k').Gm) (hxi : ∀ k k', (U.X k).ξ0 = (U.X k').ξ0)
    (hΓ : ∀ k γ, IsUStab (U.X k).Gm (U.X k).Λ γ →
      (∀ v ∈ (U.X k).Λ, ∃ u ∈ (U.X k).Λ, γ.1 *ᵥ v = v + l.M • u) → γ ∈ (U.X k).Γ)
    {G : WTZ E} (hw : Even G.2) (hχ : ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (modelWt U G k) γ = 1) (γ : LevelAut Dw l)
    {f : Rul Xo c} (hf : f ∈ secZ Xo c (exZ Dw G)) (hfc : rdU U f ∈ holSub U.X (modelWt U G)) :
    rdU U (transl Xo c γ f) ∈ holSub U.X (modelWt U G) := by
  have hA' : l.A.Coprime l.M := by rw [hA]; exact Nat.coprime_one_left _
  refine holCusp_mem_holSub _ _ fun k => ?_
  obtain ⟨g, e, F, ik, φ, hef, hpt⟩ := hU.2.2.2.2.2
  have hP : HasPeriods φ := fun k x => (hpt k x).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨x₀, hx₀⟩ := (GlobalTheory.frames_isConnected E r (U.X k)).nonempty
  obtain ⟨k', δ, h⟩ := exists_carries hU hP hef hG hxi ⟨x₀, hx₀⟩ (levR_move hpq hA' γ _)
  obtain ⟨z, hz⟩ := exists_const hσ hU hpq hA hP hxi γ h hw hf
  have hQ := GlobalTheory.CuspSecFin.mem_SS_of_mem_holSub _ _ hfc k'
  have hla : ∀ (τ : (U.X k').Ψ) i, modelWt U G k' τ i = modelWt U G k ⟨τ.1, h.mt.mem τ⟩ i := fun τ i => by
    unfold modelWt
    rw [h.mt.p0]
  refine mem_SS_of_isMatch E r _ _ δ h.mt _ _ hla _ _ z ⟨?_, fun x hx b hb => ?_, fun γ' hγ' x hx => ?_⟩ hQ hz
  · exact ((hQ.1.1.1.comp ((GlobalTheory.Dict.Extend.differentiable_lact δ).comp
      (GlobalTheory.Dict.Pull.cast_diff h.mt.psi)).differentiableOn fun x hx => h.mt.mem_dom hx).const_mul z).congr hz
  · rw [hz _ (AR.Up.OntoS.dom_rmul _ hx hb), hz x hx, GlobalTheory.Dict.Pull.cast_rmul, GlobalTheory.Dict.Extend.lact_rmul,
      hQ.1.1.2.1 _ (h.mt.mem_dom hx) _ (GlobalTheory.Dict.Pull.cast_bor h.mt.psi hb), GlobalTheory.Dict.Pull.cast_bchar h.mt.psi hla,
      mul_left_comm]
  · have hc := conj_mem hσ hU (hU.1 ▸ hpq) hA hΓ h.mt hγ'
    have e1 := hQ.1.1.2.2 _ hc _ (h.mt.mem_dom hx)
    rw [hχ _ _ hc, one_mul, GlobalTheory.Dict.Extend.lact_lact, inv_mul_cancel_right] at e1
    have e2 : lact δ (castFr h.mt.psi (lact γ' x)) = lact (δ * γ') (castFr h.mt.psi x) :=
      GlobalTheory.UnitConst.lact_cast_lact rfl h.mt.psi γ' δ x
    rw [hz _ (AR.Up.OntoS.dom_lact _ hγ' hx), hz x hx, hχ _ _ hγ', one_mul, e2, e1]
end GlobalTheory.LevelKeeps
