-- Prove2me | solution 1 for GlobalTheory.TopFlip.StdSnd.std_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:42:04.77148+00:00
-- url     : https://prove2.me/submissions/9305b06d-7b85-425d-84ea-334174a1f7d4

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteThetaLiftLocalVector
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DependenceFixed
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_70.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondMemberEqProdLocalGridBases
import Theorems.hex_10.hex_26.Thm_GlobalTheory_TopFlip_StdSnd_cpt_idemSum
import Theorems.hex_d4.hex_21.Thm_GlobalTheory_TopFlip_StdSnd_unitChar_eq_prod
import Theorems.hex_f5.hex_78.Thm_GlobalTheory_TopFlip_StdSnd_v_det_of_isUnitDet
import Theorems.hex_a5.hex_5f.Thm_GlobalTheory_TopFlip_StdSnd_mem_cball_pow
import Theorems.hex_d0.hex_bd.Thm_GlobalTheory_TopFlip_StdSnd_mem_integer_iff
import Theorems.hex_e0.hex_a2.Thm_GlobalTheory_TopFlip_StdSnd_inId_prod_iff
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_83.hex_d1.Thm_Formalism_L2_Th1_E_AnaSys_prod_mem
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f2.hex_bb.Thm_Formalism_TwoAdicCyclotomicDecomposition_TwoAdicValuation_vEq
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_23.hex_1c.Thm_GlobalTheory_FinPl_SplitPoint_mem_integer_iff
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_SplitLinear_Law_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_fd.hex_a2.Thm_GlobalTheory_StdFrames_mem_OA_iff
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_92.hex_9c.Thm_P2M_GlobalTheory_FunObj_Comparison__cpt_idemSum_449d7de10902
import Theorems.hex_6e.hex_5b.Thm_P2M_GlobalTheory_FunObj_Comparison__vEq_f8872232cb40
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_7a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_zero
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.StdSnd
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (unitChar IsUnitDet InId rightBlock dualCoord stdSnd)
open GlobalTheory.StdPairCone (stdB blk₁ blk₂ IsGLO)
open GlobalTheory.LFun (locChar locIdele)
open GlobalTheory.FunObj.Comparison₂ (vEq)
variable {D : D7}
open Classical
namespace GlobalTheory.TopFlip.StdSnd
theorem _root_.solution (ν : (AE D)ˣ →* Circle) {e : AE D} {S : Finset (Pl D.host.E)} (he : IsIdemSum e S)
    (c : Pl D.host.E → ℕ) {a a' : ℕ} (Y : Matrix (Fin a') (Fin (a + a')) (EAf D)) (hY : ∀ i j, toEAf D e * Y i j = Y i j) :
    (if IsIntM Y ∧ ∀ i j, j.1 < a → InId (∏ w ∈ S, w.asIdeal ^ c w) (Y i j) then unitChar ν e (rightBlock a Y) else 0) =
      ∏ w ∈ S, stdB (locChar ν w) (unifAt (D := D) w) (c w) a a' (Y.map (cpt (D := D) w)) := by
  have hb : ∀ i j, rightBlock a Y i j = Y i (Fin.natAdd a j) := fun i j => dif_pos (Fin.natAdd a j).2
  have hdet : ∀ w, (blk₂ (Y.map (cpt (D := D) w))).det = cpt (D := D) w (rightBlock a Y).det := fun w => by
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, hb]
    rfl
  by_cases H : ∀ w ∈ S, (blk₂ (Y.map (cpt (D := D) w))).det ≠ 0 ∧ IsGLO (blk₂ (Y.map (cpt (D := D) w))) ∧
      ∀ i j, blk₁ (Y.map (cpt (D := D) w)) i j ∈ cball (unifAt (D := D) w ^ c w)
  · have hint : IsIntM Y := fun i j => (mem_OA_iff _).2 fun Q => by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      by_cases hQ : Q ∈ S
      · refine Fin.addCases (motive := fun j => Valued.v (cpt (D := D) Q (Y i j)) ≤ 1) (fun j => ?_) (fun j => ?_) j
        · refine ((mem_cball_pow Q _ _).1 ((H Q hQ).2.2 i j)).trans ?_
          rw [← WithZero.exp_zero, WithZero.exp_le_exp]
          omega
        · exact (mem_integer_iff Q _).1 ((H Q hQ).2.1.1 i j)
      · rw [← hY, RingHom.map_mul, (cpt_idemSum he Q).2 hQ, zero_mul, Valuation.map_zero]
        exact zero_le_one
    rw [if_pos ⟨hint, fun i j hj => (inId_prod_iff S c (hint i j)).2 fun w hw =>
      (mem_cball_pow w _ _).1 ((H w hw).2.2 i ⟨j.1, hj⟩)⟩,
      unitChar_eq_prod ν he _ (fun w => Units.mk0 _ (H w.1 w.2).1) (fun w => hdet w.1)
        (fun w => (vEq w.1).eq_one_iff_eq_one.1 (H w.1 w.2).2.1.2), ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun w _ => ?_
    unfold stdB
    rw [dif_pos (H w.1 w.2)]
  · obtain ⟨w, hw⟩ := not_forall.1 H
    obtain ⟨hw, hn⟩ := Classical.not_imp.1 hw
    rw [Finset.prod_eq_zero (f := fun w => stdB (locChar ν w) (unifAt (D := D) w) (c w) a a' (Y.map (cpt (D := D) w))) hw
      (by unfold stdB; exact dif_neg hn)]
    split_ifs with hc
    · unfold unitChar
      refine dif_neg fun ⟨x, hx⟩ => hn ?_
      have hi : ∀ i j, blk₂ (Y.map (cpt (D := D) w)) i j ∈ (ValuativeRel.valuation (Kw (D := D) w)).integer := fun i j =>
        (mem_integer_iff w _).2 ((mem_OA_iff _).1 (hc.1 i _) w)
      have hd : (blk₂ (Y.map (cpt (D := D) w))).det ∈ (ValuativeRel.valuation (Kw (D := D) w)).integer := by
        rw [Matrix.det_apply']
        exact Subring.sum_mem _ fun σ _ => mul_mem (intCast_mem _ _) (Subring.prod_mem _ fun i _ => hi _ _)
      have h1 : Valued.v (blk₂ (Y.map (cpt (D := D) w))).det = 1 := by
        rw [mem_integer_iff, hdet] at hd
        rw [hdet]
        exact v_det_of_isUnitDet he hx hw hd
      refine ⟨fun h0 => ?_, ⟨hi, (vEq w).eq_one_iff_eq_one.2 h1⟩, fun i j => (mem_cball_pow w _ _).2 ?_⟩
      · rw [h0, Valuation.map_zero] at h1
        exact zero_ne_one h1
      · exact (inId_prod_iff S c (hc.1 i _)).1 (hc.2 i (Fin.castAdd a' j) j.2) w hw
    · rfl
end GlobalTheory.TopFlip.StdSnd
