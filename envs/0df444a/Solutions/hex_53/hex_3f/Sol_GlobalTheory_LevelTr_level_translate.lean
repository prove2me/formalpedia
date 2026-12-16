-- Prove2me | solution 1 for GlobalTheory.LevelTr.level_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:03:31.381984+00:00
-- url     : https://prove2.me/submissions/8a00706a-2ddd-401e-8d1f-8efe18b8081e

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_4f.hex_1c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatLevel
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_09.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergTranslateFixesThetaDeepLevel
import Theorems.hex_0a.hex_4b.Thm_GlobalTheory_LevelTr_exists_nat_IhE
import Theorems.hex_7d.hex_b0.Thm_GlobalTheory_LevelTr_finQ_actO_sub
import Theorems.hex_2e.hex_d2.Thm_GlobalTheory_LevelTr_infPart_actO_sub
import Theorems.hex_cf.hex_b3.Thm_GlobalTheory_LevelTr_ennreal_volume_ratio_step_cancel
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_95.Thm_Formalism_IndefR_Fin_latO_isCompact
import Theorems.hex_3a.hex_38.Thm_Formalism_IndefR_Fin_latO_nsmul_mem
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e4.hex_56.Thm_GlobalTheory_BotClassDict_finQ_inclR
import Theorems.hex_7f.hex_7e.Thm_GlobalTheory_BotClassDict_toAfE_int_iff
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ce.hex_a8.Thm_P2M_Formalism_IndefR_Fin_exists_nsmul_mem_cpt__c5cfb3725cb8
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelTr
open GlobalTheory.BotClassDict
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
namespace GlobalTheory.LevelTr
theorem _root_.solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) {a d : ℕ} (hS : S.rank = a) (hT : T.rank = d)
  (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (r : D.host.E), Setup ψ θ S T cc δ r →
  ∀ (x : Formalism.MainNotions.StandardLatticesGL3.GA D a) (y : Formalism.MainNotions.StandardLatticesGL3.GA D d) (g : GA D S) (h : GA D T), IsFinPt S g x → IsFinPt T h y →
  ∀ F : WO S T → ℂ, IsThetaFunO ψ S T F → ∀ z : Matrix (Fin d) (Fin a) D.host.E,
  ∃ n : ℕ, 0 < n ∧ ∀ z', Formalism.MainNotions.StandardLatticesGL3.CloseTo D cc n (x : GL (Fin a) (Formalism.MainNotions.StandardLatticesGL3.AE D)) (y : GL (Fin d) (Formalism.MainNotions.StandardLatticesGL3.AE D)) z z' →
    heisO ψ S T (actO S T g h (finPt hS hT r z) - finPt hS hT r z') F = F := by
  intro D ψ θ S T a d hS hT cc δ r hset x y g h hg hh F hF z
  subst hS
  subst hT
  obtain ⟨U, hUo, hU⟩ := hF.level
  have sdS := GlobalTheory.PlaceModel.isSelfDualC_latFrame S
  have sdT := GlobalTheory.PlaceModel.isSelfDualC_latFrame T
  obtain ⟨m, hm, hmU⟩ := Formalism.IndefR.Fin.exists_nsmul_mem_cpt' _
    (Formalism.IndefR.Fin.latO_isCompact S T _ _ sdS sdT) (fun w hw n => AddSubgroup.nsmul_mem _ hw n) U hUo
  obtain ⟨N, hN, hNΛ⟩ := Formalism.IndefR.Fin.latO_nsmul_mem S T _ _ sdS sdT
  obtain ⟨c, hc, hcI⟩ := exists_nat_IhE D cc r
  refine ⟨c * (m * N), by positivity, fun z' hz' => ?_⟩
  have hinf := infPart_actO_sub S T r g h hg.1 hh.1 z z'
  have hfin := finQ_actO_sub S T hset.gS hset.gT r x y g h hg hh z z'
  set u := actO S T g h (finPt rfl rfl r z) - finPt rfl rfl r z' with hu
  have hk0 : ((m * N : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  set Y : WO S T := incA D ((m * N : ℕ) : D.host.E)⁻¹ • u with hY
  have hYinf : ∀ i j, infPart D (Y i j) = 0 := by
    intro i j
    have h1 : infPart D (u i j) = 0 := congrFun (congrFun hinf i) j
    rw [hY, Matrix.smul_apply, smul_eq_mul, map_mul, h1, mul_zero]
  have hYfin : ∀ i j, finPart D (Y i j) ∈ intAE D := by
    intro i j
    rw [GlobalTheory.IdemSupport.mem_intAE_iff]
    have e : finPart D (Y i j) = GlobalTheory.BotFormula.toAfE D (finQ D (Y i j)) := (toAfE_finQ _).symm
    rw [e]
    refine (toAfE_int_iff _).2 ?_
    have hu_ij : finQ D (u i j) = Formalism.MainNotions.StandardLatticesGL3.inc D r⁻¹ * (z'.map (Formalism.MainNotions.StandardLatticesGL3.inc D) -
        ((y : GL (Fin T.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)) : Matrix (Fin T.rank) (Fin T.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)) *
          z.map (Formalism.MainNotions.StandardLatticesGL3.inc D) *
          (((x : GL (Fin S.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D))⁻¹ : GL (Fin S.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D)) :
            Matrix (Fin S.rank) (Fin S.rank) (Formalism.MainNotions.StandardLatticesGL3.AE D))) i j :=
      congrFun (congrFun hfin i) j
    obtain ⟨t, ht, et⟩ := hz' i j
    have hkk' : Formalism.MainNotions.StandardLatticesGL3.inc D ((m * N : ℕ) : D.host.E)⁻¹ * ((m * N : ℕ) : Formalism.MainNotions.StandardLatticesGL3.AE D) = 1 := by
      rw [← map_natCast (Formalism.MainNotions.StandardLatticesGL3.inc D), ← map_mul, inv_mul_cancel₀ hk0, map_one]
    have e2 : finQ D (Y i j) = Formalism.MainNotions.StandardLatticesGL3.inc D ((c : D.host.E) * r⁻¹) * t := by
      rw [hY, Matrix.smul_apply, smul_eq_mul, map_mul, finQ_inclR, hu_ij, et, map_mul, map_natCast]
      rw [Nat.cast_mul c (m * N)]
      exact ennreal_volume_ratio_step_cancel _ _ _ _ _ hkk'
    rw [e2]
    exact hcI t ht
  have h1 := hmU _ (hNΛ Y hYfin hYinf)
  have hkY : m • N • Y = u := by
    refine Matrix.ext fun i j => ?_
    show m • N • Y i j = u i j
    rw [← mul_nsmul', nsmul_eq_mul, hY, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    have hkk : ((m * N : ℕ) : AE D) * incA D ((m * N : ℕ) : D.host.E)⁻¹ = 1 := by
      rw [← map_natCast (incA D), ← map_mul, mul_inv_cancel₀ hk0, map_one]
    rw [hkk, one_mul]
  have hmem : u ∈ U := hkY ▸ h1
  exact hU u hmem hinf
end GlobalTheory.LevelTr
