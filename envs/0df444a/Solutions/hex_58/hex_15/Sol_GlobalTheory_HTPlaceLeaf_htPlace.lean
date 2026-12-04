-- Prove2me | solution 1 for GlobalTheory.HTPlaceLeaf.htPlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:15:53.917953+00:00
-- url     : https://prove2.me/submissions/1a652a2a-803a-4e96-84bf-845d6309f61a

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_9e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightScaling
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalModelModulusPropertiesOnUnits
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Theorems.hex_cc.hex_e7.Thm_GlobalTheory_HTPlaceLeaf_point_ends
import Theorems.hex_a6.hex_c9.Thm_GlobalTheory_HTPlaceLeaf_infinite_places
import Theorems.hex_81.hex_71.Thm_GlobalTheory_HTPlaceLeaf_modK_yP
import Theorems.hex_5c.hex_5c.Thm_GlobalTheory_HTPlaceLeaf_sgnL_sq
import Theorems.hex_0a.hex_72.Thm_GlobalTheory_HTPlaceLeaf_place_eq
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_df.hex_a2.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mul
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_92.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_mul
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_b5.hex_35.Thm_Formalism_HermitianLattices_Ext_L3_HU_pow_mem
import Theorems.hex_79.hex_64.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_39.hex_d3.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_endMin_eq
import Theorems.hex_91.hex_fc.Thm_Formalism_L2_SG_Pf_AtPt_yP_ne
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_45.hex_b8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_mul
import Theorems.hex_95.hex_e6.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_mul
import Theorems.hex_d8.hex_29.Thm_Formalism_MainNotions_KappaEndpoints_NgmInt_mul
import Theorems.hex_46.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_NgmLP_mul
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_KappaEndpoints_NgmLow_mul
import Theorems.hex_2a.hex_72.Thm_Formalism_MainNotions_KappaEndpoints_NgmUP_mul__2a7299
import Theorems.hex_a3.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_NgmUp_mul
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_mul
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_e9.hex_48.Thm_GlobalTheory_ModuleUnits_modK_units
import Theorems.hex_0a.hex_a5.Thm_GlobalTheory_local_height_scaling
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_d4.hex_d4.Thm_P2M_Formalism_MainNotions_BridgeLemma__frPos_mul_46e16208f155
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
  Formalism.L2.SG.RowsConc Formalism.HermitianLatticeCounting.ExpansionTerms ValuativeRel
open GlobalTheory GlobalTheory.HTPlaceLeaf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HTPlaceLeaf
theorem _root_.solution : Formalism.L2.SG.NGHTie.HTPlace := by
  intro Cg cb Cw cT CT C0
  refine ⟨0, 0, fun C' Cl _ _ D large₂ X Y u u' _ Cl' Nu TS cls nml γ Fm hT => ?_⟩
  obtain ⟨w, F00, F'0, F'1, hγ, -, -, -, hZ, hloc, -, hPr, -⟩ := hT
  subst hγ
  obtain ⟨hEnd0, hInj, hEnds⟩ := point_ends w
  have hpl : ∀ p, _ := fun p => place_eq D (Formalism.L2.SG.NGLocModel.zOf Y) p (Fm.FP p) F00 F'0 w hZ (hloc p).1 (hloc p).2.1 _ _
    (hloc p).2.2.1 (hloc p).2.2.2
  have hιu : ∀ p (z : D.host.E), z ≠ 0 → IsUnit ((D.s.atP p).ιE z) := fun p z hz => (Ne.isUnit hz).map _
  have hG : GPt ((Tu D u : ℕ) * (Tu D u' : ℕ)) (toPts w) ≠ 0 := by
    haveI := infinite_places D.host.F
    obtain ⟨p, hp⟩ : ∃ p : PlF D, p ∉ Fm.P := Infinite.exists_notMem_finset Fm.P
    obtain ⟨-, y, -, hy⟩ := (hPr p hp).2.1
    intro h0
    rw [(hpl p).2, h0, map_zero, mul_zero, zero_mul] at hy
    exact zero_ne_one hy
  refine ⟨⟨hG, hEnd0⟩, fun p => ?_⟩
  obtain ⟨hDm, hGv⟩ := hpl p
  obtain ⟨hmul, -, hone⟩ := GlobalTheory.ModuleUnits.modK_units _ ((Formalism.L2.SG.NGLocModel.zOf Y).agree p).1
  have he : Formalism.L2.SG.Pf.AtPt.yP (Formalism.L2.SG.NGLocModel.zOf Y) p ≠ 0 := Formalism.L2.SG.Pf.AtPt.yP_ne _ p
  have hsu : ∀ l, IsUnit ((D.s.atP p).ιE (sgnL D.host.E D.R.rS l)) := fun l =>
    (IsUnit.of_mul_eq_one _ (sgnL_sq D.host.E D.R.rS l)).map _
  have hxu : ∀ k : ℕ, IsUnit (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep
      ((Formalism.L2.SG.Pf.AtPt.yP (Formalism.L2.SG.NGLocModel.zOf Y) p)⁻¹ ^ k)) := fun k =>
    (Ne.isUnit (pow_ne_zero _ (inv_ne_zero he))).map _
  have hGv0 : (Fm.FP p).Gv ≠ 0 := by
    rw [hGv]; exact ((hxu _).mul (hιu p _ hG)).ne_zero
  have hEndsP : (Fm.FP p).ends = Finset.univ.image (endIdx (toPts w)) := by
    have key : ∀ l ∈ Finset.range (D.R.rS + 2), (1 ≤ l ∧ IsUnit ((Fm.FP p).Dm l)) ↔
        (1 ≤ l ∧ leadingPrincipalMinor (ptMat w) l ≠ 0) := by
      intro l hl
      rw [Finset.mem_range] at hl
      constructor
      · rintro ⟨h1, hu⟩
        refine ⟨h1, fun h0 => ?_⟩
        rw [hDm l (by omega), h0, mul_zero, map_zero, mul_zero] at hu
        exact not_isUnit_zero hu
      · rintro ⟨h1, hne⟩
        refine ⟨h1, ?_⟩
        rw [hDm l (by omega), map_mul]
        exact (hxu _).mul ((hsu l).mul (hιu p _ hne))
    rw [← hEnds]
    unfold Formalism.MainNotions.S.LocNG.FPair.ends
    convert Finset.filter_congr key
  obtain ⟨hP1, hP2⟩ := GlobalTheory.local_height_scaling _ ((Formalism.L2.SG.NGLocModel.zOf Y).agree p).1
    (locH (Formalism.L2.SG.NGLocModel.zOf Y) p) D.R.rS (Fm.FP p) hGv0 _ he _
    (fun l => (D.s.atP p).ιE (sgnL D.host.E D.R.rS l * leadingPrincipalMinor (ptMat w) l)) hGv
    (fun l hl => hDm l (by
      rw [hEndsP, Finset.mem_image] at hl
      obtain ⟨a, -, rfl⟩ := hl
      exact (toPts w).1.sizeUpTo_le _))
  refine ⟨hP1, hP2.trans ?_⟩
  have hs1 : ∀ l, ((Formalism.L2.SG.NGLocModel.zOf Y).M p).modK ((D.s.atP p).ιE (sgnL D.host.E D.R.rS l)) = 1 := by
    intro l
    have hO : ((Formalism.L2.SG.NGLocModel.zOf Y).M p).L.O = (D.s.atP p).O :=
      ((Formalism.L2.SG.NGLocModel.zOf Y).agree p).2.2.2.1
    have hm : (D.s.atP p).ιE (sgnL D.host.E D.R.rS l) ∈ ((Formalism.L2.SG.NGLocModel.zOf Y).M p).L.O := by
      unfold sgnL
      rw [map_prod]
      refine Subring.prod_mem _ fun b _ => ?_
      rw [map_pow, map_neg, map_one]
      exact Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _
    refine hone _ hm ⟨_, hm, ?_⟩
    rw [← map_mul, sgnL_sq, map_one]
  rw [modK_yP, hEndsP, Finset.sum_image (fun a _ b _ h => hInj h), Finset.prod_image (fun a _ b _ h => hInj h)]
  congr 3
  funext a
  have h0 := hEnd0 a
  rw [Formalism.L2.SG.NGCut.LeadingMinorIntegrality.endMin_eq] at h0 ⊢
  rw [map_mul, hmul _ _ (hsu _) (hιu p _ h0), hs1, one_mul]
end GlobalTheory.HTPlaceLeaf
