-- Prove2me | solution 1 for GlobalTheory.SymmetricJacobianSignature.idxRatio_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:50.992922+00:00
-- url     : https://prove2.me/submissions/2b393e02-a5e9-4839-88db-66f08226c9e5

import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowGrpEq
import Definitions.hex_53.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationAtEveryPlace
import Definitions.hex_9f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowPeriodGroupsSplitRealFiniteLargeDepth
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestMemLatticeStabilizerOfLocalMatrices
import Definitions.hex_52.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFinitePointsOfHasLocalLatticeMatrices
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
import Definitions.hex_e8.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiMeasureUnitriangularCoordinates
import Definitions.hex_6c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseUnipotentVolumeConjDiagonalUnitsGLMul
import Definitions.hex_12.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MeasureEqRelIndexMul
import Definitions.hex_cc.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CellVolumeMulCoef
import Theorems.hex_22.hex_e8.Thm_GlobalTheory_SymmetricJacobianSignature_rowN_local
import Theorems.hex_a0.hex_e8.Thm_GlobalTheory_SymmetricJacobianSignature_mem_suppGrp
import Theorems.hex_c1.hex_d8.Thm_GlobalTheory_SymmetricJacobianSignature_idem_unique
import Theorems.hex_a8.hex_d1.Thm_GlobalTheory_SymmetricJacobianSignature_idxRatio_eq_prod
import Theorems.hex_58.hex_24.Thm_GlobalTheory_SymmetricJacobianSignature_frameGL_mem_KO
import Theorems.hex_99.hex_ab.Thm_GlobalTheory_SymmetricJacobianSignature_frameGL_diagGL
import Theorems.hex_c5.hex_a2.Thm_GlobalTheory_SymmetricJacobianSignature_diagGL_sign_mem_KO
import Theorems.hex_33.hex_0e.Thm_GlobalTheory_SymmetricJacobianSignature_diag_normalises
import Theorems.hex_29.hex_b6.Thm_GlobalTheory_SymmetricJacobianSignature_givenLevel_eq
import Theorems.hex_88.hex_23.Thm_GlobalTheory_SymmetricJacobianSignature_conjLevel_eq
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_01.hex_ad.Thm_GlobalTheory_FunObj_invVol_eq_idxRatio
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_b9.hex_dc.Thm_GlobalTheory_RowCover_mem_GfC_of_hasLoc
import Theorems.hex_46.hex_f0.Thm_GlobalTheory_RowRep_exists_hasLoc
import Theorems.hex_aa.hex_74.Thm_GlobalTheory_RowRep_idx_le
import Theorems.hex_a4.hex_64.Thm_GlobalTheory_RowRep_locAt_inf
import Theorems.hex_53.hex_50.Thm_GlobalTheory_RowRep_locAt_lat
import Theorems.hex_77.hex_03.Thm_GlobalTheory_RowRep_locAt_tilt
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped NNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.SymmetricJacobianSignature
open GlobalTheory.RootEx GlobalTheory.RowRep GlobalTheory.LocGrp GlobalTheory.SplitWeil GlobalTheory.SplitFlip
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
set_option maxHeartbeats 1600000
namespace GlobalTheory.SymmetricJacobianSignature
theorem _root_.solution {μ₀ : T} (hL : L.Is μ₀) (S : GridChoice W U) {t : T} (ht : t ∈ U) {j : ℕ} (hi : j ∈ idx D)
    (hj : j ≤ D.R.m) (hj' : j < D.R.m)
    (hlat : ∀ x g, HasLoc t S.B hj x g → (∀ w, g w ∈ givenLevel G t w.1 (D.R.m, j)) → x ∈ latGrp G j)
    (s : ℤˣ) (β : CosFam G t) {δ b r : GA D (G.V (.grid D.R.m j))} (hδ : IsTilt G j δ) (hb : IsFinOf δ b)
    (hr : HasLoc t S.B hj r fun w => sgnAt G t s w.1 j * (repsAt G t w.1).elt (β w) (D.R.m, j)) :
    idxRatio ((cj (latGrp G j) b).comap ((GfC _).subtype.comp ((GlobalTheory.CellMass.rowN G j).subgroupOf (GfC _)).subtype))
      ((cj (latGrp G j) (b * r)).comap ((GfC _).subtype.comp ((GlobalTheory.CellMass.rowN G j).subgroupOf (GfC _)).subtype)) =
      ∏ w : locPl G t, invVol (conjLevel one_le_sLen (givenLevel G t w) ((repsAt G t w).elt (β w)) (j := j) hj') := by
  have hm := idx_le hi
  obtain ⟨e, he, hre, hr⟩ := hr
  obtain ⟨n1, n2⟩ := rowN_local S ht hi hj hj'
  have hloc : ∀ y ∈ suppGrp e (G.V (.grid D.R.m j)), HasLoc t S.B hj y fun w => locAt S.B t w.1 j hj y :=
    fun y hy => ⟨e, he, mem_suppGrp.1 hy, fun _ => rfl⟩
  have hO : ∀ (w : Pl D.host.E) y, frHom S.B t w hj hj' y ∈ KO (Kw w) _ ↔
      locAt S.B t w j hj y ∈ givenLevel G t w (D.R.m, j) := fun w y => by
    rw [givenLevel_eq G t w hm.1 hj]
    exact frameGL_mem_KO _ _
  refine (idxRatio_eq_prod (ι := locPl G t) _ (fun w => frHom S.B t w.1 hj hj') (latGrp G j) (suppGrp e _)
    (fun w => symN (Kw w.1) _ _) (fun w => KO (Kw w.1) _) (fun k hk w => (hO _ _).2 (locAt_lat S.B t w.1 hm.1 hj hk))
    (fun y hy h => hlat y _ (hloc y hy) fun w => (hO _ _).1 (h w)) (fun x w => n1 _ x.2 _ w.2)
    (fun y hy h => ⟨⟨⟨y, GlobalTheory.RowCover.mem_GfC_of_hasLoc t S.B hj y _ (hloc y hy)⟩,
      n2 e he y (mem_suppGrp.1 hy) fun w hw => h ⟨w, hw⟩⟩, rfl⟩) (fun g => ?_) b r (mem_suppGrp.2 hre)
    (fun w => toFrame (G := locGrid G t w.1) one_le_sLen hj' (sgnAt G t s w.1 j))
    (fun w => toFrame (G := locGrid G t w.1) one_le_sLen hj' ((repsAt G t w.1).elt (β w) (D.R.m, j)))
    (fun w => (frameGL_mem_KO _ _).2 (diagGL_sign_mem_KO _ s)) (fun w => ?_) (fun w y => ?_)).trans ?_
  · obtain ⟨y, e', he', hy, h⟩ := exists_hasLoc hL S.B t hj fun w =>
      (toFrame (G := locGrid G t w.1) one_le_sLen hj').symm (g w)
    obtain rfl := idem_unique he he'
    exact ⟨y, mem_suppGrp.2 hy, fun w => (congrArg (toFrame (G := locGrid G t w.1) one_le_sLen hj') (h w)).trans
      (MulEquiv.apply_symm_apply _ _)⟩
  · exact (congrArg (toFrame (G := locGrid G t w.1) one_le_sLen hj') (hr w)).trans (map_mul _ _ _)
  · obtain ⟨-, a, ha, e⟩ := hb
    obtain ⟨f, hf⟩ := locAt_tilt S ht w.2 hj hj' hδ
    have e1 : locAt S.B t w.1 j hj δ = locAt S.B t w.1 j hj b := by
      rw [← e, map_mul, locAt_inf S.B t w.1 j hj ha, one_mul]
    rw [e1] at hf
    obtain ⟨f', hf'⟩ : ∃ f', (toFrame (G := locGrid G t w.1) one_le_sLen hj' (sgnAt G t s w.1 j)).val = diagonal f' :=
      frameGL_diagGL _ _
    refine diag_normalises (f := fun i => f i * f' i) ?_ y
    rw [Units.val_mul, hf', ← diagonal_mul_diagonal, ← hf]
    rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [invVol_eq_idxRatio, conjLevel_eq G t w.1 hm.1 hj']
end GlobalTheory.SymmetricJacobianSignature
