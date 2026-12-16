-- Prove2me | solution 1 for GlobalTheory.Core.Mi.MemMatch.local_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:33:48.964457+00:00
-- url     : https://prove2.me/submissions/ef38725e-a923-4b1c-b365-feb30f4007e2

import Mathlib
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPatOne
import Definitions.hex_99.hex_06.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BesselCompatibility
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Definitions.hex_81.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PinnedLocalGroupsHaveLevelStatement
import Definitions.hex_5c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondModelFinitePartFrameActionMatrixStatement
import Definitions.hex_03.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelSubgroupConjFiniteMovesFrame
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
import Definitions.hex_59.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NLevelHolds
import Definitions.hex_57.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsTransportAdelicCorrection
import Definitions.hex_86.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselColumnFormCentralTranslation
import Definitions.hex_5f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjugateSymmetricUnipotentPatternStatement
import Definitions.hex_ed.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceReductionsConjOfNestedFrameStabilisersStatement
import Definitions.hex_52.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReductionIffPatternStatement
import Definitions.hex_78.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReductionUniqueOfMaximalStatement
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelZeroTypeFrameLocalityStatement
import Definitions.hex_4c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameConjugationDecompositionStatement
import Definitions.hex_b6.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OffTypePinnedLocalGroups
import Theorems.hex_0c.hex_d6.Thm_GlobalTheory_Core_Mi_MemMatch_isLoc_embA
import Theorems.hex_ca.hex_6e.Thm_GlobalTheory_Core_Mi_MemMatch_st_of_levS
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_52.hex_a5.Thm_GlobalTheory_LocGrp_isLoc_mul
import Theorems.hex_08.hex_2a.Thm_GlobalTheory_LocGrp_mem_flagN_of_mem_N
import Theorems.hex_5b.hex_84.Thm_GlobalTheory_LocMod_Witness_exists_isLoc
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_77.hex_c7.Thm_GlobalTheory_T_level_zero_type_frame_locality
import Theorems.hex_94.hex_ef.Thm_GlobalTheory_T_pinned_local_groups_have_level
import Theorems.hex_82.hex_42.Thm_GlobalTheory_T_reduction_unique_of_maximal
import Theorems.hex_99.hex_71.Thm_GlobalTheory_T_type_frame_conjugation_decomposition
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_50.hex_4e.Thm_GlobalTheory_WeilProduct_mem_GfC_of_suppAt
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Mi GlobalTheory.Core.Mi.MemMatch
open GlobalTheory.LocMod
namespace GlobalTheory.Core.Mi.MemMatch
theorem _root_.solution {D : D7} {u : D.what₂.Word} (d : GlobalTheory.SeeSaw.Dat D u)
    (τ : ∀ j h, Matrix (Fin (d.bes j 0 h).L.rank) (Fin d.Lz.rank) D.host.E) (cG) (G : ∀ PP : d.c.Pg, GAt d τ PP.1)
    (hB : d.Base) (hG : PinGBy G cG) (h0 : 0 + 2 * D.R.rS + 2 = D.R.m) (hr : D.R.r ≤ (d.st 0).V.rank) (PP : d.c.Pg)
    (g : GL (Fin D.R.r) (kP PP.1)) (hg : ∃ x, (G PP).Red x g) :
    ∃ n ∈ flagN (d.bes 0 D.R.rS h0).d, ∃ h ∈ GfC (D.sp.X 0), (d.t 0)⁻¹ * n * d.t 0 ∈ d.lev 0 ∧
      (d.t 0)⁻¹ * embA (d.bes 0 D.R.rS h0).d (d.bes 0 D.R.rS h0).o h * d.t 0 ∈ d.lev 0 ∧
      upperLeftBlock hr (redFn (d.st 0).β PP.1 (finE (d.st 0).V
        ((d.t 0)⁻¹ * (n * embA (d.bes 0 D.R.rS h0).d (d.bes 0 D.R.rS h0).o h) * d.t 0))) = g := by
  obtain ⟨x, hx⟩ := hg
  have hc : 0 + ((G PP).s + 1) = (G PP).s + 1 := zero_add _
  have hF := (G PP).bes 0 D.R.rS h0 _ hc
  have hρ : (G PP).S.ρ = D.R.rS := by
    have h1 := hF.1
    have h2 := (G PP).S.odd
    omega
  obtain ⟨a, b, γ, ha, hb, hab⟩ := GlobalTheory.T.type_frame_conjugation_decomposition (G PP).k (G PP).s D.R.k (G PP).S (Fin D.R.t) hc x
  rw [hρ] at ha
  obtain ⟨n, hn⟩ := Witness.exists_isLoc (ofSplit (G PP).q) ((G PP).FY 0 _ hc)
    ((GlobalTheory.StepData.typeFrame (G PP).S.ϖ (GlobalTheory.StepData.stdOrd (Fin D.R.k) (Fin D.R.t) 0 ((G PP).s + 1) hc)).conj
      (GlobalTheory.StepData.reGL (GlobalTheory.StepData.ixZero (Fin D.R.k ⊕ Fin ((G PP).s + 1)) (Fin D.R.t)) a.1))
  obtain ⟨h, hh⟩ := Witness.exists_isLoc (ofSplit (G PP).q) ((G PP).FX 0 (by omega)) γ
  have he := isLoc_embA (ofSplit (G PP).q) (d.B 0 D.R.rS h0) _ _ _ hF hh
  rw [← hb] at he
  have hJ : ∀ y : (G PP).S.P.J,
      (GlobalTheory.StepData.typeFrame (G PP).S.ϖ (GlobalTheory.StepData.stdOrd (Fin D.R.k) (Fin D.R.t) 0 ((G PP).s + 1) hc)).conj
        (GlobalTheory.StepData.reGL (GlobalTheory.StepData.ixZero (Fin D.R.k ⊕ Fin ((G PP).s + 1)) (Fin D.R.t)) y.1) ∈
        (((G PP).S.T (Fin D.R.t)).lev 0 _ hc).J := by
    intro y
    refine GlobalTheory.StepData.Level.mem_map.2 ?_
    rw [MulEquiv.symm_apply_apply]
    change (GlobalTheory.StepData.reGL (GlobalTheory.StepData.ixZero _ _)).symm _ ∈ (G PP).S.P.J
    rw [MulEquiv.symm_apply_apply]
    exact y.2
  have hLev := GlobalTheory.T.pinned_local_groups_have_level D u d τ cG G hB hG PP
  have l1 := hLev 0 _ hc _ _ hn (hJ a)
  have l2 := hLev 0 _ hc _ _ he (hJ b)
  have hm := GlobalTheory.LocGrp.isLoc_mul (ofSplit (G PP).q) hn he
  rw [← map_mul, ← map_mul] at hm
  have l3 := hLev 0 _ hc _ _ hm (hJ (a * b))
  refine ⟨n, GlobalTheory.LocGrp.mem_flagN_of_mem_N (ofSplit (G PP).q) (d.B 0 D.R.rS h0) _ _ _ hF n _ ha hn, h,
    GlobalTheory.WeilProduct.mem_GfC_of_suppAt (G PP).q.split hh.1, l1, l2, ?_⟩
  exact GlobalTheory.T.reduction_unique_of_maximal D u d τ PP.1 (G PP) x (a * b) g _ hx
    (GlobalTheory.T.level_zero_type_frame_locality D u d τ PP.1 (G PP) hr hc (a * b) _ hm (st_of_levS l3).2) hab
end GlobalTheory.Core.Mi.MemMatch
