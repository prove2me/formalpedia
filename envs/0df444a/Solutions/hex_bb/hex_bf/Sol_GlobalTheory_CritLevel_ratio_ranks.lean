-- Prove2me | solution 1 for GlobalTheory.CritLevel.ratio_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:55.021248+00:00
-- url     : https://prove2.me/submissions/4ed827c8-bbd5-471f-b0e1-6ba548d4083a

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Definitions.hex_07.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPlacesOverTypePrimesSplit
import Definitions.hex_67.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIndicesColumnRowLevelsExact
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Definitions.hex_03.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdSubEqProdFactorial
import Definitions.hex_ce.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowHCParameterIsHCParamAndFormalDegreePos
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiscreteSeriesFormalDegreeProduct
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_4f.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsWordLetters
import Theorems.hex_89.hex_ed.Thm_GlobalTheory_CritLevel_m_eq
import Theorems.hex_d4.hex_94.Thm_GlobalTheory_CritLevel_sfac_cast
import Theorems.hex_03.hex_34.Thm_GlobalTheory_CritLevel_vand_pos
import Theorems.hex_15.hex_d3.Thm_GlobalTheory_CritLevel_isHCParam_uS
import Theorems.hex_8a.hex_5b.Thm_GlobalTheory_CritLevel_tcrit_eq
import Theorems.hex_68.hex_df.Thm_GlobalTheory_CritLevel_gaG_eq
import Theorems.hex_80.hex_68.Thm_GlobalTheory_CritLevel_idxRows_eq
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_fe.hex_62.Thm_Formalism_FourierDecayAlt_Final_sz_eaSize
import Theorems.hex_79.hex_19.Thm_Formalism_FourierDecayAlt_Final_sz_propA
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_cf.hex_44.Thm_Formalism_FourierDecayAlt_P_Sz4_vand_pos
import Theorems.hex_0c.hex_3a.Thm_Formalism_FourierDecayAlt_P_Sz9_vand_pos
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_5d.Thm_Formalism_MainNotions_Lnk_card_Tau
import Theorems.hex_9e.hex_f9.Thm_Formalism_MainNotions_StandardLattice_lVal_pos
import Theorems.hex_7e.hex_ab.Thm_Formalism_MainNotions_StandardLattice_massIdentity_holds
import Theorems.hex_2d.hex_d7.Thm_Formalism_MainNotions_StandardLattice_mass_ratio_eq
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_a4.hex_3a.Thm_GlobalTheory_Mass_StdMass_main
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.CritLevel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CritLevel
theorem _root_.solution (D : D7) (hM : UnitaryVolumeMass.stMassRatio D) (hR : LocalBesselAndTopKernel.FamilyMidVolume D) (hv : 0 < D.host.v)
    (hg0 : 4 ≤ D.host.g 0) (hg1 : 4 ≤ D.host.g 1) : UnitaryVolumeMass.cTvA D := by
  intro u
  have hk := D.R.m_add_three_le_k
  have hm2 := D.R.two_le_m
  have hm := m_eq D.R
  have hst := GlobalTheory.Mass.StdMass.main D.host.E D.sp.cm.cmUnram
  set S := sizeData D u with hS
  have hf : S.f = D.R.f := D.what₂.card_Tau
  have hSm : S.m = D.R.m := hm.symm
  have hn : S.n = D.R.r := by
    show D.R.k + S.m - 1 = D.R.r
    rw [hSm]; rfl
  have hVu : ∀ τ, 0 < vand (uS D u τ) := fun τ => vand_pos (isHCParam_uS D u τ).1
  have hOk : S.Ok := ⟨show 1 ≤ D.R.k by omega, hv, by rw [hf]; rfl, (D.host.g_prime 0).two_le,
    (D.host.g_prime 1).two_le, (D.mem u).A.T_prime.two_le, (hst D.R.k).2.2.1, hVu⟩
  have hMR : S.MassRatios := by
    intro M h1 _
    have h1' : D.R.k < M := h1
    have h := hM M (by omega) _ _ _ _ _ _ (hst M).1 (hst (M - 1)).1 (hst M).2.1 (hst (M - 1)).2.1
    rw [StandardLattice.mass_ratio_eq] at h
    replace h := (div_eq_iff (hst (M - 1)).2.2.1.ne').1 h
    rw [hf]
    refine h.trans ?_
    unfold StandardLattice.ratioH
    rw [Real.rpow_neg (hOk.hdF ▸ by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rfl
  have hLB : S.LBound := by
    intro M h1 _
    have h1' : D.R.k < M := h1
    rw [hf]
    exact ⟨StandardLattice.lVal_pos D M (by omega), StandardLattice.massIdentity_holds D M (by omega)⟩
  have hCC : S.ColumnCount := by
    have h := (hR _ _ _ (hst D.R.k).1).1 (hst D.R.k).2.1 u
    rw [gaG_eq, ← sfac_cast] at h
    unfold Sz.SizeData.ColumnCount Sz.SizeData.idxCol
    rw [hf]
    exact h
  have hD : S.Dstar = D.what₂.Dstar := by
    have h := (hR _ _ _ (hst D.R.r).1).2 (hst D.R.r).2.1
    rw [idxRows_eq] at h
    unfold Sz.SizeData.Dstar Sz.SizeData.idxRow
    rw [hf, hn]
    exact h.symm
  have hA := Final.sz_propA _ S hOk hMR hCC
  obtain ⟨hE0, hE⟩ := Final.sz_eaSize _ S hOk hLB (show 2 ≤ D.R.k by omega) hg0 hg1
  have hpow : ∀ τ, 0 < S.TcritPow τ ∧ (Tcrit D u τ / Tr D u) ^ D.R.k = S.TcritPow τ / (S.T : ℝ) ^ S.k := by
    intro τ
    have hrd : S.rd = D.host.rdE := by
      show 2 * (D.host.rdE / 2) = _
      ring
    have hVV : S.VV τ = VV D τ := by
      unfold Sz.SizeData.VV VV
      rw [hn, sfac_cast]; rfl
    have hpos : 0 < S.TcritPow τ := by
      have h1 : 0 < S.ka := div_pos Real.pi_pos hv
      have h2 : 0 < S.rd := mul_pos two_pos hv
      have h3 : 0 < S.g := by
        have a : (0 : ℝ) < D.host.g 0 := by exact_mod_cast (D.host.g_prime 0).pos
        have b : (0 : ℝ) < D.host.g 1 := by exact_mod_cast (D.host.g_prime 1).pos
        exact mul_pos a b
      have h4 : 0 < S.VV τ := by
        rw [hVV]; exact mul_pos (D.dsig_pos τ) (prod_pos fun i _ => by positivity)
      have h5 : 0 < S.Vu τ := hVu τ
      unfold Sz.SizeData.TcritPow Sz.TcritPow
      positivity
    refine ⟨hpos, ?_⟩
    have e : Tcrit D u τ = S.TcritPow τ ^ ((1 : ℝ) / (D.R.k : ℝ)) := by
      rw [tcrit_eq D hv]
      unfold Sz.SizeData.TcritPow Sz.Tcrit
      rw [hrd, hVV, hSm]; rfl
    rw [div_pow, e, one_div, Real.rpow_inv_natCast_pow hpos.le (by omega)]
    rfl
  have hP : 0 ≤ ∏ τ, S.TcritPow τ / (S.T : ℝ) ^ S.k :=
    prod_nonneg fun τ _ => div_nonneg (hpow τ).1.le (by positivity)
  have e2 : (2 : ℝ) ^ ((3 : ℝ) - D.R.k) = 8 / 2 ^ S.k := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast]; norm_num; rfl
  rw [prod_congr rfl fun τ _ => (hpow τ).2, e2, ← hD, ← hf]
  change _ ≤ S.Dstar / S.du ∧ S.Dstar / S.du ≤ _
  rw [hA]
  rw [abs_le] at hE
  refine ⟨mul_le_mul_of_nonneg_right ?_ hP, mul_le_mul_of_nonneg_right ?_ hP⟩
  · exact (Real.le_log_iff_exp_le hE0).1 hE.1
  · exact (Real.log_le_iff_le_exp hE0).1 hE.2
end GlobalTheory.CritLevel
