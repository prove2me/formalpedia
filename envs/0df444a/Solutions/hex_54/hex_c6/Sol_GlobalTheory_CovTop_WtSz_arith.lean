-- Prove2me | solution 1 for GlobalTheory.CovTop.WtSz.arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:25:44.404147+00:00
-- url     : https://prove2.me/submissions/90de359b-314c-424b-8173-0b511d9adfd5

import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeanLogLeOfBounds
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_dc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoversOfLifts
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostBoundHolds
import Definitions.hex_03.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundHolds
import Definitions.hex_e9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightParamCoeffSumBound
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a2.hex_4a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HaarCore_pull
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Theta
open GlobalTheory GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.HSApp GlobalTheory.DegVal GlobalTheory.DegCmp
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW latOn latW normOn petOn GoodOn GoodW rankOn degOn rankW)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR latN levDet secRing transl pull KeepsCusp)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.BadCount
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtSz
set_option maxHeartbeats 4000000
namespace GlobalTheory.CovTop.WtSz
theorem _root_.solution (f r L PP b kap T D c : ℝ) (hf : 8 ≤ f) (hr : 1 ≤ r) (hL : 10 ≤ L)
    (hPP : (f * r * L) ^ 12 ≤ PP) (hb : PP ^ 10 ≤ b) (hk : b ≤ PP * kap) (hT1 : 1 ≤ T) (hD0 : 0 ≤ D) (hDT : D ≤ T)
    (hTup : T ≤ PP ^ 2 * (f * r ^ 2) ^ 2 * r + 1) (hc0 : 0 ≤ c) (hc : c ≤ 22 * f ^ 2 * r ^ 4) :
    2 * r * ((2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) + f * r) ≤ (f * r * L) ^ 2 * (kap / T + 1) ∧
    2 * r * ((2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) + f * r) + f * (2 * r * r * (T + D)) ≤
      (f * r * L) ^ 2 * (kap / T + 1) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = f * r * L := ⟨_, rfl⟩
  rw [← hZ] at hPP ⊢
  have hfr : 8 ≤ f * r := by nlinarith
  have hZ80 : 80 ≤ Z := by rw [hZ]; nlinarith
  have hZ1 : 1 ≤ Z := by linarith
  have hfZ : f ≤ Z := by rw [hZ]; nlinarith
  have hrZ : r ≤ Z := by rw [hZ]; nlinarith
  have hfrZ : f * r ≤ Z := by rw [hZ]; nlinarith
  have hZpow : ∀ n m : ℕ, n ≤ m → Z ^ n ≤ Z ^ m := fun n m h => pow_le_pow_right₀ hZ1 h
  have hPP1 : 1 ≤ PP := le_trans (one_le_pow₀ hZ1) hPP
  have hPPZ : Z ^ 12 ≤ PP := hPP

  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hkap9 : PP ^ 9 ≤ kap := by
    have : PP * PP ^ 9 ≤ PP * kap := by nlinarith [pow_succ' PP 9]
    exact le_of_mul_le_mul_left this (by linarith)
  have hPPpow : ∀ n m : ℕ, n ≤ m → PP ^ n ≤ PP ^ m := fun n m h => pow_le_pow_right₀ hPP1 h

  have hB : f * r * (c + 2 * r + 2) ≤ kap := by
    have h1 : f * r * (c + 2 * r + 2) ≤ f * r * (26 * f ^ 2 * r ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 2 * r + 2 ≤ 4 * f ^ 2 * r ^ 4 := by
        have : r ≤ r ^ 4 := by nlinarith [pow_le_pow_right₀ hr (show 1 ≤ 4 by norm_num), pow_one r]
        have : 1 ≤ f ^ 2 := by nlinarith
        have : r ^ 4 ≤ f ^ 2 * r ^ 4 := by nlinarith [pow_pos (by linarith : (0:ℝ) < r) 4]
        nlinarith [pow_pos (by linarith : (0:ℝ) < r) 4]
      linarith
    have h2 : f * r * (26 * f ^ 2 * r ^ 4) ≤ 26 * Z ^ 5 := by
      have : f * r * (f ^ 2 * r ^ 4) ≤ Z ^ 5 := by
        have e : f * r * (f ^ 2 * r ^ 4) = (f * r) ^ 3 * r ^ 2 := by ring
        rw [e]
        calc (f * r) ^ 3 * r ^ 2 ≤ Z ^ 3 * Z ^ 2 := by gcongr
          _ = Z ^ 5 := by ring
      linarith
    have h3 : 26 * Z ^ 5 ≤ Z ^ 12 := by
      have : 26 ≤ Z ^ 7 := by nlinarith [hZpow 1 7 (by norm_num), pow_one Z]
      have e : Z ^ 12 = Z ^ 7 * Z ^ 5 := by ring
      rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Z) 5]
    nlinarith [hPPpow 1 9 (by norm_num), pow_one PP]

  have hT3 : T ≤ 2 * PP ^ 3 := by
    have h1 : (f * r ^ 2) ^ 2 * r ≤ Z ^ 5 := by
      have e : (f * r ^ 2) ^ 2 * r = (f * r) ^ 2 * r ^ 3 := by ring
      rw [e]
      calc (f * r) ^ 2 * r ^ 3 ≤ Z ^ 2 * Z ^ 3 := by gcongr
        _ = Z ^ 5 := by ring
    have h2 : Z ^ 5 ≤ PP := (hZpow 5 12 (by norm_num)).trans hPPZ
    have h3 : PP ^ 2 * ((f * r ^ 2) ^ 2 * r) ≤ PP ^ 2 * PP := by gcongr; linarith
    have h4 : 1 ≤ PP ^ 3 := one_le_pow₀ hPP1
    nlinarith
  have hT0 : 0 < T := by linarith
  have hT₁ : T ≤ T + D + 1 := by linarith

  have hU1 : 2 * r * ((2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) + f * r) ≤ 6 * r * (kap / T) + 2 * f * r ^ 2 := by
    have hkap0 : 0 ≤ kap := le_trans (by positivity) hkap9
    have : (2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) ≤ 3 * kap / T := by
      rw [div_le_div_iff₀ (by linarith) hT0]
      nlinarith
    have e : 3 * kap / T = 3 * (kap / T) := by ring
    nlinarith
  have hq0 : 0 ≤ kap / T := div_nonneg (le_trans (by positivity) hkap9) hT0.le
  have hfL : 12 ≤ f * L ^ 2 := by nlinarith
  have hfr2 : 0 ≤ f * r ^ 2 := by positivity
  have hZsq : Z ^ 2 = (f * L ^ 2) * (f * r ^ 2) := by rw [hZ]; ring
  have hmul : 12 * (f * r ^ 2) ≤ (f * L ^ 2) * (f * r ^ 2) := mul_le_mul_of_nonneg_right hfL hfr2
  have hZ2 : 2 * f * r ^ 2 ≤ Z ^ 2 := by
    rw [hZsq]; have : 0 ≤ f * r ^ 2 := hfr2; linarith
  have h6r : 6 * r ≤ Z ^ 2 / 2 := by
    have : r ≤ f * r ^ 2 := by nlinarith
    rw [hZsq]; linarith

  have hR : f * (2 * r * r * (T + D)) ≤ Z ^ 2 / 2 * (kap / T) := by
    have h1 : f * (2 * r * r * (T + D)) ≤ 4 * f * r ^ 2 * T := by nlinarith [mul_pos (by linarith : (0:ℝ) < f) (by linarith : (0:ℝ) < r)]
    have h2 : 4 * f * r ^ 2 * T ≤ kap / T := by
      rw [le_div_iff₀ hT0]
      have hT2 : T * T ≤ 4 * PP ^ 6 := by nlinarith
      have h16 : 16 * f * r ^ 2 ≤ PP := by
        have : 16 * f * r ^ 2 ≤ Z ^ 12 := by
          have : f * r ^ 2 ≤ Z ^ 3 := by
            calc f * r ^ 2 ≤ Z * Z ^ 2 := by gcongr
              _ = Z ^ 3 := by ring
          have : 16 ≤ Z ^ 9 := by nlinarith [hZpow 1 9 (by norm_num), pow_one Z]
          have e : Z ^ 12 = Z ^ 9 * Z ^ 3 := by ring
          rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Z) 3, mul_pos (by linarith : (0:ℝ) < f) (by positivity : (0:ℝ) < r ^ 2)]
        linarith
      have : 4 * f * r ^ 2 * T * T ≤ 4 * f * r ^ 2 * (4 * PP ^ 6) := by
        have : 0 ≤ 4 * f * r ^ 2 := by positivity
        rw [mul_assoc (4 * f * r ^ 2)]; exact mul_le_mul_of_nonneg_left hT2 this
      have : 4 * f * r ^ 2 * (4 * PP ^ 6) ≤ PP * PP ^ 6 := by nlinarith [pow_pos (by linarith : (0:ℝ) < PP) 6]
      have : PP * PP ^ 6 ≤ PP ^ 9 := by rw [← pow_succ']; exact hPPpow 7 9 (by norm_num)
      linarith
    have h3 : kap / T ≤ Z ^ 2 / 2 * (kap / T) := by
      have : 1 ≤ Z ^ 2 / 2 := by nlinarith
      nlinarith
    linarith
  have a1 : 6 * r * (kap / T) ≤ Z ^ 2 / 2 * (kap / T) := mul_le_mul_of_nonneg_right h6r hq0
  have a2 : Z ^ 2 / 2 * (kap / T) ≤ Z ^ 2 * (kap / T) := mul_le_mul_of_nonneg_right (by nlinarith) hq0
  have e : Z ^ 2 * (kap / T + 1) = Z ^ 2 * (kap / T) + Z ^ 2 := by ring
  rw [e]
  refine ⟨by linarith, by linarith⟩
end GlobalTheory.CovTop.WtSz
