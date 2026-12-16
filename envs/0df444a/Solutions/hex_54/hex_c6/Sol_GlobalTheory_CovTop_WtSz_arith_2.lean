-- Prove2me | solution 2 for GlobalTheory.CovTop.WtSz.arith
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T14:36:53.157629+00:00
-- url     : https://prove2.me/submissions/21843d3c-b7b5-4278-b9f7-b992d733c866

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
import Theorems.hex_4a.hex_94.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_arith
import Theorems.hex_88.hex_41.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_arith
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_9b.Thm_Formalism_G0_TypeIIUpP_arith
import Theorems.hex_a2.hex_4a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HaarCore_pull
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
theorem _root_.solution (f r L PP b kap T D c : ℝ) (hf : 8 ≤ f) (hr : 1 ≤ r) (hL : 10 ≤ L)
    (hPP : (f * r * L) ^ 12 ≤ PP) (hb : PP ^ 10 ≤ b) (hk : b ≤ PP * kap) (hT1 : 1 ≤ T) (hD0 : 0 ≤ D) (hDT : D ≤ T)
    (hTup : T ≤ PP ^ 2 * (f * r ^ 2) ^ 2 * r + 1) (hc0 : 0 ≤ c) (hc : c ≤ 22 * f ^ 2 * r ^ 4) :
    2 * r * ((2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) + f * r) ≤ (f * r * L) ^ 2 * (kap / T + 1) ∧
    2 * r * ((2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) + f * r) + f * (2 * r * r * (T + D)) ≤
      (f * r * L) ^ 2 * (kap / T + 1) := by
  set X := f * r * L with hX
  have hf0 : 0 ≤ f := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hfr1 : 8 ≤ f * r := by nlinarith
  have hXfr : f * r ≤ X := by rw [hX]; nlinarith
  have hX80 : 80 ≤ X := by rw [hX]; nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hX5 : 26 * X ^ 5 ≤ X ^ 12 := by
    have : X ^ 12 = X ^ 5 * X ^ 7 := by ring
    rw [this]
    have : (26:ℝ) ≤ X ^ 7 := by
      have : X ≤ X ^ 7 := by
        calc X = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ 7 := pow_le_pow_right₀ hX1 (by norm_num)
      linarith
    nlinarith [pow_pos hX0 5]
  have hfr5 : f ^ 3 * r ^ 5 ≤ X ^ 5 := by
    have a : f ^ 3 * r ^ 5 ≤ (f * r) ^ 5 := by
      have : f ^ 3 * r ^ 5 * 1 ≤ f ^ 3 * r ^ 5 * f ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    have b : (f * r) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by positivity) hXfr 5
    linarith
  have hPPX : 26 * X ^ 5 ≤ PP := le_trans hX5 hPP
  have hPP1 : 1 ≤ PP := by nlinarith [pow_pos hX0 5, one_le_pow₀ hX1 (n := 5)]
  have hPP0 : 0 < PP := by linarith
  have hPPbig : 4 ≤ PP := by nlinarith [one_le_pow₀ hX1 (n := 5)]
  have hkap : PP ^ 9 ≤ kap := by
    have : PP * PP ^ 9 ≤ PP * kap := by
      have e : PP ^ 10 = PP * PP ^ 9 := by ring
      linarith
    exact le_of_mul_le_mul_left this hPP0
  have hT0 : 0 < T := by linarith
  have hf2r5 : f ^ 2 * r ^ 5 ≤ PP := by
    have : f ^ 2 * r ^ 5 ≤ f ^ 3 * r ^ 5 := by
      have : f ^ 2 * r ^ 5 * 1 ≤ f ^ 2 * r ^ 5 * f := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    nlinarith [pow_pos hX0 5]
  have hT3 : T ≤ 2 * PP ^ 3 := by
    have e : PP ^ 2 * (f * r ^ 2) ^ 2 * r = PP ^ 2 * (f ^ 2 * r ^ 5) := by ring
    have : PP ^ 2 * (f ^ 2 * r ^ 5) ≤ PP ^ 2 * PP := mul_le_mul_of_nonneg_left hf2r5 (by positivity)
    have : (1:ℝ) ≤ PP ^ 3 := one_le_pow₀ hPP1
    nlinarith
  have hP4 : 2 * PP ^ 4 ≤ PP ^ 9 := by
    have e : PP ^ 9 = PP ^ 4 * PP ^ 5 := by ring
    have : (2:ℝ) ≤ PP ^ 5 := by
      have : PP ≤ PP ^ 5 := by
        calc PP = PP ^ 1 := (pow_one PP).symm
          _ ≤ PP ^ 5 := pow_le_pow_right₀ hPP1 (by norm_num)
      linarith
    rw [e]; nlinarith [pow_pos hPP0 4]
  have hP6 : 4 * PP ^ 6 ≤ PP ^ 9 := by
    have e : PP ^ 9 = PP ^ 6 * PP ^ 3 := by ring
    have : (4:ℝ) ≤ PP ^ 3 := by
      have : PP ≤ PP ^ 3 := by
        calc PP = PP ^ 1 := (pow_one PP).symm
          _ ≤ PP ^ 3 := pow_le_pow_right₀ hPP1 (by norm_num)
      linarith
    rw [e]; nlinarith [pow_pos hPP0 6]
  set K := kap / T with hKdef
  have hTK : T ≤ K := by
    rw [hKdef, le_div_iff₀ hT0]
    have : T * T ≤ (2 * PP ^ 3) * (2 * PP ^ 3) := mul_le_mul hT3 hT3 hT0.le (by positivity)
    nlinarith
  have hPK : PP ≤ K := by
    rw [hKdef, le_div_iff₀ hT0]
    have : PP * T ≤ PP * (2 * PP ^ 3) := mul_le_mul_of_nonneg_left hT3 hPP0.le
    nlinarith
  have hkap0 : 0 ≤ kap := by nlinarith [pow_pos hPP0 9]
  have hs : f * r * (c + 2 * r + 2) ≤ K := by
    have : f * r * (c + 2 * r + 2) ≤ 26 * (f ^ 3 * r ^ 5) := by
      have h1 : c + 2 * r + 2 ≤ 26 * f ^ 2 * r ^ 4 := by
        have : 1 ≤ f ^ 2 * r ^ 4 := by
          have : 1 ≤ f ^ 2 := by nlinarith
          have : 1 ≤ r ^ 4 := one_le_pow₀ hr
          nlinarith
        have : r ≤ f ^ 2 * r ^ 4 := by
          have : r ≤ r ^ 4 := by
            calc r = r ^ 1 := (pow_one r).symm
              _ ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
          have : 1 ≤ f ^ 2 := by nlinarith
          nlinarith [pow_nonneg hr0 4]
        nlinarith
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ f * r)
      nlinarith
    nlinarith
  have hs0 : 0 ≤ f * r * (c + 2 * r + 2) := by positivity
  have hA : (2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) ≤ 3 * K := by
    rw [div_le_iff₀ (by linarith)]
    have e : kap = K * T := by rw [hKdef]; field_simp
    have hK0 : 0 ≤ K := by linarith
    rw [e]; nlinarith
  have hfrK : f * r ≤ K := by nlinarith [pow_pos hX0 5, one_le_pow₀ hX1 (n := 4)]
  have hK0 : 0 ≤ K := by linarith
  have hmain : 2 * r * ((2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) + f * r) + f * (2 * r * r * (T + D)) ≤
      X ^ 2 * (K + 1) := by
    have h1 : 2 * r * ((2 * kap + f * r * (c + 2 * r + 2)) / (T + D + 1) + f * r) ≤ 8 * r * K := by nlinarith
    have h2 : f * (2 * r * r * (T + D)) ≤ 4 * f * r ^ 2 * K := by
      have : T + D ≤ 2 * K := by linarith
      have : 0 ≤ 2 * f * r * r := by positivity
      nlinarith
    have h3 : 8 * r + 4 * f * r ^ 2 ≤ X ^ 2 := by
      have e : X ^ 2 = (f * r) * (f * r) * L ^ 2 := by rw [hX]; ring
      have hL2 : 100 ≤ L ^ 2 := by nlinarith
      rw [e]; nlinarith
    nlinarith
  have hnn : 0 ≤ f * (2 * r * r * (T + D)) := by
    have : 0 ≤ T + D := by linarith
    positivity
  exact ⟨by linarith, hmain⟩
